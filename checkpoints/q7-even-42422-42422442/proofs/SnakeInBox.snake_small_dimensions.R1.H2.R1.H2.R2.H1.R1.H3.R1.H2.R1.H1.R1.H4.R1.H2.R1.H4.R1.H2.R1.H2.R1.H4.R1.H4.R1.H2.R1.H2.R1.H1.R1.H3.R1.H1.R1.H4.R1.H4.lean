import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s27509 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214061027368) (lf 936845484885475376) (lf 57349)) (node (lf 86321998758028) (lf 94568469331996) (lf 86321998758028) (lf 86321998758028)) (node (lf 16980091061) (lf 9371765743541136310324) (lf 16980091061) (lf 16980091061)) (node (lf 1135037413930598572) (lf 138000520904752) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 40134926016521) (lf 1135024762163740739) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128485) (lf 7822194193255813709854) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035937878814244998) (lf 8265105220901695832128) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139654889996480) (lf 138004682145902) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 96216999387275) (lf 9297978747454954586128) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 11677319208) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 1130511267736879112) (lf 14430150867) (lf 14430150867)) (node (lf 3391803) (lf 7674584201973245181964) (lf 3391803) (lf 3391803))) (node (node (lf 99516339658901) (lf 95667712540696) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 7527136367765052981292) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 10403102742) (lf 1843423) (lf 1843423)) (node (lf 3383707) (lf 96768163708966) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 783720904101576748) (lf 129749620686904) (lf 1597587)) (node (lf 352291) (lf 7822239228152575868956) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 139650057355316) (lf 12953575599) (lf 12953575599)) (node (lf 7449976937) (lf 108862053597240) (lf 7449976937) (lf 7449976937))) (node (node (lf 900803497552822404) (lf 9371648630159615164432) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745452171) (lf 7527091324072197799966) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 9298122893429356281928) (lf 13490512069) (lf 13490512069)) (node (lf 3293449) (lf 107761266884616) (lf 3293449) (lf 3293449))) (node (node (lf 26939175854089) (lf 8265060158517142978576) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605737) (lf 1135007169977434152) (lf 35737416605737) (lf 35737416605737)) (node (lf 188024407908374) (lf 10403020812) (lf 188024407908374) (lf 188024407908374)) (node (lf 3211591) (lf 7305649321597894688782) (lf 3211591) (lf 3211591))) (node (node (lf 30238650343447) (lf 9297978751853001097240) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813353) (lf 123156845821996) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990819) (lf 16845684774) (lf 1990819) (lf 1990819)) (node (lf 878301992559493136) (lf 13288128568) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 13221568645) (lf 12214362166) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 9371846795140289593372) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575601) (lf 9371846809433940754486) (lf 12953575601) (lf 12953575601)) (node (lf 68727329300533) (lf 1130533261996294212) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 42334217805837) (lf 1008885487810969616) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 7822338308443889827870) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 9372081008709192351820) (lf 114912724082885) (lf 114912724082885)) (node (lf 3391773) (lf 7674638242969750470664) (lf 3391773) (lf 3391773))) (node (node (lf 97316510998665) (lf 6346382606463792283672) (lf 97316510998665) (lf 97316510998665)) (node (lf 864788446912544912) (lf 1135019264605519912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745049) (lf 698139315632504846) (lf 1745049) (lf 1745049)) (node (lf 3162467) (lf 8781541973183208931348) (lf 3162467) (lf 3162467))) (node (node (lf 118209782145171) (lf 116558433779736) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371881738282) (lf 7822239238048180518958) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1892455) (lf 16846274670) (lf 1892455) (lf 1892455)) (node (lf 1144021517937393688) (lf 13288521798) (lf 1144021517937393688) (lf 1144021517937393688)))) (node (node (node (lf 4764917767) (lf 1135019264605519939) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981531652258) (lf 9371909845535072895004) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125907840344261) (lf 9371954895824997842998) (lf 125907840344261) (lf 125907840344261)) (node (lf 1711436585663037500) (lf 114359612014672) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 112711552835717) (lf 7527055287578597376016) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026184060967) (lf 9371954882630858309662) (lf 61026184060967) (lf 61026184060967)) (node (lf 6510223437) (lf 9372081013107238862932) (lf 6510223437) (lf 6510223437)) (node (lf 3309863) (lf 1062924286098735112) (lf 3309863) (lf 3309863))) (node (node (lf 14161207443) (lf 7822131139562495524888) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412517) (lf 95669054717996) (lf 64324987412517) (lf 64324987412517)) (node (lf 794701) (lf 10403086356) (lf 794701) (lf 794701)) (node (lf 3309941) (lf 792716005574311958) (lf 3309941) (lf 3309941))) (node (node (lf 10330428896601853558792) (lf 86871887822876) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 116559910174766) (lf 1548349) (lf 1548349)) (node (lf 7449960491) (lf 792724804284579878) (lf 7449960491) (lf 7449960491)) (node (lf 1144021518205829148) (lf 792723698129174564) (lf 1144021518205829148) (lf 1144021518205829148))))) (node (node (node (node (lf 77978150488493595035746308) (lf 109962102112296) (lf 936845486496284720) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 9297933718055750565916) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 7822320306140008218676) (lf 1564735) (lf 1564735)) (node (lf 1135037413527748780) (lf 1130512369932877872) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 79791760605864921497911300) (lf 5756068777307456864272) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061833) (lf 9371720695450234617886) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535120453701) (lf 112163608428616) (lf 44535120453701) (lf 44535120453701)) (node (lf 3219847) (lf 78074452492296) (lf 3219847) (lf 3219847))) (node (node (lf 96217938911371) (lf 105562780467216) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 864790088797028392) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 1130517864806744072) (lf 14430134419) (lf 14430134419)) (node (lf 3375425) (lf 6493929531958414721038) (lf 3375425) (lf 3375425))) (node (node (lf 99516339626117) (lf 6715425574329711493144) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424633159703) (lf 109962706092076) (lf 65424633159703) (lf 65424633159703)) (node (lf 106994141370981130044981282) (lf 882790749182656534) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506559) (lf 11140923430) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1409359877) (lf 13087637548) (lf 936856482552086596) (lf 1409359877)) (node (lf 1400995) (lf 9371765730346996776988) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 9298167918430513791028) (lf 12819292319) (lf 12819292319)) (node (lf 7449944113) (lf 10402725944) (lf 7449944113) (lf 7449944113))) (node (node (lf 9597722763) (lf 86871082516496) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 9297978755151535980574) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490512009) (lf 117661435084876) (lf 13490512009) (lf 13490512009)) (node (lf 3162383) (lf 129751499767816) (lf 3162383) (lf 3162383))) (node (node (lf 44533509398541) (lf 117657408552976) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477613) (lf 1008911876090232872) (lf 4362477613) (lf 4362477613)) (node (lf 14967038103) (lf 1130500272888872972) (lf 14967038103) (lf 14967038103)) (node (lf 3457353) (lf 8781442890692871716878) (lf 3457353) (lf 3457353))) (node (node (lf 47830836371475) (lf 8265006119719660945432) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772715033) (lf 8265096202707324796972) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852597349) (lf 2056248) (lf 7852597349) (lf 7852597349)) (node (lf 13087408144) (lf 15972810808) (lf 13087408144) (lf 13087408144)))) (node (node (node (lf 11074183301) (lf 1135007169977540662) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682631049378) (lf 9298077833243826683932) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 581699) (lf 8265060179407863906358) (lf 581699) (lf 581699)) (node (lf 69826975260759) (lf 138001863573572) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 112709673787531) (lf 6641602564839673528336) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304007577765) (lf 116558836432926) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871693) (lf 139652204838996) (lf 130305886871693) (lf 130305886871693)) (node (lf 3440927) (lf 936823494652919816) (lf 3440927) (lf 3440927))) (node (node (lf 792713258540826760) (lf 7526974227183351070744) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3691421747) (lf 17046683688) (lf 3691421747) (lf 3691421747)) (node (lf 1008923978503880856) (lf 738675560569667598) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3342691) (lf 96767089967126) (lf 3342691) (lf 3342691))) (node (node (lf 118209782145159) (lf 139648178307096) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548443) (lf 7379562416274619760686) (lf 1548443) (lf 1548443)) (node (lf 7047274535) (lf 747687708499165220) (lf 7047274535) (lf 7047274535)) (node (lf 774704902311346204) (lf 13959594064) (lf 774704902311346204) (lf 774704902311346204)))) (node (node (node (lf 11208302727) (lf 14228676692) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663461) (lf 774706000279437342) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840311429) (lf 7822338327135587500096) (lf 125907840311429) (lf 125907840311429)) (node (lf 210015244632126) (lf 1130534362313244752) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 7527046280383705464964) (lf 9297942718657935556624) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026049777679) (lf 864785690750451752) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750363153) (lf 698134917183275016) (lf 53331750363153) (lf 53331750363153)) (node (lf 3391789) (lf 666609717644263436) (lf 3391789) (lf 3391789))) (node (node (lf 29139004497941) (lf 774702701744554008) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 9371729710346070769708) (lf 64324987297813) (lf 64324987297813)) (node (lf 1024085) (lf 137998641856532) (lf 1024085) (lf 1024085)) (node (lf 3252619) (lf 936831192845123606) (lf 3252619) (lf 3252619))) (node (node (lf 1261038683667202056) (lf 774704900767809564) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 8389140541) (lf 139649654702126) (lf 8389140541) (lf 8389140541)) (node (lf 1941613) (lf 1130511269750145062) (lf 1941613) (lf 1941613)) (node (lf 878301993499017246) (lf 1062939679261130788) (lf 878301993499017246) (lf 878301993499017246))))) (node (node (node (node (lf 1597573) (lf 1335336) (lf 936845487435808816) (lf 1597573)) (node (lf 105014031999119) (lf 8264925057125391384604) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523358271) (lf 112162266251316) (lf 8523358271) (lf 8523358271)) (node (lf 8523735087) (lf 138000521297968) (lf 8523735087) (lf 8523735087))) (node (node (lf 84122371432583) (lf 7526956208386795044880) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 8264925058224903012382) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 9371864833728054919240) (lf 44535120453641) (lf 44535120453641)) (node (lf 3326211) (lf 675614714654539784) (lf 3326211) (lf 3326211))) (node (node (lf 783705509597364358) (lf 9371810759746200797200) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 26941189365777) (lf 1008905279020367912) (lf 26941189365777) (lf 26941189365777)) (node (lf 14295916741) (lf 1071941932593037320) (lf 14295916741) (lf 14295916741)) (node (lf 3506497) (lf 114358739402766) (lf 3506497) (lf 3506497))) (node (node (lf 6641530511650192507012) (lf 7896017195049270280216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 112161729380396) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876163) (lf 936833944711200790) (lf 1876163) (lf 1876163)) (node (lf 711647910458277904) (lf 107763951239216) (lf 711647910458277904) (lf 711647910458277904)))) (node (node (node (lf 2483134469) (lf 13087653934) (lf 1071971067906293840) (lf 2483134469)) (node (lf 29139809902597) (lf 8265006121918684200988) (lf 29139809902597) (lf 29139809902597)) (node (lf 17114325151) (lf 105565330604086) (lf 17114325151) (lf 17114325151)) (node (lf 7315529777) (lf 16845275192) (lf 7315529777) (lf 7315529777))) (node (node (lf 13624270987) (lf 774698303698042896) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 105563719991326) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399305) (lf 7896161338824648720460) (lf 14027399305) (lf 14027399305)) (node (lf 3522833) (lf 738665109437841416) (lf 3522833) (lf 3522833))) (node (node (lf 10035389090457605750792) (lf 8265096187314162008080) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288670225) (lf 963880277192015912) (lf 3288670225) (lf 3288670225)) (node (lf 14430150857) (lf 936833944040112140) (lf 14430150857) (lf 14430150857)) (node (lf 3318163) (lf 96766955749396) (lf 3318163) (lf 3318163))) (node (node (lf 100615582834835) (lf 7896107267041817853976) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953443865) (lf 9371909854331165917228) (lf 35737953443865) (lf 35737953443865)) (node (lf 7315693637) (lf 16845946950) (lf 7315693637) (lf 7315693637)) (node (lf 878287699444989976) (lf 13154189380) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 1006706695) (lf 13087801408) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 123155772080156) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 13798732086116386258998) (lf 108862053875782) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 86321394720901) (lf 7527046280379342618640) (lf 86321394720901) (lf 86321394720901)) (node (lf 6936768500368374268044) (lf 139648580960286) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 138553498501216) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195173) (lf 7305793433487435923464) (lf 3195173) (lf 3195173))) (node (node (lf 936845489248256136) (lf 8264843990133075312664) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12148170899) (lf 1135024762163740712) (lf 12148170899) (lf 12148170899)) (node (lf 1826971) (lf 891797947900542990) (lf 1826971) (lf 1826971)) (node (lf 3285391) (lf 10067181590) (lf 3285391) (lf 3285391))) (node (node (lf 7896026202252887867526) (lf 8265105198911463276568) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564827) (lf 8265006131814288850990) (lf 1564827) (lf 1564827)) (node (lf 7986798631) (lf 137999715598372) (lf 7986798631) (lf 7986798631)) (node (lf 900827138327379996) (lf 966760) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061863) (lf 1008893184392364062) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670170696942895236) (lf 116561118134336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2089213) (lf 130852286480488) (lf 2089213) (lf 2089213))) (node (node (lf 1171471) (lf 7527082309176361648144) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 954857684640038952) (lf 97318524510351) (lf 97318524510351)) (node (lf 123709085556881) (lf 10402988040) (lf 123709085556881) (lf 123709085556881)) (node (lf 3457327) (lf 114358605185036) (lf 3457327) (lf 3457327))) (node (node (lf 83418980732527781374738436) (lf 1008889885857480728) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 99517816152213) (lf 98967589650476) (lf 99517816152213) (lf 99517816152213)) (node (lf 1024029) (lf 936833944576983060) (lf 1024029) (lf 1024029)) (node (lf 3449251) (lf 107763145932836) (lf 3449251) (lf 3449251))) (node (node (lf 10268876937) (lf 900805692213231644) (lf 10268876937) (lf 10268876937)) (node (lf 8389107757) (lf 9371900848231422787630) (lf 8389107757) (lf 8389107757)) (node (lf 7315497005) (lf 1130517866820010022) (lf 7315497005) (lf 7315497005)) (node (lf 13087522846) (lf 792724797640802342) (lf 13087522846) (lf 13087522846))))) (node (node (node (node (lf 1597575) (lf 117660831105064) (lf 936856480001851448) (lf 1597575)) (node (lf 999903581552459918) (lf 8264952078723155656732) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 116560312827956) (lf 4228243487) (lf 4228243487)) (node (lf 1144045712696983726) (lf 138000521396272) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 110511187435657) (lf 9297843639466133225488) (lf 110511187435657) (lf 110511187435657)) (node (lf 90068884478223274941366282) (lf 8264952079822667284510) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 138551887888456) (lf 57729259970569) (lf 57729259970569)) (node (lf 3514795) (lf 90169080578056) (lf 3514795) (lf 3514795))) (node (node (lf 1187857) (lf 9298059812248247402512) (lf 1187857) (lf 1187857)) (node (lf 3288719401) (lf 900819985864507432) (lf 3288719401) (lf 3288719401)) (node (lf 117112082825364) (lf 698136016963354636) (lf 117112082825364) (lf 117112082825364)) (node (lf 3227973) (lf 9530425358) (lf 3227973) (lf 3227973))) (node (node (lf 7822230220957683957892) (lf 7379517368183718068248) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 100617260679318) (lf 9298077842039919706156) (lf 100617260679318) (lf 100617260679318)) (node (lf 1892547) (lf 1130534358420930582) (lf 1892547) (lf 1892547)) (node (lf 774698305241579536) (lf 129754184122416) (lf 774698305241579536) (lf 774698305241579536)))) (node (node (node (lf 4630814725) (lf 12080144436) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 7822320292945868685340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 7822320307239519846454) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986913395) (lf 936856485035114564) (lf 7986913395) (lf 7986913395))) (node (node (lf 24740957921293) (lf 900799095143464976) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238059478307651596) (lf 9371810767442782191646) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 8265105227498765598796) (lf 1679437) (lf 1679437)) (node (lf 3277079) (lf 747672308692598792) (lf 3277079) (lf 3277079))) (node (node (lf 114908697059469) (lf 9371954874934276915216) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751783057) (lf 13690830888) (lf 106114751783057) (lf 106114751783057)) (node (lf 1761433) (lf 1130534357749841932) (lf 1761433) (lf 1761433)) (node (lf 3473761) (lf 9932963860) (lf 3473761) (lf 3473761))) (node (node (lf 118208171548823) (lf 7896125281440327368728) (lf 118208171548823) (lf 118208171548823)) (node (lf 499755) (lf 98967723868206) (lf 499755) (lf 499755)) (node (lf 6778560549) (lf 2056296) (lf 6778560549) (lf 6778560549)) (node (lf 13087473688) (lf 114362497499206) (lf 13087473688) (lf 13087473688)))) (node (node (node (lf 1543626759) (lf 13690830915) (lf 1543626759) (lf 1543626759)) (node (lf 88859811120685952352403462) (lf 9298113862040845713436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 9298113876334496874550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2089211) (lf 1130534361642156102) (lf 2089211) (lf 2089211))) (node (node (lf 112710479126669) (lf 9297933711458680799248) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709974640019669132) (lf 8265105202209998159902) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062962225558880396) (lf 9298122900026426048596) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3326245) (lf 7674737322161552801800) (lf 3326245) (lf 3326245))) (node (node (lf 10134659219) (lf 6420178589958019465240) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 6715398563727063498796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056395) (lf 85221681463310) (lf 2056395) (lf 2056395)) (node (lf 3178869) (lf 7231862349700968775702) (lf 3178869) (lf 3178869))) (node (node (lf 13745439023113) (lf 9372080980121890029592) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056371) (lf 112161863598126) (lf 2056371) (lf 2056371)) (node (lf 15503777959) (lf 90170356203556) (lf 15503777959) (lf 15503777959)) (node (lf 954870333855924252) (lf 966772) (lf 954870333855924252) (lf 954870333855924252)))) (node (node (node (lf 1122313) (lf 17046683715) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 6715389548831227346974) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 139650862661696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114603713) (lf 16845291624) (lf 17114603713) (lf 17114603713))) (node (node (lf 81604190059559036492267526) (lf 7379517363785671557136) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 810743593928343592) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912656949392) (lf 1130500272620437512) (lf 114912656949392) (lf 114912656949392)) (node (lf 3178809) (lf 6125057699778824273932) (lf 3178809) (lf 3178809))) (node (node (lf 99516339626131) (lf 94568200896536) (lf 99516339626131) (lf 99516339626131)) (node (lf 103366241173652) (lf 7822239236948668891180) (lf 103366241173652) (lf 103366241173652)) (node (lf 17114587295) (lf 1130533258775068692) (lf 17114587295) (lf 17114587295)) (node (lf 3416479) (lf 129753378816036) (lf 3416479) (lf 3416479))) (node (node (lf 1269907) (lf 1008892084880736284) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 7084369478396991160372) (lf 12953559197) (lf 12953559197)) (node (lf 139104127590573) (lf 1071947981182058534) (lf 139104127590573) (lf 139104127590573)) (node (lf 1135014319085289502) (lf 1062940778772758566) (lf 1135014319085289502) (lf 1135014319085289502)))))) (node (node (node (node (node (lf 90117) (lf 107214463729704) (lf 96764003024944) (lf 90117)) (node (lf 103364630364308) (lf 7822194192156302082076) (lf 103364630364308) (lf 103364630364308)) (node (lf 12684992669) (lf 105565196386356) (lf 12684992669) (lf 12684992669)) (node (lf 1067481769849749676) (lf 882802294390292528) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 40134926082057) (lf 1144037461594194016) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 7895981169550786134046) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 9298167925027583557696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 3162371) (lf 138004682162286) (lf 3162371) (lf 3162371))) (node (node (lf 87420906365063) (lf 9371765723749927010320) (lf 87420906365063) (lf 87420906365063)) (node (lf 7010555477762724118670) (lf 954858784151683112) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309199059) (lf 891797947497889800) (lf 16309199059) (lf 16309199059)) (node (lf 3473723) (lf 738667311682322444) (lf 3473723) (lf 3473723))) (node (node (lf 117108525703317) (lf 7822203197156533583896) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339772698647) (lf 105564659515436) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843409) (lf 16845553686) (lf 1843409) (lf 1843409)) (node (lf 3408255) (lf 11140530214) (lf 3408255) (lf 3408255)))) (node (node (node (lf 7158066364012550996100) (lf 810742495423397932) (lf 7674737355146901635140) (lf 7158066364012550996100)) (node (lf 417827) (lf 7896026204447548293148) (lf 417827) (lf 417827)) (node (lf 12953575583) (lf 8265096207105371308084) (lf 12953575583) (lf 12953575583)) (node (lf 7449976913) (lf 138001997414456) (lf 7449976913) (lf 7449976913))) (node (node (lf 900803498022609030) (lf 6346391609265000529936) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15772016811) (lf 100066161770526) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 9298167929425630068808) (lf 110514274869385) (lf 110514274869385)) (node (lf 3326217) (lf 108860778528776) (lf 3326217) (lf 3326217))) (node (node (lf 44531361898505) (lf 9298077826646756917264) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941055115281) (lf 900825483422728232) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134471) (lf 738675560435449868) (lf 14430134471) (lf 14430134471)) (node (lf 3227975) (lf 738668411193950222) (lf 3227975) (lf 3227975))) (node (node (lf 47830836387863) (lf 7379562404179991855128) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813337) (lf 138550008840236) (lf 31339772813337) (lf 31339772813337)) (node (lf 8929278100447367282850) (lf 11812429872) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 900827137522073616) (lf 13959299128) (lf 900827137522073616) (lf 900827137522073616)))) (node (node (node (lf 10000375941) (lf 954863182198366262) (lf 10000375941) (lf 10000375941)) (node (lf 125905692565637) (lf 112160655638556) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559217) (lf 112162400469046) (lf 12953559217) (lf 12953559217)) (node (lf 68727329169461) (lf 1071964473856475204) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000834017446539126980612) (lf 1134986279256391696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 7896125284738862252062) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 117661971955796) (lf 114912724082829) (lf 114912724082829)) (node (lf 3473693) (lf 792708308187611144) (lf 3473693) (lf 3473693))) (node (node (lf 114908697043081) (lf 6420169582758764707864) (lf 114908697043081) (lf 114908697043081)) (node (lf 105564995960976) (lf 14227767336) (lf 105564995960976) (lf 105564995960976)) (node (lf 1843401) (lf 698140415144149006) (lf 1843401) (lf 1843401)) (node (lf 3195235) (lf 8781587009179482718228) (lf 3195235) (lf 3195235))) (node (node (lf 100615985488007) (lf 117657945423896) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564861) (lf 8264961095818015064110) (lf 1564861) (lf 1564861)) (node (lf 7449944167) (lf 2056308) (lf 7449944167) (lf 7449944167)) (node (lf 878288799225069596) (lf 13959495760) (lf 878288799225069596) (lf 878288799225069596)))) (node (node (node (lf 4765048839) (lf 1135019269370642508) (lf 4765048839) (lf 4765048839)) (node (lf 1035923583015338118) (lf 9298167905236374257692) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907571875973) (lf 109964048269376) (lf 125907571875973) (lf 125907571875973)) (node (lf 139105000063164) (lf 138002668781648) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 112711552966797) (lf 95667175669776) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026184060943) (lf 9372080983420424912926) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395921) (lf 9298167937122211463254) (lf 53331750395921) (lf 53331750395921)) (node (lf 3326247) (lf 74774710386696) (lf 3326247) (lf 3326247))) (node (node (lf 7748434236364146507923) (lf 8264852997332330070040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 7895990184446622285868) (lf 31339638464533) (lf 31339638464533)) (node (lf 1024097) (lf 16845537300) (lf 1024097) (lf 1024097)) (node (lf 3342709) (lf 792716005708529686) (lf 3342709) (lf 3342709))) (node (node (lf 1261021641035644936) (lf 8264852999531353325596) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362575925) (lf 117659421818926) (lf 4362575925) (lf 4362575925)) (node (lf 16040960235) (lf 1130500274633703462) (lf 16040960235) (lf 16040960235)) (node (lf 86865915215902) (lf 8707655926492527198244) (lf 86865915215902) (lf 86865915215902))))) (node (node (node (node (lf 1106053) (lf 109964249595944) (lf 8707800048277673082928) (lf 1106053)) (node (lf 157234323775510) (lf 7379481341585722294300) (lf 157234323775510) (lf 157234323775510)) (node (lf 4362592311) (lf 7896107282434980642868) (lf 4362592311) (lf 4362592311)) (node (lf 1957999) (lf 936845489918836784) (lf 1957999) (lf 1957999))) (node (node (lf 79791760605869319544422404) (lf 6346364587667236257808) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728186064937) (lf 7084333437505344225310) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259987013) (lf 7822338331533634011208) (lf 57729259987013) (lf 57729259987013)) (node (lf 3227907) (lf 6493893499862860808200) (lf 3227907) (lf 3227907))) (node (node (lf 96217938911367) (lf 7822284257551779889168) (lf 96217938911367) (lf 96217938911367)) (node (lf 1450033) (lf 900818886352863272) (lf 1450033) (lf 1450033)) (node (lf 8929188018558074372242) (lf 85221278810120) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3408193) (lf 90169483231246) (lf 3408193) (lf 3408193))) (node (node (lf 117108525670533) (lf 7084360455804573614104) (lf 117108525670533) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 7896107278036934131756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892581) (lf 1130511268676403222) (lf 1892581) (lf 1892581)) (node (lf 3539327) (lf 130853024677926) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2483101701) (lf 954857684640227372) (lf 107760059220036) (lf 2483101701)) (node (lf 1466531) (lf 7379562406379015110684) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 9371954894725486215220) (lf 17114325175) (lf 17114325175)) (node (lf 7449747505) (lf 16845176888) (lf 7449747505) (lf 7449747505))) (node (node (lf 11476770955) (lf 8264852992934283558928) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 9371765731446508404766) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399365) (lf 123158993305676) (lf 14027399365) (lf 14027399365)) (node (lf 3244303) (lf 130851011411976) (lf 3244303) (lf 3244303))) (node (node (lf 44533509398537) (lf 123154966773776) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288702993) (lf 918844280247222312) (lf 3288702993) (lf 3288702993)) (node (lf 14430036119) (lf 882790748511567884) (lf 14430036119) (lf 14430036119)) (node (lf 3424599) (lf 792711607662018574) (lf 3424599) (lf 3424599))) (node (node (lf 47832447049751) (lf 9371810764144247308312) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542185) (lf 9298113870836938735660) (lf 35737953542185) (lf 35737953542185)) (node (lf 7047258181) (lf 13154607172) (lf 7047258181) (lf 7047258181)) (node (lf 954870333050617872) (lf 966712) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 13221666949) (lf 1144014369366499382) (lf 13221666949) (lf 13221666949)) (node (lf 1026915284114751620) (lf 9371864809538799108124) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 9298077847537477845046) (lf 1614019) (lf 1614019)) (node (lf 69826975162455) (lf 138001863589956) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 95118293049483) (lf 6715389541134645952528) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304812916909) (lf 117658348077086) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323589) (lf 123159664394326) (lf 130306155323589) (lf 130306155323589)) (node (lf 3473695) (lf 74773770469384) (lf 3473695) (lf 3473695))) (node (node (lf 936828446616682632) (lf 85772107743256) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3557187603) (lf 1008922871206674472) (lf 3557187603) (lf 3557187603)) (node (lf 1827027) (lf 747682759824424974) (lf 1827027) (lf 1827027)) (node (lf 3178857) (lf 10066788374) (lf 3178857) (lf 3178857))) (node (node (lf 6715326495144419672198) (lf 8265096191712208519192) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056381) (lf 7527136368864564609070) (lf 2056381) (lf 2056381)) (node (lf 7449927751) (lf 792723704772952100) (lf 7449927751) (lf 7449927751)) (node (lf 783715955829489692) (lf 13959610448) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 13355786375) (lf 14362001443) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 864777994169024542) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 7896125303430559924288) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1720444884563640382) (lf 138002668879952) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7527046286980976582794) (lf 6715425569931664982032) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91277957943850287122169894) (lf 900814488306286632) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436416017) (lf 1130480481410842632) (lf 5436416017) (lf 5436416017)) (node (lf 3440941) (lf 82472767504396) (lf 3440941) (lf 3440941))) (node (node (lf 46731190542357) (lf 810731499300388888) (lf 46731190542357) (lf 46731190542357)) (node (lf 93089501971846011145191444) (lf 6715425585324827770924) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 696349) (lf 882790749048438804) (lf 696349) (lf 696349)) (node (lf 3277175) (lf 91270471270436) (lf 3277175) (lf 3277175))) (node (node (lf 84122774184073) (lf 783712100156768284) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094074925) (lf 7896161322331974303790) (lf 4094074925) (lf 4094074925)) (node (lf 7315693613) (lf 891803996086911014) (lf 7315693613) (lf 7315693613)) (node (lf 864777994370547742) (lf 7305793448880598712356) (lf 864777994370547742) (lf 864777994370547742))))) (node (node (node (node (lf 1138823) (lf 548904) (lf 1062946276331290672) (lf 1138823)) (node (lf 855771350710796430) (lf 9297942725255005323292) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309039) (lf 7896125296833490157620) (lf 4228309039) (lf 4228309039)) (node (lf 140203773485231) (lf 1130533260654116912) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 110510650499207) (lf 83572547584016) (lf 110510650499207) (lf 110510650499207)) (node (lf 3154485291) (lf 9297942726354516951070) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 116561655005256) (lf 57729259986953) (lf 57729259986953)) (node (lf 3350935) (lf 7231799291609604079624) (lf 3350935) (lf 3350935))) (node (node (lf 783713206245908618) (lf 7527172381168909221904) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3288719405) (lf 1135006070465789992) (lf 3288719405) (lf 3288719405)) (node (lf 14295916693) (lf 1130534357481406472) (lf 14295916693) (lf 14295916693)) (node (lf 3522881) (lf 9530310670) (lf 3522881) (lf 3522881))) (node (node (lf 7822122132367603810436) (lf 8264952076524132401176) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855784546461073558) (lf 7822338316140471222316) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876131) (lf 1130517865746268182) (lf 1876131) (lf 1876131)) (node (lf 89619861667856) (lf 108863462883376) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 4630618117) (lf 1135014320159031342) (lf 114357128986704) (lf 4630618117)) (node (lf 29140078338053) (lf 9298023790048298139676) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581121) (lf 8265006136212335362102) (lf 1581121) (lf 1581121)) (node (lf 7047094321) (lf 16845291576) (lf 7047094321) (lf 7047094321))) (node (node (lf 7453250302387237781643) (lf 783705503087001616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 7822284265248361283614) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 936859236700815496) (lf 8265096220299510841420) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3178773) (lf 738665112659066888) (lf 3178773) (lf 3178773))) (node (node (lf 10035389090457605734408) (lf 9298113855443775946768) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362477585) (lf 1008916274136809512) (lf 4362477585) (lf 4362477585)) (node (lf 1761493) (lf 85221547245580) (lf 1761493) (lf 1761493)) (node (lf 3375457) (lf 9932570644) (lf 3375457) (lf 3375457))) (node (node (lf 118207768879251) (lf 8265042148516679974936) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511056563710617616424) (lf 9298167914032467279916) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 7315693605) (lf 13959913552) (lf 7315693605) (lf 7315693605)) (node (lf 107212584583192) (lf 129755526299716) (lf 107212584583192) (lf 107212584583192)))) (node (node (node (lf 1543577607) (lf 13423108168) (lf 1543577607) (lf 1543577607)) (node (lf 30239724216359) (lf 138548935098396) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 138550679928886) (lf 1613893) (lf 1613893)) (node (lf 13798700558169410289718) (lf 138001997692998) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 95117487743109) (lf 94567664025616) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707709976289488486564) (lf 8265096195010743402526) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027697860) (lf 139653010145376) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3227941) (lf 7674728314962298044424) (lf 3227941) (lf 3227941))) (node (node (lf 936845489248239752) (lf 9297861658262689251352) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16308936883) (lf 1135030259721961512) (lf 16308936883) (lf 16308936883)) (node (lf 1728715) (lf 1130512367651176462) (lf 1728715) (lf 1728715)) (node (lf 3375473) (lf 129752439291926) (lf 3375473) (lf 3375473))) (node (node (lf 7896026205551489900678) (lf 9371909843336049639448) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056383) (lf 9371810776238875213870) (lf 2056383) (lf 2056383)) (node (lf 6912794663) (lf 882795697320525860) (lf 6912794663) (lf 6912794663)) (node (lf 918820090991370268) (lf 130857722298476) (lf 918820090991370268) (lf 918820090991370268)))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663433) (lf 1134993975837786142) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 117660629778496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114833121) (lf 138004682096744) (lf 17114833121) (lf 17114833121))) (node (node (lf 17043571204107) (lf 98965710602256) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015240155303) (lf 963864884028997672) (lf 105015240155303) (lf 105015240155303)) (node (lf 123709085524113) (lf 16845438984) (lf 123709085524113) (lf 123709085524113)) (node (lf 3391797) (lf 129751768203276) (lf 3391797) (lf 3391797))) (node (node (lf 83418980840614172431630340) (lf 6420241640352802766872) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 8264952087519248678956) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101321375) (lf 1130517865612050452) (lf 15101321375) (lf 15101321375)) (node (lf 3187075) (lf 108862657576996) (lf 3187075) (lf 3187075))) (node (node (lf 84122707067016) (lf 10469310492) (lf 84122707067016) (lf 84122707067016)) (node (lf 8389107741) (lf 8265105211006091182126) (lf 8389107741) (lf 8389107741)) (node (lf 139104127639757) (lf 91269867831334) (lf 139104127639757) (lf 139104127639757)) (node (lf 954849988058832926) (lf 7674638259462424887334) (lf 954849988058832926) (lf 954849988058832926))))) (node (node (node (node (lf 1204363) (lf 123158389325864) (lf 107759119401016) (lf 1204363)) (node (lf 8191210140077751713934) (lf 7084369465202851627036) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 117659824472116) (lf 8523341871) (lf 8523341871)) (node (lf 131407344877742) (lf 96767426084912) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 684626317392527492) (lf 9371630615761105649680) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745468587) (lf 9297969747952281223198) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 139651399532616) (lf 57729796874249) (lf 57729796874249)) (node (lf 3547567) (lf 91268592222216) (lf 3547567) (lf 3547567))) (node (node (lf 9346855575561) (lf 9371846788543219826704) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416622097) (lf 12214255656) (lf 35737416622097) (lf 35737416622097)) (node (lf 1761367) (lf 698139315498287116) (lf 1761367) (lf 1761367)) (node (lf 3293509) (lf 6125057700878335901710) (lf 3293509) (lf 3293509))) (node (node (lf 7822230220957885309060) (lf 100065759117336) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 104465886920854) (lf 9371864818334892130348) (lf 104465886920854) (lf 104465886920854)) (node (lf 1892515) (lf 11007123492) (lf 1892515) (lf 1892515)) (node (lf 878296495001272336) (lf 130853695766576) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 9463472261) (lf 1135006070465912884) (lf 9463472261) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 7896107269240841109532) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702576) (lf 7896107283534492270646) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852679219) (lf 1130517868833275972) (lf 7852679219) (lf 7852679219))) (node (node (lf 42333143965709) (lf 918813493921382416) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238059478307602444) (lf 7527172388865490616350) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162629) (lf 9298122895628379537484) (lf 59928820162629) (lf 59928820162629)) (node (lf 3424537) (lf 747672311913824264) (lf 3424537) (lf 3424537))) (node (node (lf 97316511015049) (lf 9372080975723843518480) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751766673) (lf 954875276826345512) (lf 106114751766673) (lf 106114751766673)) (node (lf 1843413) (lf 85221547343884) (lf 1843413) (lf 1843413)) (node (lf 3490145) (lf 129752305074196) (lf 3490145) (lf 3490145))) (node (node (lf 100615582834823) (lf 8265060162915189489688) (lf 100615582834823) (lf 100615582834823)) (node (lf 516147) (lf 8264952088618760306734) (lf 516147) (lf 516147)) (node (lf 15906676933) (lf 15838961772) (lf 15906676933) (lf 15906676933)) (node (lf 1008913529116033048) (lf 13288407110) (lf 1008913529116033048) (lf 1008913529116033048)))) (node (node (node (lf 2617368583) (lf 13691805772) (lf 2617368583) (lf 2617368583)) (node (lf 100617059360903) (lf 9371900838335818137628) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 8265105215404137693238) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056435) (lf 138001997791302) (lf 2056435) (lf 2056435))) (node (node (lf 112711552868493) (lf 9371720687753653223440) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709976289488437388) (lf 9298122870339612098590) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062963875027648652) (lf 9371909876321398472788) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3162407) (lf 891787499989942280) (lf 3162407) (lf 3162407))) (node (node (lf 12013707411) (lf 6641539518842936737816) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 7084333445201925619756) (lf 1482805) (lf 1482805)) (node (lf 1663131) (lf 1071941932995690510) (lf 1663131) (lf 1663131)) (node (lf 3195253) (lf 7305649325995941199894) (lf 3195253) (lf 3195253))) (node (node (lf 31337759301653) (lf 6346391615862070296604) (lf 31337759301653) (lf 31337759301653)) (node (lf 1400987) (lf 7822338317239982850094) (lf 1400987) (lf 1400987)) (node (lf 7047028777) (lf 1071946881670430756) (lf 7047028777) (lf 7047028777)) (node (lf 1134992876326379548) (lf 747687701855387684) (lf 1134992876326379548) (lf 1134992876326379548)))) (node (node (node (lf 22541666164743) (lf 963886874261880899) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727112241161) (lf 7084324430306089467934) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023044231) (lf 8265096213702441074752) (lf 127008023044231) (lf 127008023044231)) (node (lf 2072801) (lf 1130534364192292972) (lf 2072801) (lf 2072801))) (node (node (lf 9961376916589078724614) (lf 7527091316375616405520) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 96218744414351) (lf 819750793317302312) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159329734800) (lf 85221278416904) (lf 123159329734800) (lf 123159329734800)) (node (lf 3211577) (lf 738667308461096972) (lf 3211577) (lf 3211577))) (node (node (lf 117108525670547) (lf 8264916047727113371672) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517749035156) (lf 8264961094718503436332) (lf 99517749035156) (lf 99517749035156)) (node (lf 1144037465621446814) (lf 1071941933398343700) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3473789) (lf 130852890460196) (lf 3473789) (lf 3473789))) (node (node (lf 1269899) (lf 1134992876326158364) (lf 1269899) (lf 1269899)) (node (lf 16980123837) (lf 7527091336166825705524) (lf 16980123837) (lf 16980123837)) (node (lf 130307497500845) (lf 1130534359494672422) (lf 130307497500845) (lf 130307497500845)) (node (lf 94568939094056) (lf 8781587019075087368230) (lf 94568939094056) (lf 94568939094056)))))) (node (node (node (node (node (lf 548875) (lf 100059182333987) (lf 1062946276330897456) (lf 548875)) (node (lf 103364630364300) (lf 7895981168451274506268) (lf 103364630364300) (lf 103364630364300)) (node (lf 16980091053) (lf 8265006135112823734324) (lf 16980091053) (lf 16980091053)) (node (lf 1135037413930401964) (lf 1130511270421233712) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 79790579942186610048679940) (lf 1144052852273938499) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 8264916051025648255006) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575395639430) (lf 9371954901322555981888) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 3187075) (lf 16845291636) (lf 3187075) (lf 3187075))) (node (node (lf 96216999387271) (lf 7379562399781945344016) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959783715651750) (lf 1008901980485435432) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1130512367248523272) (lf 14295916691) (lf 14295916691)) (node (lf 3522875) (lf 82472901722126) (lf 3522875) (lf 3522875))) (node (node (lf 99516071190661) (lf 8264925054926368129048) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424767508519) (lf 7896071249239915102252) (lf 65424767508519) (lf 65424767508519)) (node (lf 843877) (lf 738675561106538518) (lf 843877) (lf 843877)) (node (lf 3441023) (lf 108862791794726) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1089541) (lf 918841537910636588) (lf 891820485338775620) (lf 1089541)) (node (lf 1351843) (lf 8264961085922410414108) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 8265105214304626065460) (lf 17114341567) (lf 17114341567)) (node (lf 7449976881) (lf 114359611818040) (lf 7449976881) (lf 7449976881))) (node (node (lf 900803498022609028) (lf 6420178585559972954128) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8633859947400709554314) (lf 7896026205547059920926) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399367) (lf 9372081006510169096264) (lf 14027399367) (lf 14027399367)) (node (lf 3195149) (lf 114358336749576) (lf 3195149) (lf 3195149))) (node (node (lf 26939175837705) (lf 9371864802941729341456) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288703017) (lf 12885426216) (lf 3288703017) (lf 3288703017)) (node (lf 14430134423) (lf 747682759690207244) (lf 14430134423) (lf 14430134423)) (node (lf 3293511) (lf 792711603501269006) (lf 3293511) (lf 3293511))) (node (node (lf 47830433718279) (lf 105563317338136) (lf 47830433718279) (lf 47830433718279)) (node (lf 35737953558569) (lf 139649520484396) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876069) (lf 16845766704) (lf 1876069) (lf 1876069)) (node (lf 918841536031588368) (lf 852024) (lf 918841536031588368) (lf 918841536031588368)))) (node (node (node (lf 11074117765) (lf 963877534855512118) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 7822338307344378200092) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115624304816) (lf 7822338321638029361206) (lf 106115624304816) (lf 106115624304816)) (node (lf 13724936101522781798452) (lf 1130534361507938372) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 86321394720907) (lf 1143993478645350416) (lf 86321394720907) (lf 86321394720907)) (node (lf 103915728511141) (lf 8265060166213724373022) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871749) (lf 123159530176596) (lf 130305886871749) (lf 130305886871749)) (node (lf 3359007) (lf 8707655911099364409352) (lf 3359007) (lf 3359007))) (node (node (lf 114910844559501) (lf 7084252369413516525592) (lf 114910844559501) (lf 114910844559501)) (node (lf 105564995944592) (lf 15033172008) (lf 105564995944592) (lf 105564995944592)) (node (lf 1843353) (lf 10403037198) (lf 1843353) (lf 1843353)) (node (lf 3260771) (lf 90170020102166) (lf 3260771) (lf 3260771))) (node (node (lf 118208171532423) (lf 123155503644696) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548467) (lf 9297978763947629002798) (lf 1548467) (lf 1548467)) (node (lf 7986815079) (lf 1269878) (lf 7986815079) (lf 7986815079)) (node (lf 89620666974236) (lf 129756331606096) (lf 89620666974236) (lf 89620666974236)))) (node (node (node (lf 9597689991) (lf 1144026468625399884) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 9371954881531346681884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377247941) (lf 7822320312737077985344) (lf 125908377247941) (lf 125908377247941)) (node (lf 2089087) (lf 1130533262801600592) (lf 2089087) (lf 2089087))) (node (node (lf 6346382602072256233604) (lf 7822203192758487072784) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 25841409253391) (lf 783720896249823272) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448785) (lf 9372081014206750490710) (lf 5436448785) (lf 5436448785)) (node (lf 3309867) (lf 6051171644292049518604) (lf 3309867) (lf 3309867))) (node (node (lf 1220629) (lf 9297870665461944008728) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 8264925065921484406828) (lf 64325255864357) (lf 64325255864357)) (node (lf 794653) (lf 738675560972320788) (lf 794653) (lf 794653)) (node (lf 3162487) (lf 7674728322658879438870) (lf 3162487) (lf 3162487))) (node (node (lf 1261038683667218452) (lf 9297870667660967264284) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362575917) (lf 123156980039726) (lf 4362575917) (lf 4362575917)) (node (lf 15906726059) (lf 137999849816102) (lf 15906726059) (lf 15906726059)) (node (lf 107212987236382) (lf 882795691481956388) (lf 107212987236382) (lf 107212987236382))))) (node (node (node (node (lf 1138821) (lf 112161125400616) (lf 8781587024572645507120) (lf 1138821)) (node (lf 157234323775502) (lf 95667980976156) (lf 157234323775502) (lf 157234323775502)) (node (lf 4362592303) (lf 8265042163909842763828) (lf 4362592303) (lf 4362592303)) (node (lf 8523735147) (lf 1130517867491098672) (lf 8523735147) (lf 8523735147))) (node (node (lf 79791760605869320014209030) (lf 6420151563962208682000) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128457) (lf 95668115193886) (lf 57727649128457) (lf 57727649128457)) (node (lf 40136939708425) (lf 7896125307828606435400) (lf 40136939708425) (lf 40136939708425)) (node (lf 3293443) (lf 81372987424776) (lf 3293443) (lf 3293443))) (node (node (lf 6420178585566483398790) (lf 8265006115321614434320) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189365801) (lf 918833285130780712) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 137997836943368) (lf 1744981) (lf 1744981)) (node (lf 3440961) (lf 96766553096206) (lf 3440961) (lf 3440961))) (node (node (lf 117110136348821) (lf 7379508360984463310872) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 9298059827641410191404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 891797948437413910) (lf 1925349) (lf 1925349)) (node (lf 878285499884830736) (lf 11141038118) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 4630585349) (lf 1135014320024813612) (lf 936857581124190278) (lf 4630585349)) (node (lf 1351717) (lf 105563585773596) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 9372080995515052818484) (lf 12819226783) (lf 12819226783)) (node (lf 7315726417) (lf 138004547862584) (lf 7315726417) (lf 7315726417))) (node (node (lf 13624254603) (lf 9297870661063897497616) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 7379562407478526738462) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455598217) (lf 138552156323916) (lf 114912455598217) (lf 114912455598217)) (node (lf 3457297) (lf 9127772168) (lf 3457297) (lf 3457297))) (node (node (lf 10035389073414974177288) (lf 138548129792016) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737416572945) (lf 13422362664) (lf 35737416572945) (lf 35737416572945)) (node (lf 999917328870719638) (lf 891797947766325260) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3490135) (lf 90169885884436) (lf 3490135) (lf 3490135))) (node (node (lf 84023517546404981246148614) (lf 109961363914776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542169) (lf 8265105209906579554348) (lf 35737953542169) (lf 35737953542169)) (node (lf 7047258149) (lf 16845930564) (lf 7047258149) (lf 7047258149)) (node (lf 1135014318145765392) (lf 108864805060676) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 13221798021) (lf 918841539252813888) (lf 13221798021) (lf 13221798021)) (node (lf 1026919682161262724) (lf 116558702215196) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 116560447045686) (lf 1630403) (lf 1630403)) (node (lf 69826975031351) (lf 936857584546742342) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 112710479093899) (lf 7084324422609508073488) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304007577741) (lf 123155906297886) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 138552827412566) (lf 114912724033677) (lf 114912724033677)) (node (lf 3490079) (lf 1062924286098341896) (lf 3490079) (lf 3490079))) (node (node (lf 7674638247921714299016) (lf 7822122132363240767512) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7717953587) (lf 1135023662652096552) (lf 7717953587) (lf 7717953587)) (node (lf 1827019) (lf 792718756098211854) (lf 1827019) (lf 1827019)) (node (lf 3211625) (lf 108861718052886) (lf 3211625) (lf 3211625))) (node (node (lf 7895918115861830975622) (lf 9298113859841822457880) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 105564793733166) (lf 1564851) (lf 1564851)) (node (lf 7449927719) (lf 1130500274499485732) (lf 7449927719) (lf 7449927719)) (node (lf 878297595318222876) (lf 15838576744) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 900806791724859422) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 8265060184905422045248) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114718431) (lf 114359612129360) (lf 17114718431) (lf 17114718431))) (node (node (lf 7527046286980775231620) (lf 7084360451406527102992) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91277957943850287122169870) (lf 918828887084204072) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223377) (lf 1130481580922486792) (lf 6510223377) (lf 6510223377)) (node (lf 3457325) (lf 90169349013516) (lf 3457325) (lf 3457325))) (node (node (lf 46732801155093) (lf 864774695634141208) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 7379508371979579588652) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1024077) (lf 891797948303196180) (lf 1024077) (lf 1024077)) (node (lf 3309943) (lf 96768029491236) (lf 3309943) (lf 3309943))) (node (node (lf 10268893333) (lf 810733698323644444) (lf 10268893333) (lf 10268893333)) (node (lf 8389107765) (lf 8265096203806836424750) (lf 8389107765) (lf 8389107765)) (node (lf 8389501005) (lf 1130512369261789222) (lf 8389501005) (lf 8389501005)) (node (lf 918821190502998046) (lf 882795693897973796) (lf 918821190502998046) (lf 918821190502998046))))) (node (node (node (node (lf 1204359) (lf 1597480) (lf 1071953475720249392) (lf 1204359)) (node (lf 999886538786652302) (lf 7379508363183486566428) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309023) (lf 8265060178308352278580) (lf 4228309023) (lf 4228309023)) (node (lf 140203773452463) (lf 1071953478740197424) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84122371432581) (lf 7822104113566684741648) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020251147) (lf 9371729702649489375262) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874309) (lf 117661166649416) (lf 57729796874309) (lf 57729796874309)) (node (lf 3449251) (lf 7674521149379438624776) (lf 3449251) (lf 3449251))) (node (node (lf 783713206245908614) (lf 109960827043856) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737416622121) (lf 1144013269854748712) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 137997837041672) (lf 117112149942421) (lf 117112149942421)) (node (lf 3547567) (lf 129751902421006) (lf 3547567) (lf 3547567))) (node (node (lf 7822230220957885309074) (lf 9371756720948718764056) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 104465887019174) (lf 7896125292435443646508) (lf 104465887019174) (lf 104465887019174)) (node (lf 1925351) (lf 85222218334230) (lf 1925351) (lf 1925351)) (node (lf 107212047712272) (lf 114361021104176) (lf 107212047712272) (lf 107212047712272)))) (node (node (node (lf 2483200005) (lf 819754092724666420) (lf 8781713142954398154832) (lf 2483200005)) (node (lf 55528894341157) (lf 9371810766343270563868) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806208975238779568176) (lf 9298023804341949300790) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1657385143260282928) (lf 891820488761327684) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1155085) (lf 819734300642836496) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 8265006123018195828766) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 9298113888429124780108) (lf 13758980235) (lf 13758980235)) (node (lf 3326229) (lf 8707601867903835865096) (lf 3326229) (lf 3326229))) (node (node (lf 79724190736521) (lf 9371900831738748370960) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751783085) (lf 1135017065582231592) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843415) (lf 137998105378828) (lf 1843415) (lf 1843415)) (node (lf 3408225) (lf 108861583835156) (lf 3408225) (lf 3408225))) (node (node (lf 87421443301511) (lf 112160387203096) (lf 87421443301511) (lf 87421443301511)) (node (lf 11511025036863824265240) (lf 9371954890327439704108) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 7852564549) (lf 16846028880) (lf 7852564549) (lf 7852564549)) (node (lf 918841536568459288) (lf 130855037943876) (lf 918841536568459288) (lf 918841536568459288)))) (node (node (node (lf 2617319431) (lf 13422362691) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 139648446742556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 7896161326730020814902) (lf 46734412161093) (lf 46734412161093)) (node (lf 13798732086115580952630) (lf 1130533262130511942) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 112709673787525) (lf 7822194185559232315408) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707655931444491223180) (lf 9298113863140357341214) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 936861435992506508) (lf 139654889193596) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3260709) (lf 882780300735184904) (lf 3260709) (lf 3260709))) (node (node (lf 1204243) (lf 9371648634557661675544) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1144037459110920232) (lf 12282388627) (lf 12282388627)) (node (lf 2056403) (lf 936833944174329870) (lf 2056403) (lf 2056403)) (node (lf 3457393) (lf 130851950936086) (lf 3457393) (lf 3457393))) (node (node (lf 7896026205551422750854) (lf 9298167903037351002136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 109962840309806) (lf 1466539) (lf 1466539)) (node (lf 16040911047) (lf 891802896575283236) (lf 16040911047) (lf 16040911047)) (node (lf 10469531676) (lf 15838658668) (lf 10469531676) (lf 10469531676)))) (node (node (node (lf 13355901063) (lf 16912449603) (lf 13355901063) (lf 13355901063)) (node (lf 57727649128487) (lf 1144001175226744862) (lf 57727649128487) (lf 57727649128487)) (node (lf 1630279) (lf 123158187999296) (lf 1630279) (lf 1630279)) (node (lf 2089185) (lf 16845275240) (lf 2089185) (lf 2089185))) (node (node (lf 17043571204103) (lf 9371756716550672252944) (lf 17043571204103) (lf 17043571204103)) (node (lf 97318524477583) (lf 1008900880973791272) (lf 97318524477583) (lf 97318524477583)) (node (lf 123159329734856) (lf 738675560167014408) (lf 123159329734856) (lf 123159329734856)) (node (lf 3424565) (lf 130851279847436) (lf 3424565) (lf 3424565))) (node (node (lf 86321931657363) (lf 6715389545532692463640) (lf 86321931657363) (lf 86321931657363)) (node (lf 846776247694688404) (lf 9297969755648862617644) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 17114587351) (lf 85222084116500) (lf 17114587351) (lf 17114587351)) (node (lf 3219847) (lf 114360215797796) (lf 3219847) (lf 3219847))) (node (node (lf 1286299) (lf 954848888546983964) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 9298167915131978907694) (lf 12953559221) (lf 12953559221)) (node (lf 139104127639725) (lf 137999850209318) (lf 139104127639725) (lf 139104127639725)) (node (lf 963877533244899358) (lf 792724800862027814) (lf 963877533244899358) (lf 963877533244899358))))) (node (node (node (node (lf 1597579) (lf 138551552344104) (lf 114356189265976) (lf 1597579)) (node (lf 303139) (lf 7379517370382741323804) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 123157382692916) (lf 8523341855) (lf 8523341855)) (node (lf 139654017663150) (lf 138000521412656) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7379382255801213173892) (lf 702640709391581200) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234443) (lf 9371756724247253647390) (lf 11611234443) (lf 11611234443)) (node (lf 99135754491495030974873608) (lf 9371900862525073948744) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 3178761) (lf 96766150443016) (lf 3178761) (lf 3178761))) (node (node (lf 26939175854093) (lf 112159850332176) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477615) (lf 954863182198259752) (lf 4362477615) (lf 4362477615)) (node (lf 65426780905495) (lf 698140415009931276) (lf 65426780905495) (lf 65426780905495)) (node (lf 3342661) (lf 738668407972724750) (lf 3342661) (lf 3342661))) (node (node (lf 1237015) (lf 7822239225953552613400) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 116559775957036) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990891) (lf 16845668388) (lf 1990891) (lf 1990891)) (node (lf 878297594512916496) (lf 11812110384) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 10000343173) (lf 1144013269854871604) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 8265042150715703230492) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1441187619047669808) (lf 8265042165009354391606) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16309182643) (lf 107762542248004) (lf 16309182643) (lf 16309182643))) (node (node (lf 42334217707533) (lf 9664004112) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292645) (lf 109961766567966) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 9298167931624653324364) (lf 44535388872717) (lf 44535388872717)) (node (lf 3490073) (lf 8707610875103090622472) (lf 3490073) (lf 3490073))) (node (node (lf 114908697059465) (lf 5829873772398985314328) (lf 114908697059465) (lf 114908697059465)) (node (lf 105564995961004) (lf 963882476215304232) (lf 105564995961004) (lf 105564995961004)) (node (lf 1745097) (lf 137998105477132) (lf 1745097) (lf 1745097)) (node (lf 3514795) (lf 9933078548) (lf 3514795) (lf 3514795))) (node (node (lf 100615985488019) (lf 9298077831044803428376) (lf 100615985488019) (lf 100615985488019)) (node (lf 516139) (lf 7527091332868290822190) (lf 516139) (lf 516139)) (node (lf 15906676901) (lf 16846258284) (lf 15906676901) (lf 15906676901)) (node (lf 1134990677303123992) (lf 129755660517446) (lf 1134990677303123992) (lf 1134990677303123992)))) (node (node (node (lf 4764852231) (lf 954875276826345539) (lf 4764852231) (lf 4764852231)) (node (lf 127005875364007) (lf 8265105201110486532124) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 9298122883533751631926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2056427) (lf 108862053990470) (lf 2056427) (lf 2056427))) (node (node (lf 95118293049477) (lf 7084333429808762830864) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 9371909846634584522782) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 9298167936022699835476) (lf 1712209) (lf 1712209)) (node (lf 3211559) (lf 936823496263729160) (lf 3211559) (lf 3211559))) (node (node (lf 14161191059) (lf 7084261376612771282968) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579237) (lf 7379481350381815316524) (lf 31339638579237) (lf 31339638579237)) (node (lf 1126021966727823514) (lf 1130534357884059662) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3228021) (lf 792716001547780118) (lf 3228021) (lf 3228021))) (node (node (lf 31337759301641) (lf 6715326497336932417564) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056363) (lf 8265060175009817395246) (lf 2056363) (lf 2056363)) (node (lf 13282128667113555558440) (lf 137999716089892) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 1135014318951071772) (lf 747687705076613156) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 22541666230281) (lf 1135023662652096579) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061861) (lf 7527046288075924013086) (lf 31339370061861) (lf 31339370061861)) (node (lf 1035945575462789314) (lf 9298113881832055013440) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2072769) (lf 138004547928172) (lf 2072769) (lf 2072769))) (node (node (lf 9961448974183116652550) (lf 7822239221555506102288) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384971431) (lf 864786790262095912) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159329702032) (lf 137997836550152) (lf 123159329702032) (lf 123159329702032)) (node (lf 3277113) (lf 7231862344203410636812) (lf 3277113) (lf 3277113))) (node (node (lf 117110136283283) (lf 9371720692151699734552) (lf 117110136283283) (lf 117110136283283)) (node (lf 846776247694688404) (lf 9297978762848117375020) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1843297) (lf 1130534358286712852) (lf 1843297) (lf 1843297)) (node (lf 3539325) (lf 11006804004) (lf 3539325) (lf 3539325))) (node (node (lf 1286173) (lf 6715389547731715719196) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 8264961099116549947444) (lf 12685058221) (lf 12685058221)) (node (lf 139104127393965) (lf 137999850324006) (lf 139104127393965) (lf 139104127393965)) (node (lf 107213926793256) (lf 1062940778773151782) (lf 107213926793256) (lf 107213926793256)))))) (node (node (node (node (node (lf 548883) (lf 107214597963816) (lf 8707746005082144538672) (lf 548883)) (node (lf 846763051944411276) (lf 8264916049926136627228) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16980091037) (lf 109963242962996) (lf 16980091037) (lf 16980091037)) (node (lf 9298226494919463764140) (lf 891809493645049904) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79791760533807327459983364) (lf 1144052856904466556) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 9297933719155262193694) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 9372081002112122585152) (lf 1646665) (lf 1646665)) (node (lf 3195139) (lf 5460866824533992112136) (lf 3195139) (lf 3195139))) (node (node (lf 96217938927759) (lf 7527136352371890192400) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715651726) (lf 819754091852234792) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309215443) (lf 936833943771676680) (lf 16309215443) (lf 16309215443)) (node (lf 3350935) (lf 6051207674188580175886) (lf 3350935) (lf 3350935))) (node (node (lf 117110136316053) (lf 9297942723055982067736) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424767508503) (lf 8265006130714777223212) (lf 65424767508503) (lf 65424767508503)) (node (lf 942183) (lf 792718756635082774) (lf 942183) (lf 942183)) (node (lf 3473791) (lf 114360350015526) (lf 3473791) (lf 3473791)))) (node (node (node (lf 872488965) (lf 11543273516) (lf 936856481612562500) (lf 872488965)) (node (lf 1368227) (lf 9297978754052024352796) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 9371909858729212428340) (lf 12819292335) (lf 12819292335)) (node (lf 7449944145) (lf 138002668585016) (lf 7449944145) (lf 7449944145))) (node (node (lf 1006739467) (lf 7379409277394614468624) (lf 1006739467) (lf 1006739467)) (node (lf 1417261) (lf 8264961087021922041886) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 116561923440716) (lf 114912455614601) (lf 114912455614601)) (node (lf 3244301) (lf 9127657480) (lf 3244301) (lf 3244301))) (node (node (lf 44531361882121) (lf 116557896908816) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416605713) (lf 954868679756480552) (lf 35737416605713) (lf 35737416605713)) (node (lf 14967038151) (lf 792718755963994124) (lf 14967038151) (lf 14967038151)) (node (lf 3342663) (lf 792711606722494478) (lf 3342663) (lf 3342663))) (node (node (lf 47832447000599) (lf 7896071238244798824472) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558553) (lf 7896161321232462676012) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315726437) (lf 1269816) (lf 7315726437) (lf 7315726437)) (node (lf 9664225296) (lf 15838576696) (lf 9664225296) (lf 9664225296)))) (node (node (node (lf 13221601413) (lf 1008906378532012067) (lf 13221601413) (lf 13221601413)) (node (lf 810742502000967812) (lf 7896125283639350624284) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 7896125297933001785398) (lf 565315) (lf 565315)) (node (lf 13724904574675183108148) (lf 107762542346308) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 95117487743115) (lf 6420241635954756255760) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390243469) (lf 9298077834343338311710) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 138552693194836) (lf 112713566560397) (lf 112713566560397)) (node (lf 3408159) (lf 882780298319167496) (lf 3408159) (lf 3408159))) (node (node (lf 114910844559497) (lf 7379400274593406222360) (lf 114910844559497) (lf 114910844559497)) (node (lf 1466419) (lf 16912449576) (lf 1466419) (lf 1466419)) (node (lf 1646745) (lf 16845488142) (lf 1646745) (lf 1646745)) (node (lf 3309923) (lf 91269531746326) (lf 3309923) (lf 3309923))) (node (node (lf 118209782210711) (lf 138548666662936) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548459) (lf 9371765740242601426990) (lf 1548459) (lf 1548459)) (node (lf 7047274567) (lf 2056310) (lf 7047274567) (lf 7047274567)) (node (lf 107212853018652) (lf 130855843250256) (lf 107212853018652) (lf 107212853018652)))) (node (node (node (lf 10134560903) (lf 14227767363) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 9372080982320913285148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 112163071557696) (lf 117111747289221) (lf 117111747289221)) (node (lf 210015244697662) (lf 1071971070926241872) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 7526974222789667537028) (lf 8264925050528321617936) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 34637770711055) (lf 810742494416699432) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510223433) (lf 9372081019704308629600) (lf 6510223433) (lf 6510223433)) (node (lf 3375405) (lf 666609714423037964) (lf 3375405) (lf 3375405))) (node (node (lf 29139004465171) (lf 9371657641756916432920) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864341) (lf 9297942734051098345516) (lf 64325255864341) (lf 64325255864341)) (node (lf 696397) (lf 1130493676355878932) (lf 696397) (lf 696397)) (node (lf 3211639) (lf 882787997316579350) (lf 3211639) (lf 3211639))) (node (node (lf 1261038683667218440) (lf 9371657643955939688476) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362575901) (lf 138550143057966) (lf 4362575901) (lf 4362575901)) (node (lf 16040943787) (lf 882796796832153638) (lf 16040943787) (lf 16040943787)) (node (lf 810734798842003486) (lf 90166933258276) (lf 810734798842003486) (lf 810734798842003486))))) (node (node (node (node (lf 1204357) (lf 112163272884264) (lf 936845487301591088) (lf 1204357)) (node (lf 1288063580368977934) (lf 7822203199355556839452) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4362592287) (lf 9371846808334429126708) (lf 4362592287) (lf 4362592287)) (node (lf 8523735143) (lf 96767425970224) (lf 8523735143) (lf 8523735143))) (node (node (lf 79791760605869320014209028) (lf 7084234350616960499728) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999369) (lf 7822203200455068467230) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874311) (lf 9298077857433082495048) (lf 57729796874311) (lf 57729796874311)) (node (lf 3318163) (lf 6124994647185017716744) (lf 3318163) (lf 3318163))) (node (node (lf 711647915559436422) (lf 9298023783451228373008) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416622125) (lf 954862082686615592) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135043605) (lf 1130533257969762312) (lf 64327135043605) (lf 64327135043605)) (node (lf 3473729) (lf 9529917454) (lf 3473729) (lf 3473729))) (node (node (lf 117110136283269) (lf 98966247473176) (lf 117110136283269) (lf 117110136283269)) (node (lf 100617327796375) (lf 9371846803936382615596) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 1130512368188047382) (lf 1990885) (lf 1990885)) (node (lf 878287698908119056) (lf 11811618864) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 1409392645) (lf 918829992434565166) (lf 1062963868517335120) (lf 1409392645)) (node (lf 29140078370853) (lf 7896071240443822080028) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 7527136373262611120182) (lf 17114325167) (lf 17114325167)) (node (lf 7315726385) (lf 138004682096696) (lf 7315726385) (lf 7315726385))) (node (node (lf 11476787339) (lf 9371657637358869921808) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 7527136360068471586846) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490495625) (lf 139651667968076) (lf 13490495625) (lf 13490495625)) (node (lf 3490065) (lf 6125057697579801018376) (lf 3490065) (lf 3490065))) (node (node (lf 10035389090457605750796) (lf 139647641436176) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477609) (lf 954873077803057192) (lf 4362477609) (lf 4362477609)) (node (lf 15101255893) (lf 1130512367516958732) (lf 15101255893) (lf 15101255893)) (node (lf 3539287) (lf 91269397528596) (lf 3539287) (lf 3539287))) (node (node (lf 87421443301523) (lf 7822320290746845429784) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339638497305) (lf 9298122878036193493036) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852630117) (lf 13288824902) (lf 7852630117) (lf 7852630117)) (node (lf 1144021517400522768) (lf 114362363281476) (lf 1144021517400522768) (lf 1144021517400522768)))) (node (node (node (lf 1105927) (lf 12885450816) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 117658213859356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 117659958689846) (lf 1663171) (lf 1663171)) (node (lf 13798732086116386390102) (lf 1130517868967493702) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 112711552835723) (lf 7379472327789397770256) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739076749) (lf 138549069316126) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 139652339056726) (lf 130306155323533) (lf 130306155323533)) (node (lf 3178789) (lf 74774709993480) (lf 3178789) (lf 3178789))) (node (node (lf 936845489248256140) (lf 7895909108658213191704) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12282405043) (lf 1008923970718318632) (lf 12282405043) (lf 12282405043)) (node (lf 2056415) (lf 882790748645785614) (lf 2056415) (lf 2056415)) (node (lf 3309929) (lf 114359276273686) (lf 3309929) (lf 3309929))) (node (node (lf 7896026205551489900690) (lf 9371900836136794882072) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564843) (lf 7896071250339426730030) (lf 1564843) (lf 1564843)) (node (lf 7986798663) (lf 90170355810340) (lf 7986798663) (lf 7986798663)) (node (lf 864776894858919964) (lf 15972810856) (lf 864776894858919964) (lf 864776894858919964)))) (node (node (node (lf 11208351879) (lf 15033172003) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 918821190502776862) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 9298077853035035983936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1148555359906676926) (lf 138004547862632) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 7527046286980976582788) (lf 7379508356586416799760) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318524510375) (lf 11543085096) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724066449) (lf 1130485978969063432) (lf 114912724066449) (lf 114912724066449)) (node (lf 3359023) (lf 96766418878476) (lf 3359023) (lf 3359023))) (node (node (lf 46732801187861) (lf 900803493189976088) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337364) (lf 7527082324569524437036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 630813) (lf 1130512368053829652) (lf 630813) (lf 630813)) (node (lf 3342711) (lf 11006312484) (lf 3342711) (lf 3342711))) (node (node (lf 10268893321) (lf 864776894657396764) (lf 10268893321) (lf 10268893321)) (node (lf 4094009373) (lf 9298113871936450363438) (lf 4094009373) (lf 4094009373)) (node (lf 8389500973) (lf 936839992360697894) (lf 8389500973) (lf 8389500973)) (node (lf 10603749406) (lf 891802893152731172) (lf 10603749406) (lf 10603749406))))) (node (node (node (node (lf 1335431) (lf 116561319460904) (lf 8781713125362212110384) (lf 1335431)) (node (lf 999903581552459926) (lf 98966515908636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341879) (lf 9298077846437966217268) (lf 8523341879) (lf 8523341879)) (node (lf 139654017663206) (lf 1130534360165761072) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 110510650499205) (lf 8264825971336519286800) (lf 110510650499205) (lf 110510650499205)) (node (lf 7181017131) (lf 98966650126366) (lf 7181017131) (lf 7181017131)) (node (lf 44535120437257) (lf 123158724870216) (lf 44535120437257) (lf 44535120437257)) (node (lf 3482023) (lf 675614717875765256) (lf 3482023) (lf 3482023))) (node (node (lf 783713206178758790) (lf 8265042144118633463824) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189333009) (lf 864791188308672552) (lf 26941189333009) (lf 26941189333009)) (node (lf 14295802005) (lf 137997837058056) (lf 14295802005) (lf 14295802005)) (node (lf 3195205) (lf 130851414065166) (lf 3195205) (lf 3195205))) (node (node (lf 7822230218758660702340) (lf 7084369463003828371480) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 104465887019158) (lf 8265060173910305767468) (lf 104465887019158) (lf 104465887019158)) (node (lf 1990887) (lf 137998776467478) (lf 1990887) (lf 1990887)) (node (lf 774708755769425936) (lf 11812012080) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 4630683653) (lf 918833285130903604) (lf 1071986461069115496) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 109961632350236) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11806208975238779568176) (lf 109963377180726) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1657384043480219696) (lf 1130512371275055172) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 24740957888523) (lf 864770297587630096) (lf 24740957888523) (lf 24740957888523)) (node (lf 90673421184014633310388236) (lf 9298023791147809767454) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1053954476615417994) (lf 9371900864724097204300) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 3162391) (lf 6494001586253917896712) (lf 3162391) (lf 3162391))) (node (node (lf 97316511015053) (lf 9298167898639304491024) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524526737) (lf 1144024264971190312) (lf 97318524526737) (lf 97318524526737)) (node (lf 1761481) (lf 1071941932861472780) (lf 1761481) (lf 1761481)) (node (lf 3440993) (lf 114359142055956) (lf 3440993) (lf 3440993))) (node (node (lf 100615985504407) (lf 7822338305145354944536) (lf 100615985504407) (lf 100615985504407)) (node (lf 516157) (lf 9372080991117006307372) (lf 516157) (lf 516157)) (node (lf 7852564517) (lf 1269864) (lf 7852564517) (lf 7852564517)) (node (lf 10201096216) (lf 13154304068) (lf 10201096216) (lf 10201096216)))) (node (node (node (lf 4764803079) (lf 13423370312) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 8265096193911231774748) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 8265096208204882935862) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2072827) (lf 1071965573368102982) (lf 2072827) (lf 2072827))) (node (node (lf 95118293082253) (lf 8264916043329066860560) (lf 95118293082253) (lf 95118293082253)) (node (lf 8707709976289488486540) (lf 9371900839435329765406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062963875027697804) (lf 8265105231896812109908) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3309861) (lf 882780301674709000) (lf 3309861) (lf 3309861))) (node (node (lf 1543675923) (lf 6346391613663047041048) (lf 1543675923) (lf 1543675923)) (node (lf 16308953267) (lf 1144052852273938472) (lf 16308953267) (lf 16308953267)) (node (lf 1728667) (lf 1130517865209397262) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 10067296278) (lf 3482023) (lf 3482023))) (node (node (lf 1253401) (lf 9371954879332323426328) (lf 1253401) (lf 1253401)) (node (lf 1466523) (lf 8265042160611307880494) (lf 1466523) (lf 1466523)) (node (lf 16040911015) (lf 1130512369127571492) (lf 16040911015) (lf 16040911015)) (node (lf 13087506460) (lf 15972876398) (lf 13087506460) (lf 13087506460)))) (node (node (node (lf 13356032135) (lf 16913031292) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 6420241643651337650206) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736542807803314182) (lf 138551351017536) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2089153) (lf 10402840680) (lf 2089153) (lf 2089153))) (node (node (lf 25840603766799) (lf 7084369458605781860368) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221927) (lf 1135001672419213352) (lf 131403519221927) (lf 131403519221927)) (node (lf 1008921229187940496) (lf 1130494775062216712) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3424567) (lf 9396207628) (lf 3424567) (lf 3424567))) (node (node (lf 99516071190675) (lf 7527046284777389129752) (lf 99516071190675) (lf 99516071190675)) (node (lf 103366241173668) (lf 100067101294636) (lf 103366241173668) (lf 103366241173668)) (node (lf 14967038111) (lf 137998642249748) (lf 14967038111) (lf 14967038111)) (node (lf 3391869) (lf 11006705700) (lf 3391869) (lf 3391869))) (node (node (lf 1302683) (lf 963856087935942684) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 9371954891426951331886) (lf 12953559213) (lf 12953559213)) (node (lf 139104127590605) (lf 1130533259983028262) (lf 139104127590605) (lf 139104127590605)) (node (lf 1134993975838007326) (lf 91266444886054) (lf 1134993975838007326) (lf 1134993975838007326))))) (node (node (node (node (lf 1335443) (lf 139651063988264) (lf 1071971067906097208) (lf 1335443)) (node (lf 319523) (lf 100066027552796) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 138550545711156) (lf 12953575607) (lf 12953575607)) (node (lf 139654017630382) (lf 138001863180344) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 900799099506311300) (lf 85771570872336) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15772000427) (lf 7084369466302363254814) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 8265105225299742343240) (lf 114912455614661) (lf 114912455614661)) (node (lf 3211529) (lf 9127264264) (lf 3211529) (lf 3211529))) (node (node (lf 44531361898509) (lf 7822338300747308433424) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288719377) (lf 1008906378532012072) (lf 3288719377) (lf 3288719377)) (node (lf 188022327394326) (lf 1130485979237498892) (lf 188022327394326) (lf 188022327394326)) (node (lf 3162439) (lf 7231862345302922264590) (lf 3162439) (lf 3162439))) (node (node (lf 17044108140563) (lf 8264961083723387158552) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953558581) (lf 117659287601196) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925315) (lf 11141341222) (lf 1925315) (lf 1925315)) (node (lf 878300893047848976) (lf 11812126768) (lf 878300893047848976) (lf 878300893047848976)))) (node (node (node (lf 11074084997) (lf 918834384642531382) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 9298059818845317169180) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187618913452080) (lf 9298059833138968330294) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 137455262646450) (lf 138001863475268) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 24740957888517) (lf 954842291477217296) (lf 24740957888517) (lf 24740957888517)) (node (lf 130304007577771) (lf 112160789856286) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551661581) (lf 9371954907919625748556) (lf 59928551661581) (lf 59928551661581)) (node (lf 3375389) (lf 792708304966385672) (lf 3375389) (lf 3375389))) (node (node (lf 114910844559503) (lf 702645107438092312) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318457409680) (lf 1008918473160097832) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295834777) (lf 85221547360268) (lf 14295834777) (lf 14295834777)) (node (lf 3539297) (lf 738671709728833556) (lf 3539297) (lf 3539297))) (node (node (lf 118208171532435) (lf 9371864807339775852568) (lf 118208171532435) (lf 118208171532435)) (node (lf 417835) (lf 100067235512366) (lf 417835) (lf 417835)) (node (lf 15369543845) (lf 15973179502) (lf 15369543845) (lf 15369543845)) (node (lf 1135014318682636312) (lf 130855172161606) (lf 1135014318682636312) (lf 1135014318682636312)))) (node (node (node (lf 2617434119) (lf 963882476215304259) (lf 2617434119) (lf 2617434119)) (node (lf 819750800901554310) (lf 9298122869240100470812) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747322053) (lf 9298167919530025418806) (lf 117111747322053) (lf 117111747322053)) (node (lf 2072701) (lf 138001997807686) (lf 2072701) (lf 2072701))) (node (node (lf 112710479093893) (lf 7379481334988652527632) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941189316623) (lf 9298167906335885885470) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448841) (lf 9371954912317672259668) (lf 5436448841) (lf 5436448841)) (node (lf 3260711) (lf 936823497203253256) (lf 3260711) (lf 3260711))) (node (node (lf 12013723795) (lf 86871619387416) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864371) (lf 7527055302971760164908) (lf 64325255864371) (lf 64325255864371)) (node (lf 794709) (lf 137998239711246) (lf 794709) (lf 794709)) (node (lf 3277173) (lf 792716004769005590) (lf 3277173) (lf 3277173))) (node (node (lf 31337759285257) (lf 7084261378811794538524) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150015983770) (lf 9298077843139431333934) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7449976939) (lf 137999716106276) (lf 7449976939) (lf 7449976939)) (node (lf 1144000075715338268) (lf 8707610890496253411364) (lf 1144000075715338268) (lf 1144000075715338268)))) (node (node (node (lf 40133852274697) (lf 1144030862041055299) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786647049) (lf 94568603549726) (lf 26940786647049) (lf 26940786647049)) (node (lf 963880284776317062) (lf 9371900858127027437632) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1843393) (lf 130852286529646) (lf 1843393) (lf 1843393))) (node (node (lf 87420906365067) (lf 8264961079325340647440) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971407) (lf 900815587817930792) (lf 131403384971407) (lf 131403384971407)) (node (lf 1008921229187940496) (lf 882790748243132424) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3359035) (lf 7305649320498383061004) (lf 3359035) (lf 3359035))) (node (node (lf 86321931657349) (lf 7084333434206809341976) (lf 86321931657349) (lf 86321931657349)) (node (lf 103366241058964) (lf 9371765739143089799212) (lf 103366241058964) (lf 103366241058964)) (node (lf 23623114832) (lf 137998642348052) (lf 23623114832) (lf 23623114832)) (node (lf 3359103) (lf 11006820388) (lf 3359103) (lf 3359103))) (node (node (lf 1279055281468375052) (lf 7527046286976412385308) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12685058205) (lf 9297978767246163886132) (lf 12685058205) (lf 12685058205)) (node (lf 1135037413930598604) (lf 96767425577008) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 95668450738216) (lf 8781713119864653971494) (lf 95668450738216) (lf 95668450738216)))))))
set_option maxRecDepth 524288 in
private def p27509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x282238c44b08e145c62c6861a8d6f1dcc35b516f8706095a8b3c44b008e459a38dc7250e36194a047c21f011d45b62cc859b004545ae16e8110a2d311241c4914722be1a8e3518724a2cf13442375165898e15728b1c5cb08ed4586383876e8e871dd43a185888e371cc43b6468f8d1e1c6a3b2c7730ec9444e10f8055011f1744889408d8bc6180a000c08d0002023a880c447005a116a38bc5e30c350a8e15183de8cab440438b46518caa161c328515f843e174c12b4265844e09928aec2df04a9456e39286a304a9456621891578af2085a8aac74f0bb91ae61c183670df21ae28a9c5170325454684887208d471cc437045298d461c1c39384768a4b14a4292855ca29f17748a6d0ed0e95452e1708254a13b01dc84e514987121ae2780c02b004e3c028a3c5cf0a3a11e28a2d13500ae1d3c04586a18e621a821cdc1ef00ce02821ccc399079a0e6a8a1c03b026a448a86ec21d21b91ae610f86b88ed30b7430e46ab8ed21aaa8a0c00f0016072a89fc00b039916862d0859705ea01bc13146b98b92017c12b447d889a11f2240c21f02ae076c1c18257035a1b7c3a886b886ff01c4240437b86fe0f141bd513d87d20f8c1f28b7483a700ec04d801301d1073e0e98015039d44ee89d913d1eee0a0c7d2513d850e0a3c7b7513b9d4e3a7c1428e98a27308940228246a26f0ebc1d083ab132d41660ac81908c13006c06690588c0b18242c686048ef71dec376c7570dd944d62e385dc85db0a4c17651338b7e093a10cc3c9078615cc10c4267885210b41335131884e0e4a897c159039944b627684e51955448632c861ca0ab415417646e9a2421ba2895c5dd0e3f1d2c3b9871f08ed08e610e8031056208e2894c159032d449e0c68378a24b02a40885123815203a2805d00b201a188480451218ef21e0a834c1f720d2157288fc17b0879198e2108662a23b1e2c382c3c10e2a1c123c2c38d0f0a1bde3b886f6840b07d4102511b8152039a88cc1fb03ea039a88bc5030c7d1d6e3ba875aa22b08a414e8022a1fb015c87e5113870a095a888c4210889443e2e98477889211da3afc44900c611e236ac6d50ea21d7a886c34f07bd442e1e483db05a144260258192a20f089c2eb85a2a20b187c34e416182c21494285466d8cda1872881c0890da31b44880c7750d3d43fe30f874aa1fb112423b808921f71c7c3b9869ca1f3126c2478d04a1ef13b445e4e319c620d8c6bf50f5889612bc0208470a1e7103421b50f187d2198222cc44708b143be36790ed8ee61c7a875d0eb21da3e241348f76a1db0a0413a8f6aa1d73db47cb826f1f0143a62ad84d4a1cf0e1458c50e5843a08e2871c067013943861f68660a1bf111c2d5849508b11b4e35386d2a1bb0d8c2d6803504751be61da86db8db61dcc37c50db82b2064a077c217086210b430e40eb81d6003407750578852415a86cc4150342082a85fc40d217d1a5639d873d0e21085e0fb82168cc70a6c19a83068337195c33141958d2a1b22052c195001e066a051c0a50016028a344c04b08d91a1e00486890d0d435e05684c301d143568228732a1a70cd483e50d183d21cdc35dc7710d75433e217866ea19b16b411c50cb844e098a85ac44d2169432611385d904c5431e05782fb021943161ab83dea1870d3c1ca50c18096065a85fc3e908751bee85b86fa8cdf196433746fd8ea21bf212fc22704bd11fe226847ea17b112c112804d00451a3e34787609ab735746ad855ca17716fc026846ea1731cc438d50b78eea1b4223fc52b094a11fa85ac52b094a120a36cc15b07bd1a4e34986d88d6b1a4c35a40b383f602ca179c2f305de0f7a859c44d08fd42c62268480a15f1754852c5d90609427622690a48d8b427436250ad8c160c1a855c5bd0c0542a62f18616a14f196413385d70cdd42962ec8480a147089c13350a182b2072a84fc403040542763c08732a137062c0bd8022890b11342425099889a17642425097844e176413350958cea19dc3388c82a127140428c46a78ed21a9a847c1f5211d42463ba87168e5b1de4374472b8e7a1cb234ac6950e55421e0fa9086a11f0fe4102508d8e2e1dd43a6508b83ee07ec087508986660c7446f5087880e0812842c77f2107178c30047558eaa18d2840c29b060941fe2cb859d0c2d1dfe2c5858d0c2d1d563bf87810ea51a5e34b8754a0fb0fdc222507b873a0f54184507981be081283bc22904560f7a83ac29b05ad41ce32b84050bfa198a838c26f1efd41be34b86ad025d417638586c18ef21b02357d05d086d1a6634c86aea0db0fa41f28b8ca0d7042c10c506982c2085a379c7790de5419e22784510ab94196199843aa0c717bc15c5061869e417a51fc3e907ce28fa82fc29b07fa0f7a467c3290666233a82ec7770e15416e1ff818108794166102820107fe065a82bc1f7036e085a3a0c6cf0c3f1dcc36d461d8c3a165430f41159e2e044e089801302291c4e3c584370d371a6c38946858d0a1d042c450558cd2414e3c386f18eae1bc2377c7810ddd41460ac8022a09f07dc10c47778ef21dda826c333081e10ec106904b8e1241263c086c4a08f1e24366c73d0d9941163c0877ea0870fd42225041887640fe3bf87810e1140f60fa80e3087f100c102420383ea060c101443d83ea080a1dbc43f076e10f281dc40f041540e61d3840b0879) (ReplayFast.packedGroup 6 0x8ea8b5c05f070646328a2c52b236d3dc601c848b1ee208ea783cf070e99429e1a78427072d3fbe2c590b09fdb036c26d41b38366058a7b9c27505be2bfa7b8d0b70e9a44d27adc71d0d2608ea7acc06701353d160f5809a9e7f0994865824d20c2092a791c5bf0499067e0cf86829e430fdc22283cf05ad3c7e2df824a9e3b0b1c1254f1b807e091a785c06901353c1e85b823a9e070ffc21e445b8072116c11d850d233d3bee2e4827b04a93be62e9806305c24512772c5d300c6187c8b582548ea316ac8bf8f7c85b7056416d912e8e470c04853471f8b8e1c7a07dc0fb1e150b0e16180ab8bca02aa228c15921810d5e1ab84508d57058c01140fb8d5601747ba80fb1e8a01a42438f6f095e3ddc7b8914f0516189c39147278b2a17fa391cf7b219a3db2055c0ab05491aae8ea8f7281f703ec7ba8f6d0c663dda351c4bb21bd055616e833e81f73d147ba91d501f63c6c7918f21236a12bc78f84870a8e0552348c42b07bd05562d586911efa3b940aa874b0c3e1d440338f0722de3c72348d0910e9a055689a82791e3903ee8ea8f451eea12bc7b584871ee603ec7bb910f0e4e1b8c7f78f6f00b605548b78f5881f7443c39186ab0e4e112402d821f00ce07bc3a88fed1df603ec13c86a31df105562d582790bba1d343a590911eb63df403381ef0ea23be207dc0670ea23c0c05380fb0412073489781551e7e00bc34851db878e08127adc05b0c3e43b48b7910f1eb5476602f916ea3ab12a47a251bfa1da443a8a7c5c708ee16ac8a7519388623bfe2bc904e9dfb16ac2ee4ef99dfe3be477e910f0b5643b47f2c74b22691a8e02d80a7023e443c351872307021aac0e7820901f53bee7f38efb237e3f928b4c17d02c53fae2d485dc9efb00cc8c94f459efa3fac8b491d51e89475e2da845aa3ab26b464a81a7034630dc8e48abca3a7069c23c51d18a2e11c2536c96f1662068c53651cf85be0952004c00901f93fbe2e485d31fdd47361fc843ca397108c10951c98852084a8e3c35102c54716034809ea3870d540b140098d5600228e0c55309a946fe01991930b8e45428dec06921993df68b481f106f6301c7b78f2d06ce3df28ddc573042946e60ab802f014e1a1a8dbc06b216546ce2bc821aa2d33dd48d9806b22d146ce7ba90b322d146b625a80b29baf37546eb855ca0f7109c83d4feba35a019c1cd800f03a207342148f75008200ec7f58f75209e153426a8c891ee212f477651ad9eea0e6c020803b1fd6025448a8fed9e16047c7764feb80ce42cc7f68fef092a3faa8d5c05b05be172412a51338baa120a351d10f0d4644ca8c9c4bd21bd3fb624784891fd9458602e9160a28b451488751878b7611ba8b4cf77091e3dca8b1c0c50045458688785d305be45128aec42922b715cc827514787fe08128a2c7270dc60952866c2f7214f175c865506b8bb2120a831c49322891de62e491928eeb172c8ad4773844e429a3b8c3f120c51dae22591b28eaf01bc8d64751807646aa3a4c051230d1d1e1c291608df3015437c474580aa457239ec06322d11cee22491468e6308748664237843a08da11ec21d047908ee10e823a88af111c22b445d888e117212cc21f04b111e6224847884ab087c12a4715885a41aa358c7150d611c1e39e873a8d7b1cf435e46918e0e1a42346c7310d191c9639887248e531d5c39446ad8eae1ab237ac7710de91a2e3bc868a8e071d443b546a58eea1a92341c7730d0516263a485888e031d1c2c446e58e8a16221e0c70307811a2e38083c085331b9414c40098d160022341c68300111a3634680088d231a44004515f80ba458a899c06322bd0dfe226837e84cf089c1335117844a44ca228c65b222d08e62d9823882c311440b0510f80c6443a86ec28521b91a262258688a1a71084869447f80ea11fa85ac0752169431e03790c6887f07d421f416383f2058a31fc65b0c7d0a9611482a484c3089c13044b7889e12da100c1f50401081e0fa8206849f0894127424d844a0932124c2250491092e112824a88db112c2364473889611ca241c44d09050d6611583588a1711442854247844a091a10ac1f70429086e0fb821a842707dc109446f889611ba235c44b08d5425e03b9096a177112c85d51b580ba018c78d51b3899a11ba8d8c3d5079e0e52131c0230b32098a8d7c1af004546b609d809ea357050404d42db81fe008a12bc5c9043e43fc12b42d585aa0f1c16d51a9894642c28d3c191003603928d2c06b234717548585151a2a211da8b3c5bb22cd41862139060a3430104050519f86b6065a371c7070dc545be13c916ea33b07c401e9194a33712d426b5199808212bc1cd51978aea433a35cc2790d71465603480a0a32709e404790ffa1fe17728c8c09b001a044261dc3870a3a30ea8c7d05d0869426603b909888b7111c22d518d843e095a8b7c21f0b9245ba8c5c5c708ed456e10f916305d2456a8c4c11b0111452e10f914aa30f17248ae5185815a15728c1c071090946062d49134a2ff423489a517da20a0212289c5130ab9120602f8480a2c309dc02a85d122c11be60ef83670df145ce2da850f0c8d1be613b83850df2023a354c7730d511e060f891728dff1e0437f83c0a2bb087c139915ca2f7167430d517983e200f404e5161811e18e432991610dc545de0f580a0a2eb00f404d5173807a)) (q (ReplayFast.packedGroup 6 0x33a467a8d070556123c0948d030baa482c0a687970c7e168a0cfc3c907b607ec0fc92911a7642f41688d11090e368c0fb828d0936124c9648d311e023dd4726821d055647dc90591330d9e1b5c0a68d550a561a843cc88a3014e01446c8819f242534ee69d8499093638e269dcd07092a33fa688cd3b2522368c688849b25a534ee94884871b464a941ed83c9259e0b449688499092635ec6918d2b1a5a00ac265921f214a346c9628d191a76014490281d703b24b2a6bdc28d07920f5c3148ddb1c860aac265921f1af639fc1be836915cd4b466888da2a59f4a446d192cf1a2318a468852cf83f607e485e8da309324b1e3148e42a14b0f6c1e881fb03ee045c852837ea523368c678828d25aa4b3c9688027024a4a4496392cd25b94b1e9488cf11b464b5414683db07a207ec0fb84a5258e42c42ec8305022e052296fc05100a642d46a152dd8c52395a948d2d503f607e496790bd25224b6c6788da325a2049401392a5051a4aa496e85c10bae37ac02a91dd0112354434e861f0e914b762d585e30c3639742e29155004e46240448d5100aa0c046f552dba55238d2948ccf11b464b5496792d1024a009c0fd81f9217a0a3402b80890d421d3c94891350b52391a948ccf11b464b5496792d1024a0a340139290a5a307ec0fc90bd1b4634ac96b92d11a6d4b5e3148da2a5a300b496852cfa5aa368c6788629259e348c69b802b25a34aa469692d725a14b6669592c18b764b02967cda30c524b54678828d25b24b3c02b920d1b354b669548dbea5af046484592c4a5ab368c3198db2a56f4adc6c452d38c52399a968c28d25994b3e146855b0aa2155c6eb920d0c5201540288e571bd61c8c6a852cd8b8e43f2965d2b71a394b2609581251a614b1e84584a51b4622e4962c121024a3462961c28123ed4b06265808ca57f015c23c52bd83f207d40248192a577178c88352b98b764ab295bc1f903ee14ac0e652b58b5616b4701804d1b954ace2e285dca56308fc16852af8b7612ac956c4cb08dd45b60fc81fb22d94aae1b18385160d4a966d192a51b754aa625291a2a54f029c08e80c2972736bc2458db693ff010401f803d03ea27fc1e483d70aae0df428c8b6f02de2e4a952c62f1b6d4a8e243849b24163942950c1fb03ee0c0408b4d4b9a960b8c16f8df89a97156c2a885571a960b846ad529f83f607dc08b529d9bce0b7c6a7529983f207ec94c51dd83f607dc08b908b05ba04648ee529ba20a022294cc24b044a16440115297881e10e294ad295050209d46e452959bb209a46f95293827a422a948c0570b8e16ac8aa8088a3fb176403b91fc845308a41138302a51f02c4054855d07960812946d087008649da945c1bf038a008a944c32300fa04ca943c4290aee071c10b5285885206dc10941b98aee06e410a52838aee06e410b502d8852070c10946c58d8a15fa813c57f025e1ac6358873e8577037c10342b785760ee415b4edda04e3b74246902ca50306041bd527d87ca0c3c93e527f83060802932c3ff24c949f614982b8841f0674078820ea4f7060493b527981b2421a93bc407087940fe81f8666a4eb036410052738a12058a938c34707bd49be037825ea4db0a4c12982eaa4d71844934c41d0cd1499e2108339088949960c08206a4c713843aa52618b7a092a928c42124a1497e1499206a4bb0c4c91750ad81e242b292dc6ff0dce0ad292cc07304bd1bae1f58349074208bc1b586eb0575495e2de824886db0c9411782b5077e0db292ac5bd0335494e06c908ea4a30ce4821524f85260c4c15c46f5880e080a375c6f50dd544c612d9130a49b1044333472b875643ca290c72b0a4149260699248a49718443345249818e008a923c34f06f149162dd8470a48706741cc52418dee1b22910c403244148fe2828162a477035c103923b05ad48f691c82d0a4770b440bf92398b7a093291bc18106f148d606b9086a467035c1035231830e0de2917c6110eab1d54334522d883e1112915c57320ad48962169224a453063421e52278c9a199a912c10722b5488e08383068e571cac3c4522181ae081290fc04b230d48760248246a43706741cb521980ea42ca90bc1eb225d485601f824a876b477c1b283b4a42701440908084a2df077c8b786d1000141460369050a423174c12a517fa2fe0494881520f82b60d62906c02b024a440c8fb520b80e2468a8ebc50f23ad1c8e0378722a4131d3c173c5c90bb90b962d6802b0b92014434f869d216e187c398823b0e923bec8c6834907d60b9417392078dfe1b9c15c517b8b2e45ea8f3c5bf23cd481613f85b706d20214368823a88b716e422d52038aee413a900c00b049947fe0a880eaa3fb16fc0268f3ea3f7011c23651d1894247428fcc12121f947de2d6917ea3eb16fc0268472a3e7107c82151f1804e43f22f3c5e7054947be016808aa3db057428551eb8b8617728c4c02700a246228f4c52b094241aa8f3c04d08e1148e29385230ab945563509154a3cb127c3b5c0470ed5478e01690fca29717348a551df86ca478a08dc5cd004e046c8ef51e38b6e08ea2e5c5cb004e049c87e46fb869e0e5a1dac6fb076947862e68254a3bf0ba48eec08923ab441412a51b5827e0442043c05122be43ec04350e383de438a8cfc4bd16553b96032813501523b928bfc031055643928b7c03706c6) (ReplayFast.packedGroup 6 0x3982417ce51093612647268e3525824b722e6c493091a4abc71e408d99ea067c08d8799011a05348858aef06262c020a6c7e51c0e383c70a85c321f9023603c811b029a1e648858097009e067c67a8dbb0bc64b042e687e51c1e380c04485ab0d3e424422c861b0972162c04645cd80f2067c67a8d072216067c03c81490b9905360cf8cf50299046e0cf809700f233d4038811b0299173618988b08237025c03b811b07a201c41ed8303009e002c67a8dbb1a0634ac2e68df31b923784692882f1bcd34ae24f92b88b9b025c02785cd1c2a39c46ed8d371c8620be24c920c8b9b1e648858097009e067c2e686e10d42022471282e915ca42f441784991a5542f670784991c0517362e6914b04aa42c61748d4c9bf337cc3148df89c53127c6ff4e259ab212646a74dd7a312348208dc09700e2067c03c8cf51c4a383c08d814d829a22f208dcd27012e01c46a680771bc2013c67a8dbb1c52046c6eb8e149c53121c24c8dff1c05389604b83d100e20f6c03b8303033e01e467a8dd71a96341a6ffc4cb2175375e1e8809700e20f6c03b83031b76340e2f185d50c3533d66dd8cf51c52340c147828d1bfd340e6818e0e9b9f01147124d0b809a2e4267accf51b7533ee03790b099eb0f241eb8cf50b7a2e44164804906f2092267acdd71b9e33ec67a8d0a9b9f373c6eb90bca207045c0a550e98096166a347c68f22e543262eb82f70e2d38a66eb8cf09b9f38a41438dcea17b0a3c85e4cf5850a0a3c67a50bd9a160a0c6ec50b183f607dc17a810c9c4b16f4167824a9baf369c6db82850516366c5c98da29aeb133c88c4cffa11604d409d8096972700fc5c8c2c924c12bae246847693ff050c01d809e917707e40fd822700ee008a44ec5b90072440c872481985f2044a40ac28f03ba0002407c1f903f647da406d16d2161202e24892a29013002c08b47ff80de045a3fdd04b08711f9670784931c0d1f1603b90c88f671c2c21a4793856a172e376870e8b3707e40fa9152845312442e5419f812e368c690811d024a35140328cf0812f4a940cf8097045213be2dd8041095a4ab2114cdb7012e067c6d183db07921f94112822705a24a543fd882f09de0aac94982271a4a0f441148d1905be1ffa277c1f50f8a166c1128d23018202e4406879309de42c43d988088fcb202c1e483db033e1f9401f82d11b6e025c6d1880f1a4236ac15584b115d62e4c8d186291b7d203e01f8d9a9017067c3f2803f1b6e368c1408d9a8fcb36dc6d181fb03f2008c40a828b1b4d1ece2458dd489472e4c6d54097812e39840cf84a3044e4a7c04b8e391a62203c6d181f903f61c8c6aa811d113a00fc011844d1c9a122c3d9828b1c491ece0fc81f503ee1f1c3f28795101602643d988bb102e14c40e688190346364245dc50d02d64af46b8489d812e34c46d184a3101e1c8c6aa811d033e089c94f8e390ab613541ed83c903ea155c16888bb1eea0a048be8aed007a227457584550a322bc2094c48f092a38d204bcda30c66128c2ad819f044e4a7c26a8da3172204a41ed81f9079207ec71e84bd012e1134011803f007a0b446ec8d75055627fa04bd29f1c7a07e40fd8e510912216c644891d012e008a5c8cd33109b18cc6d1480f9b66368c0cf84a3044e4a7c95281f903f62e442de803f049a45b4011826523e6203c6d584bd1a41203e2ad84d5101e0cbc4264b919b46067c2518cff044e4a7c1ed83c905a2156c26a8b9115de375c25e8d23050234ca6ebce3d0502374a67fc2a7226633fc45d4d2b9a660aac6ec4cff99fe34cc3138d3699ff0aac3158dda917734c41558f74905f487c69546d7902a008a251c6d719fe1b5c8cf83c907b642f4168819f1b464a5441784a30f9643a2251c4a3241520be6d1819f1b6642f41e483db05a2156c26a8d211b5636dc24a88ba8f97156c2a885571a5a0aac6eb46d787920f6c85e82d11b66067c6d192910f964a5441082ab105e4b0c36b90b921d23df494e50e9808245f2417cd5905be37ca410cdc905be35223e5cda325220f441ed8303233e0f2485e82d1033e07d4902859b10421f2c15580c11baa20bc8d490e8a40b36cc6d1929107a20f6c18183c9217a0b440cf929f240a4a5457282ab1ba612546ec529f83f207ec2258041004548166d98da3252204a41e883db0606467c1e490bd05a2067c2ad81f903ea07ec26a920500464a5444e8afea5230f441ed8303217a368c6928d191a4609a416f8b00a33f0f241ed90bd05a236cc0cf8da30ab6348494f84d51176123c2448e3c91774a5409481f5252222748cf8daa913b025c44e88bb018222c2948d29525214a7e94a80412523366c155917c99ff0f6c1e88cfea43f0aac6e950bd9b6607ec0fc90bd0ab613540cf8da31a4207ec0fc8225007e008c85e8dab097a203c6cf82751b6d48162268daea3ef089401f8022a2fb07e40fd87fb0ffa008a899c03f25313c0613985d321f9115e32a84569cff0b443024d7b811244148a54d1180aa45f48a54d07829222ca0cfc19f1b6d340e1448e2899ff0c1494f4ce9804e00b469546d38da6030a3ccc02b004e348a0cfd2a507b607e41e481fb252234440cf8797217a0b449604797890e468c3cb849909264b6a3cbcd03091633fa0cfd2a51a22178c94884871b460f6c0fc83c907ae155c0fd8d3b089616ec85e82d1033e))) (q (q (ReplayFast.packedGroup 6 0x7ec45d8d7501da379c09c82a7059e17246a78dd30e8a00ac3a08730811b36dc0008dbb03ea07ec046884d01fa0094016802b029a03e40768557033d03f6426808d000236ec086811b05ca03f408d844d08ea22ec02392db1c710b96000808d021a113417288bb008e4b1c70142e580020234426810d023633d46dd82e50aae399c3148e0a85cb380c6f3847700aa380c6a7812105ca02222abc5bb23c90b967018d4b0aad046e6dd814d016a33d40fa81fb0016013c03b807101da44642cd82cf023234ac6e980891bce0b946a7410d909a02340008cf51b760f6c0fa83d103f6046c086800b009e01c4181859b099e340c6ba80ed02320a9c1678089113a372c41085568b37382c2e68dee821b046c426808d000236ec08680fd81fa37bc02a859a81fb0f6c1e88d0301fa0c0a2cdc5c90b3517366aa812125361d222cdccf51b760f6c1e88d0323ba0c0a086c11b109a02340008cf507b60f44182810d1bc2382c70a84a5214a42c457f410d88ee352c08680510aae156e09080888aaf1a7430f8efb1bf111de078810d8c52043208dc84d011a000408d8da30aae01dc09084768aaf01dc95092a91c1604846aa411b99ea023422688bb0002011403b884d00f236ec0fa811b0d3e424485b85cd0aae4a849548f750e620a9c8ff455780ee0f6c1e88557060e1f122abc0f1021a18a407e8e0a8237176403b808900a2046c9508477a5ae043208dc05125be3552086c55b0aa2155c6ad80fd1ccd03e66e78dd2811b00046dd808d01f20434012802d005600a408d84d11b55046e0fa81fb01da0b3c6e98d650b76145c239410d99ea36ec0fa81fb021a18cc08d811901ce35d407285cd054e0b3c38e84771ee9046e319810d0b36046a2e6c4b90b0a053208dccf51b7607d40fd8e4d099e35d409c80ed1aa20a9c16780511baa02243688730821b36ec67a800b0086173408d84b901aa043484885850c6605322e6c0450086002c67a82a701a6043485b87311b35043608681f903ee1a7c3908089011604840eb8daf0b8e11e428d908b039a35040ec8d42821b07ec0fb805700aa01446f58d510602043208dc0450086011c67a81f501d604642e6869f0112015c71a8d6d1baa16ac08d45cd99ea42dc2e68d6b1ba616b411d83691c8d173667a85ab0b3635b46ea811ba2de388207cccf51b7607d40fd8e0700ae046c07c80890d3e1a8484890b70e9e173434380ed256a44d2343c4b9099e134470590df1c05173667a8dbb054e0b3c3988dca81f307d40fd80f88237015c6dd81f503f6046408d8025005a039c2688e028237046467a8dbb03ea07ec08d80e71aea039425c84d11c160a9c1678e0321be372c38e84778d261cc208dc1190b8e33d40fa80451b96046c0238e03256a171c25c915108b102360008dbb011a046423b8e071c2a015c34380250b991a1e70a8d750c4e382a2e6c5c719ea36ec0fa80451b96189c70584cf023703ac153811a88ef04646dd855b0aa2155c090812b0c52356c7338d750016422a08dc73121de11da046c0010236023496e859b99ea4b320cfc2cf1ee9053626784d11c7102366dd8025005a00ac31481f503f6390c0468dda8237000467a8dbb03ea07ec0a680f9804a03e207ec139211503e6016802b1c06372c046c4d1059e03b2000c097011a01bc00080f91bf2378207cccf5012e023403780011b76046c07c80fd033e009c69386291a6d067e2e48097009e067c67a80890d3a187c77d859b05c243f4703459b99ea17240cf90fd1cad03f604b804f033e383c6998df31ce2009c6bd40f9812e002c3f280f91a0e394207cc4930d0d000608d8097001636ec00080f90fca17343438e5081f3023404b806d00de046c027819f19ea03e407e8d2d1bd6363401380890d3a187c35440fd99ea067c04b811b011a01bc03680f91a42171c67a91f08003025c046806d00de046c67a80fd000203e67288df31b2a1cf473b40018236023407e8097009e002c0cf8cf501f21b843508089000233a4013802903ae166c68d40f999ea046c04680fd012e01b403780f91bd63634354d1491cb903e604b808d00da01bc027819f19ea03e401380890d3a43b435486331bde364439e8e6c8d53361c39d8e1a81fb202c73084931c9903e66998d1d1a4a34fc249873c811b046c04b804f033e33d46dd808d01f239447038d511a5a029c34391890d3a187c35491ab1bd603f416e82e31cae175c38b46878936393424384991bfe38d207cc097009e067c67a80f90926171c8f885c7092633d468c85291bad16162d5845881f3025c027800b033e33d46dd8e0f1a6635640138d0701121a7430f80f91b2a01cc6f9821d8ba61d1207ccdbb1a66025c0058d07033e013c67a802701121a74876873b1ced023608d8097009e067c67a8dbb07b60f440fb910b0f321f94044869f0d3a42dc87687cb0892023416e830304b60c1c03980f91c1e37646998d591b2a08748bf82ab014e1a1c2c28a69035211e207cc449033e025c0278cf50f32022434e86a921da442c2e38479105e35246918d85014e03e40d481ab100a1a0a417c19f012e013c67a80890d3a43b42e3847908921aa434f821d105e35346938d87014e1a1c0d480f8905f33d42e38dbb241a18cc8f192d91a611f2e7288e070f961cc46ea47e5a216025c00587e5105e124c683c5cd0922) (ReplayFast.packedGroup 6 0x1b54323455199a6383c32c842f22de0d3c830910b0aa2433c17b8394a2df046468c8cd11a9a478c4a88a3d22de01fc0518e9ea3c715c466851d780fa3a7a707cd1902320d0c7c78e0f0ae227541d88b52a39f0d440ac8374a2df25441d38a24a2c345bc62f4d19a3ae45846ec8a5122c247dc8f18411239e10ec3858d19174147de1f383e5140d45868e7907322c147c630891e98c3a3e6a8c7d18f03fd47961a79061084e197469151e3a39e47763388cd29a3302e419383e508021b0439691ab1a31475e0c09277239d47462f482b8a39f437c66851b98b9649f28d9c22d06ed46be2fb819aa35705940c381ff0ad602e45d4519f89f644b47d1517f89ca13ec7d1517d88022d9405c81ff02ca34660cd837b0bd234623b9c4310af21dca8b8c3cf05b13d6e08c8f5aa2df2d4c1298bf4a2c329442b78caa9ee3094c7b8515f960a03dc5384d3f9a7e1e2a8a9d04704154546116837aa29f08ac6f751338ada2cfa893c32d168942b693490ad0419442e6d2910aa23315c45125117a436082a885cda320c143f632e829f07bd1a661fe824106ed04c634c8130a1df06d48d750e180ca027a86fd05b214942f62f78293056942d6120837aa0df41bc36550b18ae2278a852c57114a1422e0898f0ca0f3412c105506b83f20d4482f4e258216389215dc18905753c96792926f1fe1418e07b841904193dce787926f1f051b0e37686c29ee303dc5534f5b822636147874f1f81e2128a78eca250ade312277fc6390d1d3bee82780a91ae939de2bc90569ce30f7c8278e6d815e35d2733c1790312008a730d04b0875397629f8a569caf12d46ba47738ee601bc77f4e518b1645c2726c37906ee4af41ef4e478ad2375a721c3331f1d38f62eb8073219538e614883de9c6b0f541e383769c4b04240114e2182ee008a70dc21720d2074262dc99f18b6068c553463f86a618fa70ac5691989383e4fc895107623e3a347c68f105d382e01481df051e418a703c37706f2012412546bd83ca1af43884e0396f60e9c4bd4dff8bde2e5a6a6c5691a9937e62b68caa9be70ff40c68207059e0dea6f7c351004537ae14d83fd03ea038c82f82d906e2081a6f3cdcf06f937861ff92290f9610f438a86091bb705e40114dd9865a0c9c57a46998d321c426ebc56d1965372e1828dcb060d372621e8dc904093756207840b154d374e18d832716c936362068d8c9b9701bc1324dc9808603a26dbc205087a010c8914d95a0ba0eda6c8c253062e3e026c6c40b178536261a983de9a4303dc10641739a420df2003c00702e5361e0898f0d1b0b2f9407b8acc9af71fec86c4d75842e413c03681109ae343b48af4d6da09610d26b5c04708e5359600d81d09ab70cb418d8b049ab301942514d55840a133c7ca4d519d3a3e046a7c06904bd353629e8cc49a970efc1754d498af210c43374d43831a081a4ddc56d1375185630a85a29a830c6c85f4d3f8d3610e269dc57114c934de21483de9a67011478e4d3187fe48a2696c1ab0415349e07182069a4b182c1754d238b4609741ca4d2187aa0b6268ec37105b1346e16a82d905360d0a68cc22d056d344620d925c8e3f122438f4d0783ea4a3a67fc281241933c62dc8f708ea3123c3a84ce98916453a304c00d0c112bae20d924a84cf01dc13341298b6e04a24ffc05715d527ae1ff92369177016c8e7429984420a6235cc1db0d71214e20b9226835b01ac0d6484d80c64842417c03723ad20860339216901b012c8e8480b80ea47a2402c27523551cee030873a8fcb108c8ad46af8d5e43823e5c1f520f11c560fb871484070fe410144778b7a11da3ccc04d1e3d1e5e03b906a8eeb013488b474988464a0a3a2c43d040a02a484d47418316081a39ec34f224d1c7620e86668daf100491846d181ae499235bc0d924fd1aa60db83968d0f411433445cd874a0eda2cdc1a30415155e2088611063a1d52262c1b708520e4a251c431236511de02282cf049d116e262855c84cf1764242857704ce085a172c02b0b5a418a12bc0551df506b625389fe833f424485b845a82cf019c0ac81eb03a105362ea861682530da411d408d85d2023208dc57d0d0103f61c1825681f3132c2ff40ed80da045a04bc5b9007203f2000c0ed000201ac254811b101900060008cf11b6e05346dd811b01f2059c04b9167025207e40fd885310ae008a094c1291c9a122c71c416781f236dc0a68cf502ce067c3198e4c833f01946a28cf5029a36dc07c816700d2019c0278b2d089233d46dd848b091e38e46f78d910b7643d48b3821f2356145c69886dd237235c20b3ce071c16123c59640f9823636dc0a68dbb07b60f4427780f9012e01a40328303033e059c6d1419f80ca35120b3c06909463dcc6cf414d99ea07e40fd848701da12c408d92d51c1e39440a681671be6089c36b4167829a458467f8d58829b01a40328df322c2356208dc00b0076025a086c0630ee903f68eb83691eb503e60a18d7481db0004678408d87122efa042c6cf0d6e06b2000c07919ea36ec1ed81f507a20004046848722ce42f46db84930936126469d814d1c6a03b40058025008601143cb8d6b1ba6390c85283070b5a353c028812105c627ac07c80851a221a7c34e8de7216e1adc2ec906b212e08ec85a851b0702059c0d68d8881f3075c0ec92b681db113467a8dbb03ea)) (q (ReplayFast.packedGroup 6 0x47fc74f8f8304f63e9236bc3a71f1d18fe82e8438847f03c409741d583aa351411f86d71b2218fc0ea811920e6467a6d1d087059a066a31fcda3219e18fc5944da387fa0d3c1bb8cf58592066a31fc9a90c7e2ca432b83fd20c2154467a4d919a8a356e68c8c748daf08fc6a2811906850b061378f82847f075432b83fd047e0b0483080010aa317a40cd42c1823208fc16086d71ab635142a88b2913523dcc6194d5b85363c4c032806906051b5e6a28d1903aa41cc6368b2902320cc4272840989f63e52160c23f079a10b421382c1081215468678e428813351408c8b29135230cc2a88ab485830f346a281d51a3249ec36b8c7b0ad628c211fcd4503aa195c1fe8d5b08123e3c6d1823f069e066c1fe83df05820dda204cd451ab610247c7823f085610a46c88e9b1e0a0ec45828b550f7629c2782d21113093a6e5e88c850f762ad26c8cd451ab63e3c11f8429023234645e88ab501ee422a11fc23f1a32433a11fcd5b16522f44619823f1b21356e6ad8b29062e2f426a7c5d70c31351633e81d48aa301f40d083a91e96351474f44418a9a032c05941d58aa20754220842118e926ce144828d04e63fda3aacf050d9111062a881d50882109463a463f875230ca220c55118ea075420f8e9b0882108c6a789b30ea9141e283863e9d370754211841f22de3a6c22083311f1e3e041c28f9e888311040ea4f278a9e086a792c41d22a649a20eac55103aa31d2789c3fd13763c4a76cc48b1db11a5e20e86969e274ac404d41d5a1a60752784c34f07253c1635d81e69ab3019c6ac4e91842e01b48274e8b813626ec01e82069d13152c10b4d859f023c341748f9a9aa3449410949bb8076026a407ccfb19fa0a2c686475584a2097c93780730eaa2c145e18985152201f41d481a11d211d5618f89bb101e03dc553875512c533ee67c8e01051e38424d9c25104be49bc03989b30cee14e47b849b3863e26cc4ddcb1f22be3c2479283871e5526ce6c2880f9d163c941478f268397473c03381ca8eab01f41d48ebe83ab15440ea83fd088a31d211fc2511aa20a3c7cb41d599f626cc0ea89bb0eaa0d3c1cb834f044e0ff408c8073219a432c089880f221644ec11f82bd059245b41ef8dbd1b7218846e0480f8b320d3c1fe81b1101e44ec11f82c7057a008c8b68e88901f0ff40f58375047e0b1c15e880f00463a261ef8559016533ee4d981d513761d5408c834f072e07dc1a783fd036e351489d82bd07be33cc6d4828f1b711d561a78119160a1d548af8a7110422d5432c83fd19f60f7c15f90c71e2a17b48eb475586161d545aa8579209e1c8c6a4475588361d524ddc1d504a249bc12f807313763c146a78f5b1b0a3a241478f129ee701f41d48e9e9e0b457c58f8f731e0a0e1c78c49bb9376075686181d49b3f019489241d5a12a19dc84a916103aa48346cf8e9b9d362f0a6cfc1191b3e2614548807d1eb30ea40d08f4b1d3e45047ac4d9f9b3e104c7c183a92423258c3dd89d6a41b19dc8b741d5a2c2425433b916f0a7207526cfc2531d3507567b88e9b03aa094c6cf4f7197862fcc5fb8a911e8f107442981ab22a507560ea8e9b04a63e0c7a383871f193a6e5538c61104310643dd41d587fa3dc49068177104207540368e9b1d320af41ef8cf304ee3682906c3fd06f13dc61a881d500ce01b48ff8e9b9f063dc47874e999d320a0c13b8f6a9d333a6c1358e98a3ff47fc13c82771d4d47fe7c4828f1d3545be5828b1f14e22d5420987baa2c3430c84a916118a22f9412986770c3a3e2c3088cd2a2c345844d9905b2321458608c916f130a2c145e1807d0752458474f516fa2de47fc906899f00fa3a6c74f82791d4d48361298e9b1f060a3c7c451ffa12a26cc58f8413061619dc5aa87558eaa475e59f903d232315c44fc47558c2217b4272875486e30dc41ef516f823245868b08d4500ce0d4404d81d1001a15dc6ba5161842601948c84d4587fa019c6a2809aa2670a147b5510b87fa3c2c6a2c23f221533ee67d8d44a12b154463a504780ce07424d9d0950aa2320c8f98551190626cc56f833517ea1064823509593662b7c2a88c8321a6425234bc29b06064204078860b0d2e083284acc5f082a2fd4823c6770f76339a738c00f03a126ce2a889b319060ff471cc423088926ce1fe81f70aa2320c21189b3069e0c2c19a8bf51ce2339c20d861115d60e5c1ca87870386094486686f105d6370471c4e71936615446418335069e108c0fb83fd023219642bc8e7093671544641842307fa26cc2224deb80d209924d9cc8308460cd48b09095136626ee12f926f00e6084a4d9cbf519ce184430e8f8a9107411c575481b807a0dea3ddc6111a421a5e82392688aa310cc66891ff1a3244cc2a881f50d2e433c3dd906123ca196444146979a32154408c8d4d01460ccc89983b70e1e1c3434b86bb1366475c40d49b392e2275c4dd89b30cb210bc6f585db09d617a431b5133823234646a680a306860ccc899920d076245bc599520d8232028c1998971136602042ed8ec2a26704641a18e4290370ff48998b331a4e01fc0b281e88f771eec1d8881aa40b071c1cb512780fa01fc5994551a24e15428f2c34f0d32418432d91e48aa315448ffc6650d0145be03f8e9ca21700f41ba50cfa19e0ec41d38b1ea19f267c1d289709c1f01f404089b28dab) (ReplayFast.packedGroup 6 0x105c326878510a51c16382877d0cc142b62de90aca233096c18150df86aa0f7a867c2ef236142b601f824c9f2b4124822910b07aa3e52850c40b08713e5620e90ac9eb300f40c84d2d882a34b2791c85318493c4e0268f22871b06ac1c692410415356e6ad8bfd075630ca6adc3a1074a3012160c00f002a026a0eac2c11f4902ae0ea80ab1ab63a6e1a78d3a9ce3011402183749ab704640ea8d5b1ce23d626adcd5b1ce319f4055461587ca0ad2309c6130c29393631b8e7101d135362eb86168327002c0c94d3b88020f040cd4bd7a1b60de251ec37900920dda31bc013001603a22f3c41d0415154e200819a898b00ec8e243f3883a0832179c42d0bcd072e26c85530a3102ae66880ab0396075408c82f307e6450426291931a9a13f431b8f950d7f13ac64b4637885a0bd486143f385e602ac0e5842d03ee131432c857923261c5410b8d5b1e2642941ff83f305e20be41ef919706a20742262c2f30d010fce179875305e63e3c1938c7485e7075405583f5039610b422283f3069e0f0478982f307ea02ac0e5842d088a0fcc1a784c51e2607541e091270232464451e807d0bde3aa404d803d06f10fce33b83f307ea02ac0e5842d023227148528c51168a01f41d48e9f0bcf3a2c085806704250fce1fa80ab039610b4222830b25063c4c82d91191a76393442990450c6d072e66886bf07e602ac0e581d52282109c1a78119068a430c12d90a503aa04641ff8e8b07823a742f38f988d7f0fcc6ad42f3872a07d417985ef1b790fce1fa81cb0156109c8f983f3069e075408c90c307820de41bb825b05de012494c8f0b07be33cc6de85e78bde2f5a1f9c3f503960d3c91b867707ea072c055842723e60c2c1a781d51d3634ec88586bf07e60de20e5d0a10396353408c87530146179c74f50a19ab6072e33b81cb21be075408c8f59a2821d4c703c3451f1d1d4e8678c3313520ea459441cb959a31440ea90df01560fd421084451eb21d4c5aa89d703420ea403e85ef1e963a7c7d38b9303951d4e20a81d521be02ac1fa8421088a3d641f890a51a620c2c3a9860b22be067410586c7211e02d421e8e0721420a4403680730611457e86f8b45138a06841d48f4a8ea749a43c486cd21b21d4a7accb7b023225ec57a8bd71eb139362b88a5c87e70fcc50386379c9a18da1f9c1d507e646aa793c54b043513160fb8427036e131417a8f2705e5454615080cd235928f62b889508ea715a44e546378ea615c44fc8a3d0bde176c27586369c9b15c472651419bb2445c5c35131834e068456c5127838644c288bc32316513dce0c48245848a0dea69fcd3f0cd11dee3bd86609e5749041c54f1f8b7a1802335c64d0cd50a8e32e82a29cbb16543004e4d8ad23972723c1c3037a008a707cdd300e60c0a6c4c65b1b11380e021804506f5374e18383030bae09926c3c4311df5346600581108bcf383c8938970815f02bc2f34bd792f601f457a46d7a372349215dc19d1e3d0ace6ac809c823f0ffc15d40ab82320acc08f8d87015615e42188efb210d02ae0ea8bd71ba6361c159811f0cae0ffc08c819b06821b5c93d8d31210e3e3c05a80ab1a323cac701829318ea0f946928e070e15380e7018b869a330d3c2148e4c8daf047c15983ff033617a408c8bd703aa0d046e98d870cae07d45b28bf717a2346420883e51a4a2614385872d1c861b5c5e14e43869e3dca6c3c1d502322f5c6e983411b0d34961f2843a97af19f408fc1d50232047c5eb831f1c860d047238bb319060a4c68c840d07ca10ec4ea87090dde445c2bc84311a4a1b5c62f4d25a18619bc1288d249c8f047c32c82b307fe07d488b8579086241dc6988e910d86376c723511782320754721834117ae0c7c6c350c78d921aec0f24ddb9a620ffc0fa905b0f9618246ed4bd785660ffc0ea811917ea2d9419585ef1a62390c1a08f991a9a391c5eb8d549c8719dc08fc2b307fe075408f8681084611141858be51e26334430e8cd305260fc40fa841b0bde18448478dc11fa602d490380ab24e1376e6ed8f028f7710a490246c383ea419a08fc1d50d862f9408f87ba9a4315a4569411f823e0aca3ddce4319ce1eec56f411f9c860ffc1f8811f15c234842f786e7249e02d42b48d4319bd047e14983110c22431c08f9054a21710748249116a16318147cc509588520e527b9c4290dd93c1603a81d09a6f0d3c69b4e078e5a42543454dd39ba645445e846ed86ee0f7c116829105691b0e7828b6487830ddc2de8e0685672944858840103aa4504885915122be0fbc05c829305661b0c1a3819b0bd20ae43768f73081a0f028afd14103aa42c48859151170e0f9c206867108762ed43849153a08a2baa8a8c31b06222e1a885d141216207545e883e71ba619c48858bf70e16422a8a0c67d2161442e0ea8b6507de1b04396917c823f17bc3738753023d431e20d8686a163478c528508b882210ea159c3ef0d7e1b9c0ff908b05651b0e1f7837706f208b40b286c2a12b0d1c8d982b28d871b0c0ff508b82ca45425ebc4eb17ad41762bb821a9ee70d1c1a786ff082630ca7b8c423209d18d62758132823f1dc408f86349eb715dc0e3821a9e57104c20d8c609a4341246904f1383aa2e82782cbb510422a12361c6c305653abe21190429d3742c456f4e438832106c5704d919d723abc1428eba9a8b)))) (q (q (q (ReplayFast.packedGroup 6 0x44068469100a5bb122c41752db8cba195c319862f1a1203e468751018b5612648804e5b8b4e16a473e8e6b1c52396a96cd2c71c22175473992d91a6a0b3c3128e6ea5b34b1c2ea8e731c220f741e580b505ae38a43158e629adf05640f681d08df33c7c2298ded1caa01542d38e5f0ef2121c8f385171ade1be472d4453a58e17542298e831afb18847ea4453a58e17542298dfb101a35f437c8e8088a7114c310862725aa20346bc86f91cf94b5e03a852b094242ca25fc027024e022222cc4bf08b14b566f88de91bda38a46fb4f1f8cba195c78f52d38cba19640a652d18cba195c3108d0f1e3f0b2478f51ef893247ba8a6d14d257120362df880ca43314ac90c52cba5963812967ce0d0c5239a2966d2cd091e125471b52cd9c9e122c71d514589524512963c65d0cb6089422585bf0b453bf6226865d0cb6089496385a30b82175477e92cb8c523912964c6291cf54b1e2de92c70b9218bc6fb52c78c5e3fac73e4e498b5616a472452c5855a439202ec05d23153a660348e98a57b17c42f78922a57316ac2459134a56f0fe4103468f86ce1a3a8e0d1c10a3143f62b98423042d08f601a85b70479417e1fe905f21fa186a8bbc067007a45da95ac13f09f94ab61638798a54b015413980888ebf174c3af4deb870237aa426c2dd10994a8e01c823ca5430e941d3896ea07f104481f8ff49fbf08bc1d78fe084db09b475a8ecd04d63af2136c26d050609dc7ef426d9fd209b47fc529f85120a0c7f1529989ce13b44894193802a064a57bc5f115ed1abe1f183290bde1aba8d3c349234d4a4e1948d24a5030ca421b523b873e10da900d0d50afd44762b2889e9b470a4c88e8aea8e7b098412f858b2401092612382490016162c13242e5880a368a143c28705c918260fa8608898b050426243db87fe1cf2094c035025100061ed80010bd20f2416b452980c614a21b6c3eb06d9399e201923a85b701b416d437d87fe399c8a7837ca02314ac8084263844e098a0d9c17703654856207859aa2d301cc897501180ea120a807c013001603927f9c5d90b4535ae2688d6a82e705cc2364ec186360c9c5b44747a0023b047f990110e8e403a88dc3cd07860dda34ac57f0d2a0eda67dc4b3089611842d1480f901e33ea888ce03223543861fa91109b970f541a78dcaa1170d440be83789a870ffc6a14fdb8a0a3f6a69bc1f71a6d0386070817309b5400e1679280901f203c144828d1c5531be733843c936726cc6374c698ac2157c6344ff78ac2157c5ed4ff587d2422a7f8c05719d106ce28481b2923f15842af891e96472c8c7e14eb99d7211b27f3c56318fb157c63e4ebba0963492522c5650ac2157c5224173809a05ca75cc3ff0312011c10349b393663aec13a828b1d713aee4d98ebb04e23b2a7eec3ff229e0de41bb82251ccd035606a80229fb70d448b44f098b7a48520d9c35103653b0e207843a97931e6428c4a498ac615942b08a4896473a9424c8fae95ff158c46fc561124507560ea8f6e862f2bfc46f832d062e2f2246fc905062a237a57fc8b915fe0c6c5914a598ac615942af8a589d6f16ec2354d6b8b7635aa710c03d1c420282759c3e707ca0fa45044eb180d63a6601f809e9bdf00fc87046918cb20d3c3484d919bde3a64758826f050e3642758ceb104f63f6a6f7cdef1d6609ac1418d909d673fdc1368eca9bdf3f9c7ee82771d6505ce1fe8047009605ca637cc6f1fe23fd41478eb698df31bc76182791d7d31be13d827720052d6e036806f1e11231e2b18561158d0c36463830c95fb158c2b08c6e91bb0ffc0fa8323a0ee37bc1ef42e385c60b7c7c5430d86464a4c1868ae886472d6c57e832311b9231e94c88c686230364102430d861a0c4445b529d8ac615842af8cb4a5370ec41d388b4a52b1c1c2bf48c7a52a231c19088b2a5330c9c18d832d15c904c609883b69acb004c6b25295861e0c544585293862e0c3446646e9a49e1ba457552398822103c5704f2b85ae012491c4d4ba1b21b2c37886110632094c6a58f2aa4db0c94308926c9e5710740d08f2b21b148a61a49228837706ec12d8398a52344e490e8206a263060c1034c5ba262316a3bac775049e16f42694d5b9ab62c7c588839f16514a3e06e817f040d34660068d18a4ff0b048234415807e026a1c6c349082a0e3293ec22f16a948de93b8175246e4a12920c17f24811c4e3898852a4e306ac3be4d27807607ca3a0c4031a4d19ae20180dd0e81105e20b866aa36705a48d9525da4ae44e43ba921d03951c161f582a906ca0d74382524b845e3db2920c0df040148de9468e2497772eec1cf8bc29caf153472b522985260fac3455227a4ee4a340cb521f8eee19841b0c72d0d160d8415a4619a106178c30c521b85260fc4396868b06ba42f290bcdff197a17c45d94dff8bda37fa898d131138948461cf8d6ca41b10141ef445f89b2117c26b52078b7a17fa902c01b002a044222fc45f09f947fe0218190a3c705941b551d7883a35ea69fc4111a7d46e600d800f01cd46ce0b68a568f0b0efc1a38784a357334c3088be48c33162c30c51a7834e1df28cfc355072d45f630f884c98c3102c2088c60a2df068c0f2516da50a25c2337c42b0cdd45861e283969eb710a47ad515fa09634b28a0cd2d14b90bfe02191a6815f0bfc0574785872a0bae12882ea8efb) (ReplayFast.packedGroup 6 0x39ac2878b4d0bda2cea25dce631cea12ec2878b3a812703e400d865d0cae024c9038e64812703e400d80931cde135e32e8657240d024e03080050ea24ae44178b0a80c303e400d8005012611d403084bd0e3d018623a84d7012603e400d800516022c2c28686430a7a0182321c6431a1e4b7c7374643800a373c67586431a692c2e73e8dcf1a792c0625d871f8a7a2caa321d1012301024e049847581f236d222cc03308b1024e26b8643097a12ec0498061163634d467580570e3e4ae2030d17700c1024e25d84bd009203e423a84b303e22c0404990db00c32c6c68f80611615024e25e84bb0092024c04d804f16162c6e6e78dbc961733a469a40938092024c2c8922104952c06024921d014a065c91082c08c8703e400d8b3881270f2c0498fdd018a081226bc4d70aaa146226bc0f9003635cc32180f908ea00141e5865707b235fc1bc84d7049a00fc25946438796195c1ec85550b7a0de46bc8d7f0a3212ec59d8b410c862c324ffcd0f051a384a37ecda104f236a2323c3810a36059a07cc6fd096236e407c8e4b0c8e3fc468b46df8e9643b436f46fd9b7203e400286570b061bf4323ce33051e09e41458d170c8e37f237ecb350ac62cca36fc5c713fd00a602b802903be022a323c4b11d32051c6d244d7966a2cbc3218b0a81f3001432e865901f2135c3238e451c923534676464789ae03e400283cb07a6195c32c8dc10b061a0422286f91b5216ac3ae8da089af135c07c8475000a153c1e983d90aaa39cc71586df0c8e365c296839718751b7e71583d307b234345808df5072a09dc87344d781f20f4c32b865907b2160c25886810a7a10cc58d8e731cea34347158b011bea0e5413b84d7070a1b7c5908b1d0dfa190c1d94b1b81f22c6c32e86591a9a370258dce49096203e40028ced16364484717875d1bf533b66f4875d1c3d2c6e16e8da10eba33f412b827b0c3e1d2c95c4b018cba19646a6475d80c61de237cc65d0cb20bdc6a746b5827a37ba323c03f09620e6a07ccdb90cae19642c1868101f2191a342c3cb07a61112323c6211b7903e61e583d301f1177e78f8dbc8b5f051c05144d784ee444a12cc6111935006e2ac84d51b9e134a002cdb9000a006c0d9cdb1092633ca07ccf1f0889023687c8d090926393a00dc00500360234729806900ce06cc6c7408d811a3c4c00d806700d203e40d6c48b1b7103e61e983d91c7e37a46c581ad1c3d0236002848701f2096426b808d0b13001c85d44d781f2001426b85bf0b11135e0028259172603e401f84870ab2092c16384d7217616269668e52811b4b340464383a59a36e212cc005003603e41e983dd00ca01a418186590c3a09647278e090c56396212cc3d307ba0c0c32c861d04b20f4c1ee83031c22196430e83831be218ac6fd43838cb218741c18d570c5635721c1c6590c3a39cc16f8b0104e218ac7134259891e4b3a07cc005090e0f741e580f90146050c0a38db11b72122c6d6879909de0b5a0d9cded07a60f6471181ad84f20e0c1c98b1a81f30f2c1ec81f106f1006e01f801b0b22093424383cb07b21622046ce3f0912398a00dc487007e027c046801b07960f64112878101f249241bc824681f300fc243855907ba027c046878107960f64059813b06f216ba046c03f090e0f642aa822501f1001624383dd0ab20f642aa8225089a001412c803f1d6201ac0468141027602cc07cc0f900450236243800504b200fc03580a11d6211341ee8559044a02340d6813d0166008c2d781b3236d16be1ee83cb048e09342de82d681f30e6c3c08162811b02346d68db9258e175497092ce800b023424380f91c7e42ec1ce8d0b000e39bc00285af1ce90e7696c8798800f156468592ad09ad001607c808d1c7e16fc243876b1a6a009c96385d51ce638a473785df0f3208947f98df5043e39e48f3850d217612e42e08f1306b60a9c4068d771cea18e432387590ec6001434286b500fe001a002c7590eba1a143538005018503e6046848709360e742ed80f8890301dc95440f988ea089424085bf1e264b1c8f38ff306b617542868ced01f239a47418e810c72191c3ac861f08ff452423f8d9881f308942df8ff308ea188431480f91a161be47164ceda5aa18846fd4481a5a6391431086291c823c7c702439d88ea396c7244259811a340496385d51a26121c68686271a124b1c2ea8d130f3216fc68683dd079638a43b592d105ad0236226865d07ba196c1e983d9044a36e424c82591fe6168c2ea848100ea01c40358cef073a0c246768cf71a2e023468944819b72126411282591fe6121c24a848119ee196c32e844d0b4617546898d171a120f4c1ec847f19de0e741c492d11a2b344c67b83dd07a60c1467c827523dd1206112865b0cba11342d185c11fe60f742ac83d90aaa00fc758824b07361e040b18023249202cc09d813d236e38346f88d931ae6389c28d8275090116263c0837884b336e424c84870b7a162c2d5844706fe3fbc027807500ee01ac6778cf71a1e345467685c925a6344c2ef82e91a2e087c31c83890b121b8c12c4e2187ba15641ec8555027a050c05980231c420e6c0b151ef85c22bea846c05303ba47ba417d08d105d1a3e31c868e8d4700b43514ff38cba196c2268ff2a5cb479c971c51706f103e632e86571c2603e470652e18c66189c70b52dfa572)) (q (ReplayFast.packedGroup 6 0x19fc23f850f09f619fc43988330b3e1644300847f09ba008400c8011003a051c19c824b0ffa098c136450f8cfe11fc27a83f9245a181c33f88730b3e164430088010042006467785370f6a07448e5850f1ea533be68083f9100211fc01080190022007467792b7032e438467b84449a03342429e8d008f6b15843da4d0b883a166a684d25308fe19fc29e84fc902f157c40b4801900211fc33f854709f9341613c8f7698770a147c448578836368a400c67d10ae00640108011003a0ce4131847f028e164412584dd165636443fec7fd103a207c40085ef1a21215e33e854710ae16442cf8601166634049298c3b0bb63f3c7e686251f2d340623f867f09e933e6078902689a719f4030447f88fe167c2c8844f0896134c33e8600905b0fe4916447f8b3e1644301847f0cfa20b223fc67f08fe21ca67bc423022d33be008801d027203a243bc6570cfe21dc4394831891e126c76847f18c2220c23d4c7f1106203dc3d44ced9ada4852226c107089933ae1fb8e3890c7103c949482d9f8a181e303882d0be2218a61dc7c70ae220725eac40d08752cae33c8b2a8ff3167c2c88407246a180c0cd47c38ff21f0a32ac655110d2d36227844b01c61352599c59f0b322ccc30b4b3b87f21112599c1ad165720cc4394b1d881e0f9c8324b1b8c363522422c107232512ee27084ba8fd3485482592968a1f143c42281a30fd12c3e27687a88f5b158c3d648778ac621da419c5630ce221da3e6c7cd0ae220ca3fcc5710ff11e8e27684e70f452c2e27092989603124c76948698abe21a207dc22f01f5018636d87d68037018400d49ff8ac6158443149ed800a3cfa4b5c22f06423f8242dc0d91a8521361a28f94905f13ec7e2482589f63f1a3b4c34f0ed1203606c82068feb101c10347e187ea491a3d2c43125051da620083788ea30d3c21583968e3f123475346f9886235d236dc57110ed0e4e1a7841f072519760d688728cab15c43f046438856430a303c5ed0bde20922efc423240516ce2d992c48767023c1c286db0765143e0d081a70fe9135e3d685ef0f351136216904e835b150c42b844d0bbe06b426b8daf0912143a0d6c44d035a36c22efc44b1b5a36ac26b45c189323b622d8c333076d088611082230d15162618e90be8a1f160c6d98db509af160483344bb89da1e9223fc4e110b51176287845c88eb178c2f2830688b3162c2ca860288a705b40b489f4873b2c3c4f6816b12d50b86028812309360222114c61f21da474c8c6412b87f21d12093c5b108b10186140801b050a400200dd01d04fa4022003c6570cb21a02002c01b1e260f2c1ec800509564b92002c0611cc6018473585a900c2006c96385c11e2616fc00283cb07b20de440685171c9e47d487a80071a12203c02b912a80c3006c78983cb07b24b8c00d85bf21ea018207ccd17070a3452030c06101f2006c093839d1ca5049e03080f9024e18cc704412780364b1c2ea92e080c303e4030801b0b7e08946858e551a1e38b47f984531cdd03e626e801b08fe049c00d80f90cba112c32d85bf220e203c97080611cde39cc6e782291a69049e32e801b0896196c2df80f9220e4b8468640f9803616fc07c8cf925b6343207cc061000a049c09586330c560b8473d8dfb01f2373c25d80271e010b8600d92c70b82001432c8e6f1bea373c69a80270ed211d2095c12700ae018400286591c26378c6e78d29004e384497082e101121a7430f884d0c39049e030812b024e384c6e78d28897734a477c8d3888ff001c8fa853d0b1103e670b82731bf5018626e801b00c203e4316864285c301e440740f9800e14f48fa4061803613742c48db90c66369200dc0f91b7a018426e801b09ad03e66dc862d00c336e41708db501f201820a6c0671e8901860308db10cba196423f814d1a2511fe25391a51b8103e61708db500c211fc72c80f90b4e0184002862f1c121be46f680551c461de472f447f85c24b4c6e042e19b6a188407c427585c2095a07cc06101f238dc72a8f1f1c12394c13a86291cb109d623f8d051e120a9c6e78d2f0066394c2d58f1f1c12001426b84b90b0a1c6484886a70e9a4a9c6a987231bda09d4173447f9b9e34bc0198e531e3e3824002865d0cb204943148e5909ae353425c8ded0b0a195495240f9800a197432d8225089a03e471f8e6f1b9e16f478f8d351fe6168c70880331bea17042ea8e7305c211d4686803f00d6129c7588e21049911d6139812500aa475495240f98cba19640a685df01f1096625381471d6103e611280f904b23fcc2de909d094e27fa12ccda504ea368207cd2cb000a089407c8259259216f47f98efc84b316ac00291eb1c2d03e6002874d212203e47098dcf1a5200cc2c284b909ad03e63a5861f044a18a473d85bd1fe637ec23f8e8280c311d425d825901f2006c26b80611cde181c321c6311c21181e26b8e6f0df237d42d880050cb21dfc8878d330e4234d4848845880c312ec30386f901f2006c26b80610c5a37dc13c8e2c8c0f12ec303865d07ba0f4c32c86170c3a175c181460780c21c8c3038de305163792303c06104ea09e470044bb9b8203e400d862309ae189c7374135826a26ea12cce3f01f238ec00d86331c0a09643168e4084b3197432b85bd0592181a049c25917a901866d6809300c2059407c801b0cae155428c84bb0c5a) (ReplayFast.packedGroup 6 0x31ba3a1c0111fb90df6008837c8dfb00448a7432380220c8a355c01111b91a160088e468c27004487745a3802248da2acc0110c2515560088dda898b00446f04451802238921eec01123c90f6600887448767004495d43838022348a1b2c01125150b6e008909a852f0044924428780220b6a141c011222908de00885a280470044011421f8b9201542d682830056087c8c6823701160e8c78382e6846f16b48aa421f8b9216b414190fe83df01ac8d441b382b207b42958f0500ea44bc214880b218603e628b81ed08a1023628b90c0800f087c0f78db903661bf400283cb07a60f641ca8237000e368404680650f020dd46b18d9d1b524aac6e3408d811a482c07c849b259d03e61ec83d3072a03e467e40078b0606cc6dc81ef043e001c11bc2370b064ad211bcda11b52370c2aa8db500e2126c679813b228a45e46c186b91ac5087e6dc81b30dfa0f741e983d9072a087c1818da11b5200141ec83cb06ee08dc5838afb0f3e0b7c6a34237800a0e1470e8ddf1d0a357c1b282df15f1087e37e8005043e10cc6d08d9d1b52351c6e387a100b60eca10fc30b0f1e00141ec83cb06ee0f4c1ca86fd0cae19646d08d9d1b52351c6e38dc3043e17243d0805b070a18e40478bf9106a2ffc60086dd1fea42dc3a1870b23be08dc14b872d00621dc20f7cdb90f5e06ce0f781b3000a0f641e583750f3a301a0f7c00507960f648ce83771b7213140f7909d000a44ec6d88d9d1b5a1e8467841efa13a0f4c1ec804b0a2e11c42c581ef218200540ac8397214507be00281d71b6236741438cf2836713146dc909d0ab206cc1e983d900d21ec40f791990b5e0e0a2acc55900d2427400385830a8a46841c1400787960f4c22280068ab336e484e86570cb202342c186850d0115566d8848f1b69131684e8227000a0f742ac83cb0cae19641ec855506ee1e3417a87b500d213143c080b30f3a1aac3d587948d5700448cc80410d551ed66dc909d000a0f2c32b86590f56023489d8b2c8f57160c340926709f91e3684e83cb07a6195c32c84450f1a203c3408db90cae160c29d808d165e15a459a478d87a60f2c222800507b20ddc03487810f3a00141ee85590796195c32c86810b061514050804100760b4426a878d0f5636f23d8c39704bd067e0ac81eb007a067a3d7c6fd16591eb61cf90a08f431e846d447ab8f5617bc2f68b6e8f57305c2f88b748f530e9c8eb47a3807a019c0ac81d10a5e065a3d0c3651b851e7e0028e011b9a0d9470c479d800a1e746e88ddd06ce359a3cece3106ca0da46b4479b83b626244ad81ab13211e561c18c068f1f00142d685a91bb91e3600283dd0ab20f2c32b84d51cfd1b6e667861117c51b0e01e806703d602720aec15d20d21a561e1843c8cc70eb43f441fb8022109c14d834f20c241ac0fd80011ce2008c5ad91188cbb08bc15b40d58022032406a4655802203448b144539e963a7c0ec8f32873b114c1ce4601802216f495d4457805a115c044459f801e44fa2ccc3ab06420eda2c8c32d076d143e1938d24835b109c4264011802206b4434887289af0a6c136401d869e442a008c5410022197200cc4ed06661a52008c0190022007441987af0f8213b4199857f0e7e1a6c1db83b1103d0076008801d0f5a00442b2878f0f1a135c197879489af195c0fa841109ae15fc399873f208a1a6c5759039076e4a4c3ce87a1075a1e6c830879e89af1e8c29e855f0f550076208801d10520c9c25dcd250e221c1c227401d866610442b28011003a135c25d873f0d3610ec1f1850f03ea1ee41db865720720ec44019061100d143e1db87b107621f1a25dc57f0abe13a425d87d90a7a1f4225dc4dd169a12ea00ec5630aca1f743df850f0e221c1c2bf801d13fd143e1db83b11039135e276857f0e6641143f88668889f13b42bf444b85360cdc18342e387c60eb421c426d885a488a04dc5770899004604d81ad10e620cc0088681210e03643fc409b8fae06b42b2887280332144008c09b00320cec599844b1656004417184d70cfa09b422744d78136006419d859f0b22035c92992350bfe3c82269c5ff05a911fe19d8b3a889f1f0c32a87cd11060fca225c42301360064131c33b20f9018620e86c50b35006626980190cfe21cc41980610cfe2c3c43940618cfe167c2c88061089619f42ff8263105d112e04d903d0cfa1952030c061013640f4269406180c21fc433f8b331049018604d8335084619f459d806085d30c7c20d922e84c721942f68886821f0cd4168401d89ba2d3200ccb330136007400c810f0cc619fc4398b0f207a13ec3d48f108043107c37d40118136434c01080190022007413142e388420cd484042a59f1a3f5c1748f1884db03c459987cd05c63612132c0d705a1026e04d867d0db5026e33f88730136158c33e87dc813719f4287925308fe19fc439883310ee1b0c27e87b500322004287925300220a94680802107f210f40cb90e101361644125830b089e112c2cf860109b202d443b86c30cfe21cc23f84dd0b3215dc3fe826503a2205c13691cb19f2135a3fed0cf1a6d0a96287925308fe19fc4008d0110ee1b0c27e83f90b3e008400c8011003a0a94088843d032e1ff42bb91cb1a6e07423fec87310661ed629b857a8c0f181c7f18fe905123ad2303c6071d9a09fc8024607a53e09f4762450f8c0e))) (q (q (ReplayFast.packedGroup 6 0xe040424129890e3f441378251010e3e7c02a849309363f047e5828b001a002c95481290d9e187c12a82dd236a0a92094c1291e790a2e0438f9f1b8a371c6958fd505160a9c1588ef70ed613340a2858b0c6e435c2918482851734ac7ea8fd104de3cf401a8dc51b8e1cc4367861f04aa0b7414582ab8c423f5a145c5d50c3611f42c6852708dd0a063138fca84d342747c642578c5a3f2a114c28b1f55021e7e882571fa2021c7bf8121009a4aba08ecfd10b523f62043c0871e32004c7c68fd10e4608a2043cfd1023a021c75684ad04ad021e08e8487010e3dfc7e882811e7a00d42ad869f216e04a60948fd883df18bc7e8411d810e3dfc7e881ef1d5a01443178fd522ce3bdc67f811d0c52124c0058fd723463f020f7c041023a07bc77b411d850216b408e80a705561b4c31784b9230e3f520f7d1670241021e7e88f3d010e00bc77b8dcf024318bc7ea40878b7e01347e88dc5010e3ab4090806913da175c1144121810e3ab42df8fd11f1a201436e86e10d4a1c940908fc100ba3f2c25684ef21761dac7ea84b91dee047405387b082433f440f785d50451021e7e88f3d010e077c7d5408784d2021c2948fc0810f09a4243828d24261a74876879d1f1a048403c85bf01e20c2c317808700ba3f547eb8fcb2582178c2eb84cb059e185c2ff81490ce613ea134c28d24261a74876879d1f1a42ec84e8fc10c5e01747ea84cb1f950876253822880271d7c7e5821d1d5a004c7e084a71fa208a63148fd6843b3f441148fb700263f04317821d0c523f5416e8d031fad08a602a80131f8209a47e88229229620147eb8f19241614a624f82578c663f2a114c02b0dba187c85b8af9258616cc2438ef722ce3f5210ec05504d2126412b861f15f1004e7e8821d0ebe3f2c00992c3237e1b3a10ecfd10ba609a42438493091e122c7568fcb1f6e191c0098041013e4b0c03286cf1e32187c45d40139fa23bdc10e84870926122c7568fb70c8e00ec266809f002618dc8fd84030a2e10f210ecef70ba6018c1348af31d5a00ac57c861f043a095c78c82dd027202a4088806d1eae08a4294808a95f300ac2d6869d0d9e022419590e495e716b41348fe50c3e3b944028f188ebf18cc7e846478ba609a40a1813d1dee3c64155803111761b7485b87311fa1067e2e98063033e1b74390918d0c8e1d7a574c28f1d5929b68de8fd71f560a147bf8b931af927fe3138fd68a231ebc79e44c1880e066a237c46f08e21304288855c93ef145c6b549f5801e002c0e84991807e46524c4c40f20f24a4a45fc1f9052e0002434c8690ae220ca434c82f13f120ce4178b528037006c7ba444b884e0a6c181825b0cae1014225829703f2437a225c4050cae109c14d8001218a112a07ec869105e1b142af856501fa27d493c88be81fb10cc419405f80be03f236bc30f0dad25a63688e668cc70f8c331445d800a47f201bc03708b9256e147908c8b8312542e048778746469a408c31310ed053601e814c8f4320443d0493f883e430a02ec48f00b916e62dc92a2847b0da411e44a7894e46921b0c3eb06c11c161588704922f3a4470d44138826352a3c2c3bb0f092376189921a898b416c26240fd84f203f246ccd651c991b5e20686d682e73adc0b9474587fe1d12468c3cd1b95220e209926c90ef0fc485e48739a623ae2419c82f10a2101c20786c520e61504439870910660b8c43188b115ce063440648738a8214cc2079049041620bc83988730e7e1a6c41988630b362bca439c2090a7a15fc2738a6c90a315944f946c590d2214408c882f0aca21cc44184ed10ee221c4f789f70d8a4852443c407207a0d1442648838abe14cc5a1487786660cac8398ae890e719f4417485190a221a62b08b3890a3157c4288b428307060c3a04865881e143a428c119105e159427685410cfa41cc1a2893f12da25a42038329109b35540cd483392da218c4b447c7a2ae1f1c8c9482f8ac62d1a414c6572419209621783de84cb100c13246d380621b4c872480f881e4844696479fa0e23e32157c3e70f3d0ab683180f720dd08ae3088f24844f203c77982af1dda0ab4777401f817207fa00bc227002e007c11581cd212a074240fc3cb087920762a18470902f068c3cd481183ea195c2039076844b0894408480f855e3de41558f98855f0ac41578f6c844b203c1128227102e089c1358c3a902f34147b5480f844e08940ea438d873e0e32403c4512325200e273891490034af446885ed11b10ece2768892860f0c1c1d983028ffb02ac48b471b870e1c6a073c00506ed004e009800b01cd1fee3fd820a8f9b004c00587cc8ff3103c18d8e6120c51fc6216915a8fcb37cc2a947dd89d215fa3ecc42d020e084a37cc5790df11f5e21687b48fa30c3c87947cd8ae6184c08182148f8f03fc00847c387f2081421e90fd0f5e1f92300c29b0c01112e14d844b066e180618190750c020b423e0c5730e291efe0ce87b9a09240ea3dac57322b6004410b479b881e431c105436386c61e6a3d8c2af01851ebe054804300211eae82783c304090e0e2ca834f0b2e162c1c147a18ae6101c21e8205251a456c10b80a900211e7e0b483ad1b2a07fa2adc0510ab51e76402910524251e567e58f1902463ab23c7c3e9065e3b0a38dc73b0a3a1c6a3c6cd6b0335004600890508257004409547458022) (ReplayFast.packedGroup 6 0x8942aa4125844a1312090c22508a1047611283dc81df08941ec4097844a0d92045c22505b5021e1128296810b08941434063844a08da011c2250045017620d905480b7153c827405987fe0c42029d0d9209640e201dc3e3101d00e61a4868a806b10b4414402787220e3c1ef401782ae0164341400980b2029c0044013804e3edc7e88013090e122c24a84991f823f2c7568017006a3e7c84e82590f3d005e7e880271f6e004c24c8ead092a3f2c2458fc1094e3f5c01c8f7f04b2005a01ccfab0026121c0138fb71fa212547e5848b1f8200e424c8ead00d600d47cf909d028e3e348bc8f3d21ba1b3c30f916b025100d67e880271f6e004c24c8ead092a3f2c245821d1f81005e3148f9e8027009c7db8fd10b5600ec02d8ead005a01747cf80351f963eac009869f0d42424485b875b0e9e16143518f7d09723f5477b82cd0c0a197c7ec91df1fd63dfc2c3864506b611da009c02700b6004c01a84b31f963edc756802d00763f441708f1900e2005c02a8f8d0bb2014a00bc013004e016c01a84b31d5a3eac7db8fd112b63d5c295802d00763f2c1708f19011612fc0eb81df1dee005c288403580b63ab40318fc100ae00ec01a4063894a004a02ec05d1f1a3f443148fd70bae07bc7ea85e300c60c0430d40639fa2004c3198fcb094a3f042e380271f6e016c756802d007647e478c405380a612142958f5680bb3f443198fcb002601742528fc080bb016c7568fd1004e3edc36f8fd10076048202dc05b1f3e3f44319805d1f95016e7e8805b1faa095c02ec4b10025016e009806317263dfc02d8fd7237a3e340438fd1004e3edc01d80131fb2025c79e84a91f8201740cf8f1902760be440c861d0af203ba02dcfd1010a004a01dc03b00b63f52042c62700c712c47e5405b9fa2018c7cf805b1f1a09ec1378ead17263dfa02dc06300b63e7a031c2291fa100ee7e8803b0c5e3e7a01dc0131fa200ec7c6827b1d5a12c412b403b9fa200ec86682aa80b73f447d58a6d15d100ee7e88069023a3ab2009c0131d5a00ec08e8fd0807700ec0318fc1004e3edc0098ead005a3f443a786a1010a016c7e54085810a3bdc7e880271f6e004c756802d0e9a42442c284b9024a3e7c0a284f8824b1d3c350874b0c3e018c7e080271f6e004c756802d1fa2156c78c920b06fe3f5c2ec82751f1902167e880271f6e004c756802d0e9a42442c284b90e9e1a840318fc11efa46247e58f1906fe17647c680550112046427c4063804e3edc0098ead1fe23f4202dc2e11e32482c4ff403b804e3edc7e885ab226a17747e080399fa2172413440359fa2009c6748fb680272cb47e880131efe0a147d5401380263e347e8803504523e7a01ace991fa246f4042402986aa49ca009cfd1002609e47d5401380263dfc0138fb71fa200a47ea8b931f3e00d478c85ab100a187c3a582e6806b00a47ea80131efe2e4c7cf875f0d6a3f2a014c0131efe00fc7e880271f6e18bc3168f9f1f9609640a385af1f82027c0149091024e3bdc163900f20b6091a014c0630e42462a009cfd104de004c3a68120802700d47e0806b00263e7c0138fb700723f441379091216e161439884b9054e04943a5861f030e3f5422c80291f963df477b803b0282027a014c251094e0dfc78c805b0051061e7e8826f004e3edc01c90b70e6242442f88584824b3f44090c0271f6e16ac1734087804e3edc7e8826f0b561c94904405f8b3a180a01ac0271f6e3f44137914d1fa2018c8c540299f1a3f5c15291e0804f3f440138ead095e00d2013cfd100be3e340148fc1006a121c03c80871f96009c03780731f563c643ca8f5700ba43ec40a4087895600d202fc27b0b9200d42438fd91fd61d2c8768487221e12847e0402980ee017a013c0871f3e0a3402f8fc100ae171c01a848700523bdc013812503b60222014c02913ee048208ec28f1f55021e04390cd1fad021e01a84ab0501017e01a849f1f9627fc01a849f1f9643343198f9e806b00a40258fd90b5200d47d5805f010e3ab408e8f7f0056477c85b874d030e49147ea86211fae06cc89a8fc100ee468a0d9c49309363f042408fca830f145c014411d8052145c8f3408780be4674014405f80523f647d585a91f1a145c8f38f7f023a017c10f8f571d5a07ac043411d8052145c8f38f7f1f1a3eac01a8fd9023a3ab4249802b1f82477c0d986cf1eae187c8ec411d9f1a00a428b91e71efe004c7cf804b248a3f547d5803503e2021c7ab91d90dba42dc11c8ef70282028a043c04b08e2164c0ac80670046012c344860921b500d67d5802900960a3c14282791d5a3dfc7c689910b7e479c0c3824c805300d47e0802903b23d5c08e8fab010e3e7c7e88f3d1fb2382c35c8ead1f1a01048de91c5010b3f5c0a38280805300d47e080851f563f4479e8487095e3ab4147802903b71a843a78feb1fb1076608e80351f823eac7e88f3d1c16466475640359f563f4479e8dc5094200d47bf845d1f1a3f6435c8129a4323d5a01ac4a11f56021c7cf8fd11e7a00d414281291d5a01047ec81d91eae1ae40ed8f8d076a17646f541d9a1c640440a385d513fe3f2a094c0851f563f440ec8f8d0252087a0ecc4a1213902167d580871f3e3f4479e8dc50b8e17242e18fc11f1a3f5c250845d10161e5c8de82f71efe3d5c28d8ead212e437402981d902ae)) (q (ReplayFast.packedGroup 6 0x17c436b412b999a270c34285fd0b2604ac33a8b9f12520c9c3418d250e121a343858571149e333c3bb9045159617bc352860d0c1e180c029871d10d643c41ed86391836194c320863e8257164c30f8685025617f44948675173e16bc2b981f7024a1c543f880f102120c9c2e3870f0d5a195405a84a10d4b15a46614655825e150c32a45c7876e3fd42e346a383422622350c1d111b20564100469d8e124192346d045199e49a456546858b26187c81e8a4f0ad614ec661465b8cb64312301d0490c062b2a341c411081e2b7231fc7030c7d156e207855a825717f42c98be30cea1b6c30e812a8cab13ac64a412b92520c6c21983431f35005e0958016801304ac004464782561c0231fc12b0dc918d6095868c8c3f15b46544613880614a2301d0d9189d17fe03f86348bfb31cc33f85928bc747ec34482008bb30ffc29445d38eee0d8487845c987d2103421a870b0bde0a4c1b086ae8b8f0eb461345c3824245422d9d06b20c207422d7c571149d16b62118b3a8b47423c3e5911f019a07640ca45939996161e2b18ccc8b0b0e9c6bd455b88162a922acd26f04be01cc8e54555a2a2008a010c02122d224fa294c205087a010c293c429052e02a48ad4523a4ee09a4843451f88220c748208aea82bf057c288c07303a1120e19a90e08257120c2b2812a89f317e40cd44bf884615dc25f85de89df0764109421b8aee025c10d44cd835a1c22265c0cd01be008a24fc21d210d09be218826e889349d406c924102ea11221dac3b5037205fc0ba844687a715dc28081f5042a413c3d5809707a64612240c29300b904ae241856302550ed634a9282825704ac43683b50cfa21d21dac8750996120424187d5080e213c24f83b5062213b43d343b5876a13142bf873f0d3620e420882e30f6d132e24187d5025614e444086f50abe21ea262c5010a62154c0c68d4322ce146225fc269042d120624088750ac6120a255c509037e05e48e344a782ca203224fc56110b112162018206889308141e1844704261eac0da849f0365111e08180ff004506562168121042504ae0ca8871025615041dac55f10cd04ae09587b6870304cc2148213209e06f42a6821d05561282099c103205904ae3ea848307021214095884f0ac6219c0d181a7088e0eb42b081330fee1fb493c80190f2104ce0ce813304260ed443a4133834e1584214883f109249e409944479a62067441d87e7106a47241dac40724ee03bc03884468267101c0cd86710f4e11242fe801903ba0eb427683330afe1ce439f86ad0d3604cc1da80b51a86208a224cd3100320eb441b412b87f210f40d187ef033a12ac25383f9034e472c224812b211e210c256c137245912ae1fc80430409129e0b2819d034610cc0d384ab23961fcc3c88d310fce158425684a70afd12b639b86bb06ca1f8a255c4490256219a224c19d002a01c40378447032e0e4c4214447888e112428b8fac8703120c2b1838110ea19f442744a78fda1fac92984ed0f210e062418563070219c443a44a586d2464a1c0c4830892147c2b18561090a1cbc34d838110fe217443e841120e64a4c41543818906112428f8563094a1cbc34d8381110a10441718d3110750e0624184490a3e158424284a50e5e1a6c20383b510f21044171819b07021f942fe8836876b0ca494983b7207210441d683b4894b112428f872f0d3612943e785630fb6129c3ef84110ac21f4c83992930f91129e2b186710fb512962b1867d0fb512860458200893f1534155436982060da2239c4070f1a1fd402584730b76130224ec1d902cd12162af8483832a21c2240c67110f111be8ac908724ee09a48c943dd833a45821bec33b23e506560ca837c8703208c698882a86d303fc0459274832b15141c081950a7619ec1ee87d4832b1edc29d88670a6a11bc240836910be06543f64369890214d493c856906d1120629a867b090215a444044818ae611bc2a184470892146c24080d924ea0c4430487ab07860954081804b21663eb2240c56910c10e063d3854309020ccc2a283810f6e120c242884120721c2482288530a6a21b2242c5730a86112494384291d2242cc2c18fb88907150c42a807f08de216424087ef090a120c43187d5207a209a242c44708921c3c394849d0bb6204a241cb1d0fdd1206275885488ef100c21f80cb087a037412b43698f7a22043fb819586d2065490a446f8cf615b443a445d880610fc134843c88a30d3c3dd444b863643ca1eec5710ad621f21ecc5e90981089619b8224876b20f41ed884a87070fa494b43818cea21e21bec67f109d0da622481a30a3d0d9603e83af03d10be61fa910c85cf15fc358928885c3379c2a942db8ada15a465b42cd87c605a431f81fe855708748ed80b2854b05d410e408f84d6023a14bc57303b2085a145c3e5250105760fa815d0ab90a1e3fe8c0c8323008c0c880cb04090a161428287128e05bc4d7428782d205b451c4285942a26340b58c0885030da477f423b8daa08ea112c225089509d611288be84df08943e34269844a1eba12cc2250f99095e11287d684ab08943da4239844a201a11bc225070508a611287c283f708940fd421d844a195206ac22501a9004611280108257089409541f1844a1d120f7c22506f9076e1128cfa83b3089434241b3844a184a0cfc2250b45061e11285588253) (ReplayFast.packedGroup 6 0x14e429b801a82d708f4558401b89da11e42be90730d02006c296857f0e6641243d68ab0803714b400d857d2326456468c84ed09fa436c1598f37145631940b589a288f314b4484857d08f214cc340865f09da14dc295c03706b6146c2be84ff02e63f247d785b500263e8c7e186390b8a14ac32244798a6e13b42be84ff00261994296803706b6006c153851b0a6605cc7e48fc31f5e18e42e285a90c9e1d9c3b69091216e1d6c39285b90c8a11e47ba85711f723ac42e689ee8b9f1ad42a9452d803614b488e452b8eb21d848768765217211e43298fb9070e14ac7a745cd8f8a35122d5c41108162aaa2bac4ed05d114b62b2844f0e7e1a6c3999049006e006c2d590730b9a14b450689e10aea1b9481d452d8e7e1a6c399904920c614b22e6c0370e7e1a6c00d84510ae916ae2278037003616ac39f869b0e6641242be84ed13c213ec8318db31b6a283483085748b57006c01b844f08a21cfc34d8575943e17344f9452d9a822792284c31b17a900de29b803689f34a543884037803600dc44f85330ad6249a01bc533006d13de2b1856514650a162b28a52806f00dc00d828489c71594249c55f149900de00d803709d20d9e51b856b192508f607b8bcc806f15f400d82a70a3613f4340866500260d9c25c8539014a3f0c7e48f370b52171431c864f0ece424485b8037047a3ebc8f38f7486cf15f400d84fd0d02004c33282a70a3614e40528fc31f923e8c79b85c50c720d9c3278767216e1d6c11e91731eea42ec7d742b3a326352490587a505663ee2142c6710a7241cc1424035853600d2159cfc309c6124c1598ea489c73ee47e1848b09263ebc0208ea4890b1214271848b0e3d138e7dd84991d4512167d68fb109263a821c2c40509f10a16052857d0a362c2c27f8f370d020a14009865f1f863f247d185c50b5218e41b386450eb21d8c3b286930ca643741c383851eea3d3c7c390bb1d3214ac3af438989c2247218bc29f05ad071e32c829b1049006e29c8533038e0e2400d903d0afa13ec2ba86650a36004c29b88031e9e3f247e18fa30c72171432787670ede1db484886e30e4a47647c3909d0a5a3ee4284847902e63eba0e3c19d071215f40e3903d09f60c5c29b852b10061b0c27143178afa40f427d80130712100c10380dd0a6e14ac40191fb21c63cdc7528fb91f5e12347e4868f1f45071e00d83890cb2100c0fa857d08de10c40df85f9038a352429b852b100613f42bf873f0d36121436181c703120a0c1ef837105a21e8486492451b221d7c45c41c78d8614ac6a481c5038e06fc218851b011a1e9c2d584f70ebe1dcc18b44f78536374c051830b0ebe0edc95088f8890b17e424244e38d123ee47528faf0afe123439989050f72229a1c4c53300361994201857d0a3614dc1c4852b207a004c27184f71f72173c7e48fc30c72193c3b3876d21221c9423c8faf0d1247ec103447989164b7423c92bf1e6e013c3c08ea48b571c8c7dc80131f863e8c7d78f870b561c821c4c537003619942be851b0e36427481e801309c613dc7c38f4f071219447e18fa30ede1b8c8ec471b8a6e10fc07191fb0afa14dc27b84e31e9e3ebc7dc80130b9e3f247e18fa30c72122c38d431786860c5c3a347ada0c62f3200dc01b207a158448e47a7921615a448747a187aa34723cfc5630abe24ca3cec41105c50dc600283708ebf3b742e08b01204517e606585f88e9f158c387c55f198d138e27484e3191117e606e80968b9b0cb42e645f587c61eb225dc0cb097511ee1aa8828803740f400d84738ac232ba204c55f0e9d0b962b089be859f15a466a401b8a66006a0adc5611959006e3af8539081240f408d908708e6032c0ad835b0a0e154c0f882e50bf217d4167806308f615f429b8b0b09fe006c7e18faf1eea33c47dc415ba4ee40f40fa922702b6157c2b089b7066620840298bdb188a109c38747958abe329a284c4030a1210fc21e80dd032d1d7e299875e8f231584633475fa07a31a2204c75f066613b4204478d8ac22afa204d03d0afa102408d475f8a722ac42be86810a6615dc93b9087251a032c3af8097042e085408880150aa60b3c88d476b879e3a44141475f8aee10b48278217037e04823aec55f0ac22b023a7c561196d1d163a485770846085c0df85df08463a4420181111df600340c892b680bf483c260858f00bd1cbe86a8aea8e5304ac33e8234802b005400581968e43122c3ae470f853620a2381c3ad02d2463a11ac12b0cf608d2380c25b20f51bd621687a08d4b057c18146858abe15846584235846a332a25dc0dd004508d625d85410de908ce11982350b8d191e0c0855320061fd225dcccb0976159452744bb938624a43238c730d4a1a145cf86f50e02104425d47019a621b5461346f58abe330a372c19d214d1b862b2894e8dbf158436ec565148d191e665812b20e6191a36ac3ad0031102617284088d7301f41d781e68d6b17e42fa80628d5f0f8c28f46a58ce204aa342c32b0d091106216829b080619543468195024206cc220904e8d1b05d421e468586662e12095cccd025615142b18cca8d0706542a5817523851956201928e8c8f158465446418c22017231fc4cb211d0d662cb83588c3f0fe419f8e388c07138c2fec5ed05d1171e31a86468b3b0af416283de8b2f165c2ce8b1a8b5f17b42f78b948b27))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3231ac03b13250e261c489c48beb187478b455b86520ccc44543898cf60e2216cd1f505b111ee14d842708f510e621c897f0666223221cc31d063e223a060c0c1017a02ec4a040c191120304445403987da00e21c4c9c705fb15b44da42d593b23d1c4d0423789da23ea070c6350ca502be07082fd054615843a382d514920ffc11b80858cb210c42bc808522b23a448c98d6513ea1aac0578d48846f08dc57e87610e8a0e9c2b18ac70b0a205c1c48165246508de65d8c4718d62b0c2ad83e90b090386151867101c20bf42b082d50d0a08dc57e85f50e221c1c3d74237985e23ec11b801881c318d4151875d0af22924910844d05fa0a8c2b0867718ce08dc89e86e50872158c070870b182e312c9148b988f87158c65d4769834e068c55046858ac6305a17ec2a30d0a1da43e183ff0cb234dc3a886431a920bf471e45b9a2b204cc8c981bd043a16e422347c38d0a0a8c3b4846f05aa1da43428561253a03bc6338563182e1b544914769854619c43b4868507b64a723d7c57f09da2bfa3b4c2a30ce21d7615185610e8e19dc6548563118e2bf43318c168d0b292431ac671054517966a486430bae0d3c0fb842b0cb2417a16ac6770547158465782a30ac21d1c65487bd18850a8e16a86530cae18d420386850eba0a8c14e85e48547194c16a85610c6a1a143ae87910f8e1da447882a300311da61d6801912391d8e07787630fb11d762b08c670f921ebc3b481650eba1f0c40b47c98ac230442b08663157d1a162b082d50c6a194c3a38c6b0d0a08d23e3c0ef0f291a162b087470f8e304c3d786848f8f101c2b087470f3a1c2c39686f3246a2e540cd8b3d0bd21c823e1c3b101f91ef642981a70edd0dc61b887bb8542008a1c0c3ad07c610d20ecc1a703462a7a077c133070203fc07784a101160f14068821d03b248fa3dcc25b225d1ede09b9086810b100c06b80848d4b10c435284a28a2310c40fb8659053641ac19b810720c2128c28883028f6b103417147b18af210c473691928f5f0d3c0c682e11a8502168ac919313ea021410346fb8df63b0481c47ad8cae0ffc2f247a78dc60b8a37dcb7f0c5e2f1a14ec34f085207dc414829d07fa1bea2c8c3b10b211e8e219811a8bcb17942a947a188661a023c0c3e3064208bc30a83bf06d5179669b85e5215638d20cbd129233e065a3b9c67d12751dbe32685208edb0cd4416472187d60c941d7822f0cba0ad405a83bf0e411976192865c88ff108c23f46fb947a076437d4767a08a2bac50647658cfa18123b1d28d225249da3a2c5631895141e273857e85470ec41d68b0c846f0eb43a241c1884e07d41ff8237069e141c853810f0546018c0e083791ee6008c1bb82a106e11d86205840f15411d2620785848e8f158429987948e8b0e9c5fd42d58ac20b52393c32524950e4e2b2894885f70f941f188c885f30be417d8392838b175c82e81bf038a101483f82428e4b10449494723884e4432390d1e30fe91ad60c5817b02020414011436d8de61cb4192836106d90176189805c84cb0fe406b82651e564ada318c3f7067648b216ac5630cfa32b214fc571159d0a0e2b289e0848b063c1224243810e1ad416b82d5053e0a0c121806287130f941f48b98859b0eb416642e188020b82127c333049d08f6318823c86e713b41c4437186e60dc217cc41f05f10a5e21482968b57103c2d5471f80361ca209ac065026908de2138236806f046401b471b881e1fea0f5c1eb0f45104e1d48412873b075c1ce41fb87fa07ea092c1f502491b96206840b17791b8e2068411081e2a5236cc3e70a3d18a61d386288d9f15845ec46c3a5262d82358c56113691a4e2b088e08d1f15842af89b68ca715842b18cac8ca3158c4e3464f8ac6294a317c40d0c5d18d62b08565148518be1878d248c530f9c85046258be2155a04bc097042d186e4cd839f131d14061f287d0827315dc28085f91a0e040c09c84a08bf315dc1e980d10f5517462b18c768b9b15dc25585cd01a203142238097042917362bb84ab0b7216f622387aa8b730ffc0c482068a5b17b45db452b91c61844497424f86562e0a024c24f009201143fa401b8a6600dc00d867d0f3d13a607a80f30c6909ae38b826a862f158c2b28a12825b15fc358812c84d70c5c30d4029838200a20eac1d504d609e4899426b9eee09ac7c442819f5e3cdc7ba82811f9100de01b801b0cfa11e62998a588567162c3934241a01608f48178629206908f6312862f206107260fc86d8806f006c33e803682e7158c2b089bc806f40f400d8037090619dc30e857d09f613b429985391f8e14dc0b980a31646024a0c8c2d70b7a0b4201bd03d0036434c01b410f84b607241cc4037806e006c33b857d09da13ec30e81131e223f1c08781878ac62f9a087c0f7011d03862b1856117bd033e2b18a92811f1844568403780360fdc2bb84230e92085c74885f9037e4adc0c88049006e0a6c08740378e8a006e299852d1212006c27685370afa1a04839865f0a55006e29b80370036465c283818704821964217906b0cca0a6c29683fd0a3615f411e84fd1eea0acc2fd80e11a360b4c06782f70046013c0098fc91f0e18e42e8864f0ede1b8c0478fa2856719941ad82a70a3605cc0098fc91f5e18e42dc86cf0eca193c2e28fc2847b13a4631401b803614b4484401b8a66) (ReplayFast.packedGroup 6 0x5c0178ba90d6e25ec33182b0805f10ac4c4819d072e0f14188401787c615a45d08571002e295c2998762802f0f8c21d870b044215a4379872d0e1241242b889890bde27e42e987810cba083414a802f002e055c3598170807700ec6ad8185061637541f184370e1215a481e90490ae2278c376853314ad00ee1858569053a2a145bd8ba900760ac62998bac853b0c2c6ea83e31ab610dc38586f30e5a0a74154ca71044617bc2b882b70f02278c05a82a8853b15a40c285ef0ae2262414e8c57144a14cc35b8c5a853b0c2c6ea83e3086e1c2c379872d030a0a742998b4b14ae1e0406c82a982ca080214ec75d030a0c2c3f1803b0c6a1adc66b428b86d217e213cd25b06be09e213dc6b712e109e63bd82b484eb174c385426d80121a02121c00919a1058e1e28162844b08941218279051e3af2121cffd04ee3b82112d0211d9a09ec7fc42238fa62a120ffcc1d075a31d20e2c07503990616004818519550036006800b2205021e54287d3153100fe0068808806b05648844009801241cc0048405006a00fc0fb808705360cdc1368107085a362418185d70b9d021e33e8009246a0ac4004803f246a00d414e81c51e3a19c40049235051631d481c8709208a2bac532856f197d00fe33e803f0516075c3a9803f03fe19c41128ab513c62b845538a71010e0f9c1978222844b0a2c63a8f1d00a608943d483e7065e27e2112c32f16a9088e38987ce807f00d4004822306fa00fa111c657066e0894830810504e900fe0048035038a10141a783770ce20a2c0ff8223048600fc636424387622d544fc86d91609088e1118f8e838b1d840e24223880a33d20e2cbd106322ca2043c9e30ad62b4a01ac67d006a31b40ff803f8ade28c201ac2a9051607fc338803f1e3a00d46158a190c5215ac3848c23208a14cc7914035851607fc00482a90ce200fc19b829b03ae021c0fb826d020e10b401a8303038a057c3ec408787c63c7416682230f5215da01fc009066e0a6c2028225084e041c080810504ea11ec32d80870046090c168803f04ba26cc538869716a90b6675b82d8859b1f3456242a998ea0aa40ff82b10d5e3072158c7c917b90aa63388009197e48d42bb428b801241cc33e828a83ff48d400441fd869e4a1409980ff02ef05dc1bc41e186420c3c58241c19106414c93541a596220d2458f40bf8626497a05bcbe504a62d1203dc42909dd002633e8c75174207048fb82b1001201ec05b80bf034a15ac0f085331989078662883a70652332c3898cd2834b0ca45328a25074e1c4c04d8a5c817f002442280b780f619c46c692930e122f948a98cd280f73a6c0e091f70562002430a884514a20ca460e83ad076e30740b483ad0e161bcc03d83bb082249f41b5407b983a041c7ad8ccb065205a41d6870b05520d2c1a683bf0d8208840ff80b7017e334c69f860f0c1a2d1403d836d034a07f203dc3b10652349438686bb0e161bcc396816905520b340f08781069602dc05f807b03fb17ac2e34009856200246ea81fc844732fc56287a9189100261b082b1038247dc3388e9b24724a4c384870b20922b3400483ad18390026528811905ba0ca460e8169059a0aa4106820b017e088c1a580088ec7278c3f48a5c8c2b19c40e0836e8b97454c384862e86df47dc2e58be485630dbc4e2854105610dbe0e08a5086c319c430a8be4856315ac66242a98de61b040ff836b06de0ac415483608ddb4504512463593a218d44cf461587ca172e28f8cd28383101c18881c119550b0e149862f0b9618520e0cba1086612e414583e5065219c40e08c6105861bb42bb856f144a0e9c21b87130e1229748a9809b14211bb61f285770ade1f343d48a248aef15bc53242c3838219c419485f107ca10cc25c828b0586334c2bb809b18a2127c6654577a10e02d46288be5074e15da24fc3a70e250b0e33881c118c210cc25c828b03fb4a4c38490490fbe2b320e0c49f065217c421984b90516075c32b8407038210a407787ad0ec6489c93b9087037a072410982c30f6e3e620e0c1fd0ce248e420383290be24a4c385872d0dda0d3c0e08377045a18541498be48ddb19c491c92930e161bcc39685f1086612e41458b450e4230720fec6712472101c0fa83290be20f9421984b90516195c94987090e16412439681fd069e1bb41bb8427045a18541498bf71522342c5f941fd8ce248e4949870b0de61cb4384904903fa10cc25c828b159a166c3ed8c248fc730743318cca8aef0f942bb47dfa1b231423edca5d175a17c43908b4e8093101c92a80488faf0f543eac353060d1f4e1178a708f8f0cdc14d89688f670fa41cf85d30f650a2e65587c70cca0a2c34047d182fe0802145cc750f8e0e241459235093d1c4e208871285170a2c24fc56f14a10a2e3e887d30822421c93d80b5093e356c14547d1865e0ca457a428b8faa0a2c3e884368fab1c2c3968b45174230742f8865c893f49dc0ba81bb093d1f4e19e87610cca1f4c8f887c88fa7421c93d80b517ca147c2c987d187c62dca3e7c53315b11f362b789e28f9315bc50842eb85220bac8d847c7a3ba06123d7c34f13d506162b68cd082ef05dc0c280228ec30cbc18e8b048ebb278c52e8a07144a1d168af88628aef493c2e58500812f15dc04b46e59392266c32689c28d0b0ffc78181790ca70874102438d8c9a)) (q (ReplayFast.packedGroup 6 0x499405a84d10ac61b5c5d7458781c205ca2a8c56118d50bee36f927b0ce21304070855113a617a417d89b886db0b3411a807718e6161c839867106da159453085cb14090db642d855f174e172c66d42cd80ee0db416687468b27200485845778ac60a12166c2cd0aeb14cc3a742cda0e619c42af85750aca34c41668a548aeb33242e58b9c898b158c2af8ad486db0db408d84c507790db6338836c8aaf1844240455181c2269a18cc319164913be2738abc89a316bc5d785931975131626283be897f0c741898a7a893b13b445440779772158c03b8541055201dc93d8be6869b14e411a42a98aca157c5074077977201dc33e818680ef260415480e1069a01dc42d81fc88f70d3c1e0435d8abe2a3a03bc3ff0afa40f46988609040a0c341a081f10d02197c2a98f9d1aaa13447c885b5009e3e3c7cb8013092a18e43bc86451f021d64039807721da3d2439d8f92869b19c469882958ac6157c5f741fd8abe2f82042c295010a0d745dc4085810a0a5423d8bb903fa127433b834c88f711ec14a84bf069a13bc33e831689df40f430f44bf8cee11ea24ec561179511ee14a808517990176149805c86d303bc1b4817b0426411c0a5435987ee39dc8ac81af086219640fb87b106b20f7a239c1f70caa100c34690571b0e1dac10383df1a9245ec9074451a25200546a84295852a0214601867d04f510ae24e83e19b3e472a1dfc55f18e10ef62b28a2c86d7139c631429586d619dc14a43bb936643ac6ac841486d70a54042835f8ce217421a5c64f0ae2333217ec31306bd0a5614a80850aca0bf482d867d06950bf682d8a2c852b02142b2829506d60bf433e864e85fb0dac92982a30cfa271c92982fc86d72694151805914590a562b28085052a19f41b5429586d60eec447829513550eee1b583bb146a0384488840120e6154c1a0830d09da35521ddc36b052a24221b5c36b0ba10db62998fe686d70dac1b6894b0776158c44c43bb877626d430189c6877740f44e3897906fb17bc2ba436d8ac627621b5c3f501c20db41be8d3106c204a4095836b0f7a0e962af8c4c86fb227c1b6836f8e5e113a1b6c56319a90dae2118b5b20590d868e684bf040909b633e89a4841b15c44e340af89ce14f46314085810a2ee404280af0ac23042057c20d015e02142b28449142d02be0578671010a09ea057c085015e09b21afc6110be2498a057c0af010a083413d9279142d09b6151898e815f021436c8c20810b02bc106826d010a0d7682d82a8810b1d1c2b2834d010a03844a1434d85462602136c20d015e07f62b28059141902be10681fd0ce209b4057434b8a822962057c34b015e05ca042c5b901090d2e02c85650ac629642528a5285d706f47ed41fd841a1e8c0fe82eb20e611ca175c1fd05d648d4839854114890bae91a86d920e60384174c561129107f6174927b03fa0ad62b28a5483fb10040fe927b0db2280429c83e505690ba617482eb05cb038417242eb8aca49e452a42e98db20ba407082eb0982421c2f480b506960f94374434b92ee0bee270855685d725244a084e10c490ba693c82cd8562147a15aca4f143e09e44f942b187ca280214ec64d0a42214a13cc315074a1c4a111d159035e464c3d285790cb207dc2a086f9016215742cb850a841b083414e8279044623cc323911c84f30a74106822311c609e493d911c84470a741068223177249ec154c5651419088e15882230aca0aa461042b18aca19c493d829514a90aa62378a16853b0834136827b8ac6307a136c56320b60a12106c20d130209b4106827b053a41cc2b08890853b09b4338826d04f61014106829d132a15442ba429d93920a562ba85e90aa509ee136820d0ce209ec44d85cb111509ee13d8223132909ee20085510aea25f436b8565016a25542af8d43139d09b610686508443158c4c3420d8442238c110820d01c209b48398279881a0c7417d843b0e124114575867111e909b6070843320e619c42a985e904f208d42b2826d11b6228436b80b50abe350c49a426d8f7a147c13683e5223a0f6c465427981c219c4839831d08a214cc136890320721c4494a84e70a6e246a136c51f07ca157c46a4221841a03848398221041a2ee419984ed0cae07dc20086710aa617a42bf87350e7e1cb434d826d16d21bec1f28e4284db10443614221841a0384839820d0442088c3388c20844713b4174851f0bd20f840cd4221881a13b433885530bd215d42bf873f0d364a4c5d2420d8ac6307c4968be70f4608342f28019074e314a106c7a30af2103419984ed03ee08341ff857f0e661cfc377869b252640e45be86910cde182c175420d89da3acc27c850883ff30fc29e8c588363157c60c4185881e33b200bc00919a2005c0c29253214905c638b858b2105055e1f6921e817f10ac017c1b1233d005e63a8c1d048606140178017017e0eac1d68157020e45b46ad4157875a06141858157089226140b8897a82af055c2b88a0682af0eb40ab8171881a42fc46e870a82af2eec4c28e7706dd02fe00b8009017e211434040bf86162f942e48ba080770a4c2f7827906ba1c1405f401784da005c0c2802fa07a429200bc30b002e0f8c1de840f150a29c411185990bde1e4a00bc185007615a400b81ff0756464413d8b4a802f0f8c185843b0e161bcc3968185002e0aa454240178ad2) (ReplayFast.packedGroup 6 0x3041ad80fd0a66041c216817d01d60e6c3ec40eb86b603f406092510afa1a041ad80fd085a026c06081070a6605f429e80eb0afa10042a991af0be60f040b98b9107aa0d4c28b80632276043484e85d506110436242810c82fb119c0c789f51e4e1462086c289166103ae1ad80fd013603042998107085a15f4086817d01aa0634251835b01fa383c1e3908b01d6411c03989b3105d06360be92510d010356083834f05d6449c06a802282fb10b4083810d0802154c8d78392821b119c0c78245021a072c28c8503060d03060608587013634c40be834501360d6c07e857d07ea422c170812123260d6c07e809b0afa0b8429980c107ea422c09081ef085a3dc40ca854d1aca0744072807308be0f041ea81da82fb0634060809b06b603f42be82e102fa0bac11c417d8afa026c170835b01fa0c041e3822d024214140be82c286030d6c07e809b0afa0b84060908b047308e434042e188ce063c701853d09fa47020f7c3f5085a07dc1a791270fc20ddc51e83708397119c0c78e03039506361ad841901f9030633e8345013619c42a9835b01fa03046a1818d03de116485488d105c107be0c68553080210b48d7811f03de1f5c1bc40c18afa0c0407084d109f60302180c09b06b603f474d85331a7610048d78553085a0d443eb810b02420744233818f0b2d026e04d80e105f3157c4e040c181c20302172c42d0606175c0fb865708020f7c262861708ea154a16ac29b04590a36857918285132c6459b87bd12dd092e144828d1f4908b62168e0f0425035606a822c821b0f541e38a3c813707dc1ad80fd0afa026c08e834f224e04a40868e9b0d0215e48c98643060219ba086c34f085a07dc1fa87e1147a0ddc86d800505f2084a04dc35b01fa026c2bc812506b603f432c884522b215e438a810d232619dc172834507762142086c42d03ee006c2d9409b86b603f42be810d0fb2016416a809b13ea436c0b9d2510d02154c930837a821b0d6c07e857d09c204340afd073066a1a02086c35b01fa10b408682c102be084c0ca810b0829057e051853724fd04361ad80fd085a13841a2867d021a084c085812914b10436270817306b603f421683450cfa0fd408683c107aa0d444fa815f0242076e8428308821b13841a283f506160d6c07e81730e5227d46b281db0496042c03a810c849704a425f41db8afa1522086c35b01fa10b4827854d1aca27d416e8487049616942c7858b0b1a1dfc23081db09b2137400980b501ca15fc0948733009e01cc8228d450956409c08685c50bba16bc3a58fa122fa3e0a086cfbb1f9e04347c445afa5661de43a58f8b1ae23e12125c9f50cfa092c89d882e82e70d6c07e834502e6177c17a8d4510a113862be835b01fa4384340842d0aa641cc20083c10bee1f5c08583d50cae042427084e2882b105440d45a992ea214c4be41ef8212042c12581ee8727092c1e08e350fa903ae6e985a907aa28f2060c0eb0726030477845a98f76374a2cbce890a31138608f86aa89a313842768890898b0f541a786a4897f1bf45eb44ab916a214c462441987ea10b422242e58602352216ac107085a07dc19b829b07fa135c06d8d890c010b3619b829b07fa4ac2116c2a12359086e276892e82e710b4255811f0242454410d40fd810a01dc16680fd045a0b5433e847b24a605ca16ac6770cfa0b9416a855f08320f6c23d42d585ca158c16a44a79a860634163837a8833225441089ce85872f241bd422d859a03f403b8085045a0b0c20c859b0d9a1e242af85650ac619f433b84a71a622bac53344a799c23d1c62c422d81fa0214166822d0587146c010c0210fc108b607e8085059a19f433b856315521ef457141e3932e3d1c4d540fd81fa08b40f182c308f7158c2b2895285cb158c4b241e383c615da116c07701fa08b423d89a50ce241cc172851f0ac20f9c4a4447b9a6240f4347422d81fa41cc07041e3a07a038207ec2cd00ee021407e865103c6158c2b282fb09ee282418e84191d7648520f1c1e3045a0b0e2af8d310ac62732116cd310832166c82487090abe158c7f3862f1755078e69884c481fb0b3403b80850ce203f40f1822d058615944aa85cb12810b0e2b28944845b1064200859b03361b342b2878908f62bac51a8a29063a014a0f1c40103c6076423d819a83c724f44b386d912b907662b289e70f7a277207ece9b03b219c416680fd0abe34c44ce8f47139d03f603b81d9083219c4166859b1a62157c82486cd0e121e2407e830b03c6014c6928b7883c72bac63f40fd8ce20b3403b81d90832166c0d186c90d76157c15180851a62146c0e784011e920c34406816522de078c14480fd164d076633885530bd210041668077010a12fc69881d9069e0ddc11684a70586157c54044a78abe2aca0ecc08500ee134415185a90682129c25f81d90b5e165c1d386bd207116be54f87bd157116a604284d1010a146c0e78077097e197c2be81d91ec215242438f5d1ec63d7c31c85a90c8a1d6c3a692b307620ea454f41d9834e07642cbca790b962aaa2a8cab30ad6277a268c55f12c10b362b082cd0aa213442cb87c324f61b72268c2cd0aa213422ccd2530e51134626885978aca19f40959253149d1546166867d0ae9134607089b886db159450442fb8ac615944f242cd859a01dc1b682fb069608d42a885870da2))) (q (q (ReplayFast.packedGroup 6 0xf0c93a80d906d10ba693c82d685cb09e44d242e184f2260216cd279138d0b5e13c80e10d610b5621489f4859f09e44af42cd8af219ba161c53318e50aae3088c788543151c27a42798aca09e214cc61117990a261f183150e55091619d86d116760f3c122427984f2488408342798c9e15840839073148509968fd82d8848b0cec13241ef87c607ba085cd31021508ee002859c84730fe41b0400183ae000207ec35b01f908b62db823a844741cc083c541020d02ce824841d07e602cc37f4107820e1d3a10ec01b183d041e33e8106835b06b434e41ff881a2a4a0f8c3ab0f0107be205923a820f150408341e387560d144b54107820e076e2b08794839717bc66041c7953608bc5394107820e15041df41078a82041c2af8b9c820f041c2a0874e820f041c33881cb038e0d342a0810707ca071c4318709209234b42af88fd126a147c0d688e4820f157c08385411591071e0e392790d6e1d3a047c08f151907660f9853f0331072e27684f910c9071e2a084e280a70eac4b5402f873e014a011c1bb084e00bc01141b58656155a0d7c7670e11041e2a0810682fb0f8c0be410789c6041c237929d035711240b18222820f041c3a741958abe3322083c107010a157c33e8cc9173a31c45f083eb0a3d041e2718163020e006c94e805f82c6017a0c7c1b7031e05fc6938200832314e43944163a482058c0d785c30365058e2168195042e05d4346854b02c5017e21681f70cae49dc9469087033e101c07482a100be0f7a0c7d057036e1a0a083c55f173a138c2af81070892063c664841b05fa158c65a418f831e157c33e8c70820f041c5f0418f89c6063c5ce810708920ed40c88beb1962071c2b68cd8832306440838085089206d40d58c4d061e0f8c0be8ce10ada32da0d5c1070322021484380b5035631320dac3e317e22f040be83211605063e27183b5031e2e7c0838b6103222ddc083808507c62e9413c8aee831f138c1da818f036a071c2b48ccc838f041c0c88085076a421c05a81ab189d06d608383b517c5063e0c88107010a11240c781b5038e310c2b68c52838f0c3c1f1817d059d06d608380850322112484380b50356158462141ab85260c3c1f1839f0a021c2c39691d10981063e0c88107031e02120c8c13308521aa41e283550ca5063e1f1832917d205f45df4107889a1f64083854d036a06bc10e82ab0fa2008a0bec39f0e2505ce33e8cd482bf13b4469410589ce28da00dc01b0a82006c82d84e2820314b45cd40d58996081a059c4e90531026e326903e80a706ac38d401d866622c200dc00100360354698868e803700740009073207a11ea000c01d06b603f407080530002006c1fe809b01660d3c3a886430f720de2059c35b01fa00740708053000240f408040018cb210bc83583fd066e036c0598001038d040604d835b01fa007424181010e3e006c0e782fb03463d2c27b85650ac60ec44fd40b387fa0a6c19b80db01660b3416b8191020a008a080c67100a7038400e907306b603f4241811a803b014c00e8586818313b4496401d80a619442b1801d02023c0c0bc8d3102fa047c1ff81f500a6057c1ad80fd0afa0304150802304b6190c340415f8abe3f9c5d586a318b1040608080530ca104062b1801d02021664929817d00a6057c2868d4307b614f405a81730afe1ccc39c90490d5a43640ff8b7d12020cac2ff417389da139c48c415f8346157c3cf84ed0afe1ccc82485e70cee3382080c0530ae90076029847b0ac6040400e815f00a60db42b28a3302e6297a00ec56302fa014c00e818f06da3acc2b2840f0b0a218c5338a270e121efc3a8418f82be014c2998c7c803b05f40af805306b603f420e856514662824759858510c6289c3848427003905f62b1817c831b15ac564417d80a6026c567415f80a619dc328805302be158c2b28a6682bf057c029809b0042158c2b2834b0f7a289a0afc05308f1043686c8c528203014c04d82fa80a7014c0808d3105f104060298e9b0cfa19c404d895f020204344cd815f13a61d144be415f9e8e1b82086c1e3134d040602985330abe15944a640539d3619f40298d311e06059408083bf074a06841d3879a820334c404d81008193157c56b40539d3619f433880c9021a057c2b28053144627f40b9d2152096218a029c40f0b0a014c1f2832f13d1057e0af85651435057e2b28a2f1e8e28d2086c0c91d3619f4299855f18e2159451086a31405032674d8671013603240ec8aca81933a6c33e867101360324080853109de15fa080c55f1591032639f869b019229e453d862913b5032639f869b019214cc2a840c98b564a4a059c2a1020212d406480b2820b04143eb410b8c1207c2073c2f504b61552060c34f01ce1c8a04dc35b01fa026c060810d0216129c08680ea82171d1c2be810b020e144426b829b09060b94340410b83ee04740af810b021205cc335874282e70ff414d9111256205ca0afc1f7023a0b52086c35b01fa03040fb811d07fa026c216810d02fa057c845812082bf15f48c9815e82fb0d6c07e80c1013610b40fb811d021a05ce1fe829b085a07dc16a8109021604841918fdb000a473a086c467031e424c28c89f51d11030604d8d31018203ae07080d58aca0ba2060c0c106b603f4422835b01fa026c06080eb01aa119c0c785190a961132075c09b0a7a) (ReplayFast.packedGroup 6 0x10740838119046e0ccc27c843b0c8e0f8c5fd40c980ee03240428107009e1b1420e85630ac207d406784ed09f20c3c08e8c16819f0214362841d0ac2046493d837309f20c3c60840c9809e041c3b68790810b15840ad8cae80ef021403b82790ca102161748077912601dc2a0879e80ef15040839073123d013e2b28223044206bc18a807704721ca404280fd019221dc0ad82a306b6075c06783f9223e423c26580b5207a013c08284ed0afe1ce4356856316ce07f45e24105835e0c5408242218cfa06ba0fec32b047e40b20d7c0fd00ee021406482210f3a15940d7815b01fa0a8c2be8283052a08d4299804f03f90a560ad80fd0546013c03b8085019221dc15492790ac60a540778bc48553032407e804f00ee021447184ed0afe1cfc34d879d179909fe08382790e3d03f602789810a8203f402782a88447013c5064221809e2f32082c04f11c503f602780fd06a2260207ec04f01fa0cb44c040fd809e3fda064c321009f03241b78223009e0882046c53d0209013e03b82230846056c30e80fd03ae158415180c9083602141ad8239207a494c1fc91cd211e033c2958e570f96447c066850d0cd2132c2158789009e3aac04687071f6a15fc26e84e70eea115c7bd827f05ad088e07e80c900ee0214111856515d61e2c34d82f88447056c07e82a30afa088c141d2790d01088e0ad80fd0192106c03b80850a5619a43c5869b0f3a24220edc5330e5103f60ed80fd044319f42bb41db81fa032403b80850d5e0ef20cac1b7073103f606480fd032a076c196903d12f219f41be89c683b70654358820303b506560648077010a0d6c0b9832d032905ce358835103b503f607e831502e5087614582ea82e7157c4938351112503f616c80c900ee021407e80c900ee0214357821c81fb0cb4357888e8193158c07e80c8819f108c1fc908f239a1f2c22840c9819e032403b808502b613b42bf873f0d361ed463c40cf819e03f60ad8172819f056c15a815b01920a8c067815b122201dc04280c90f6a1c44383815b043615fa067d27919a903262b180c902b603f417e8077010a056c083827904420f8c06782230a121c4438387dd20e614fc652422382b641cc49d422182b605cc083815b20e6321a07ec0c901f9060e0ad8773122103f60ad85650ac2292a064c15b01920d444e440c982b6032419689c88193056c2044077819201dc14140c980ee032413c80fd152e08840c180770192056c11183151561088e1f183ad011e34fa110c0c900ee0b3a0c1c22100ef159403b8183141901de064818304460ab40fe807702b60c5417082e50a620bec1f187a7075a1c4469f870702b6141c04942fb862a2f32172c31500ee056c5e783e3075a1b6c69f42e180ee198c5e642ad83060b84064422383060c820cac2231349060e2b18182830f056c61041838aca061c0c180c905f6294c064827901fa056c5758a170f161a6c3d3867d1459061e1428183832a060c064827901fa061c15682e5062e14c43578c0715d6139c90043178d5e306a0c3c315030e0c5c298861106d648049344317862a31ca0c3c18705cb068c1154195830603240ca86af04f203f40d842ad84f2088e357898e832b0c541df4187862a0b920c1c0c9062a09e407e815b0306065407081871842056c3d387110e0e088c29885071935088e0ad8cce832b056c0ca418784f2056c4e4418382b6060c610827902b6198c4e44183862a03860ad8c78819f056c2b2855f14b503260c180e1044603241b78959019e01dc0ad84ed0afe1cfc34d87a7030d03262a080c884470384110c15b15a10326070818301920dbc1ae40c982b603220c3c67d1515060e070815b114a22bc57587890e0e12742bf40e18036038208dc15b023504be2b1893a81c30ab40c382ad0aca28340c1871f025e13b415680e116c20cac33e8407068221320c1c12f09da0cfc15680e100c20d2c111822103060c5a111c33f025e13b403082ad01c2088c2b2867d20e6250c26084390682101c6aa434b867e04bc15680e1052a13b403082230abe260a19fc2ad0643056c5f442ad825e20840978563063e13b42b282ad016a056c142908719a90a160ad8a54825f04bc47141838306041a097c12f050a1c7c0ad86110c3a234c18982d6850b04bc07086111e4a068c2af911d050a224a16bc33f1f350a160838183124d04be0ad892e81c30b5c36785631042418c36586ad01ee1584070815b198226fc18f84ed020e1594204812f080a0a1452542d78ac61a4c46f82d70cfa087216bc15b0ac2249435788f0843b1584483415b82b619c42b1821c850b02d4898415b8ac6056c338828482b7158c0ad82d706960d4c1a68671094a14cc190434d869a1d3a1a9c15b04f2271c1a6c2e902b7158c1a5834d02b50306060857e82b7056c237892c869b1b540ad834d08de271a1a8d09f020d056e2b1834b06a619c40ad810706a219c41a58677138e198c299823482b7158c81e867102b50d4e338874e86a3259436a88ac869b10c42bc835b0cb2041c2208472869719dc1af416b82d62422196d03d020d07fe20781fe86432b3c3318ccc862b494c16b430f87c60eac1968434860f44e490e8200860349e415142d98ac60b6217dc27912950836106894a85b30b5c13c82d905f50bf62b2895485f709e42b2894a85f31e7451642eb8622)) (q (ReplayFast.packedGroup 6 0x386000856d124102be000803b0cbe02bc34082031c29033e000856918ad02be000867718e902160008c50807715140008be50076006c042922b045219ec33a8c77063633540be8c52810b00ec04280af063610cc0678341000246ac8f440cf80020c6c2068433207a46ac30e84fb009e19a43c5869b051200041a18b3f09ca4032057c001003611bc66840858002334433e80368077000401d88e90cf6239a01dc03b00ee006c915867b0cea240418e817d127500ee00d8077045219ec487402980022b3200dc541015e2a3400d8085063600a405780cf0cea1b8c1f680e108960a24075803b14fd03ae81e856d14dd038638490450ad22bac56b40cf80023482057c54100520fb400d80850ff215a45f040858a8a0004057802880c7000407b8be48037021433f8bcd010a19fc00d8085005219d455c80630ada2aba00dc0850cfe006c0428675104231e2060c5ef0bda2e0200dc0850cfe0214014801b0ada018c4834085800200a40428ab504063482042c001005202145e882030ad22fb2042c001010a080c63a4085818203dc01480cf006e19dc2b48001010a337a067c029207a03262b480011bad03060008029121a080c057c569126101860008cd0805301845f3802900c207fc1f180c1015e1fe430886690f161a6c1448a72815f00a41f18061015e19d466a40c180520f8c03080af115a19d449d861124d21e2c34d8289118502be00089370ff22b7a030c0610cf602360008be480c319ec000802900c20234575878b0d360a24538408d80020f8c3fc8aeb0f161a6c14488c080c3000401480610ce22b82030c00107c61fe4495402980c219fc0008061011a40f4014867d126e2b7c5fa8bb301ee06d2046c0610cfe000403082030cfa32f42b38cdc810b00040da8ba880ef0004495406180520184031d03d061a0d0433281130c3a0a640b58f2880c300a4030867b18ed01860008ab5190631b44868bd1083a0c7c27283d9245d013e0008cd2806f000463a4029800200a433e8cd10cf23352014c00118ea31dc3398c78803719d448840198786085a000c01b0aca000450b8565009e19f40308029006e000400c879d0e221c1c046857e80c300042494029805209e4000894a805315942b180290002294a027c0010c9d00a633e8565006e00a4027806100020064208844f0e7e1a6c3ce850f12810186014800120e603aa027c001223900a62a08028806f15940008284805300042714019945a000600c802900ee000413d401980ee01840278037015e0064208802900ee0004276857f0e7e1a6c2c8850f15cd013e01b80af003210440608085005201dc000815b05461c7c83987bd009e158c5ff404f8cd6013c0ad807705461d040bd812100c6022c14d842d04b613b4184857f0c161a1c3994019805201dc000815b11ea0064057c0c103b6030406780e1010a00a403b800102b60a8c02787bd015e40f406484ed211e2dac05a82e7160d0386042802900ee00040ad82a3009e23b411c80c90e521ef447540cf805201dc00081868183033c0608411006e113c39f869b0a1e01dc2c8802900022dc401480770002056c15190730ac62c4a067c0370182056c03b80290002006600c83b11629030603b800100520214027842d006e056c15181d7015e0fe481e91cd09da423c3e580b52252084c0789027025a01f41958ae6815f01dc0008029180502162b18085005201dc0008c1f01c2076a042c02900ee00040d84037805201dc00088f2805300a4219815b0afa1a040ad8077054649e401b40638212454201bc077005200dc3ce85630e221c1c0608029006e01dc3ce87110e0e15fc1d683e31a7e056c15190730f3a1c2c379872d0c46057c39090f6806f00dc03b8029075a056c00c812e806f00a403b83ad02b60a8c83980370afe1cfc34d83b706660ca446d406182b60c0201bc15b043500a62b180af00c6056c03b82a309da15fc3999049005219f401b85990472043456740378afe1cdc35d8063010a01dc43b91cd02ca0d945904029815e13b42bf8733019e018c1fc808500ee00040ad82a3009e032433e8061006e00a4077406180c619f4027815b00ee0a8c06484ed062a02140008729207a0184077ca8724ba29cc0e380d5875e3dba014d04520920fcc2f3926901e2067430591510e02022c01480d4819f018c33e870e815f158c03183150cfa24b2031c0630cbe046a031c0af00c60efc08c81db010a01dc43b8c3080c7033c0578c7700ee056c151804f080e46bc276857f0e6e1aec0cd85f306ae018c12e8b2524861ae2070c40702b601dc15186570a3607d42be908724ee066c264857b0a25033e63b807703ae013c2138001251a065c93b40af815e0b0c1df40af810a056c03b82a310ee02bc61a927911ed02be03b815b054600041df80af01de243c83988cd009222dc1a283251fbd02be1df8077010a056c151890901b202bc55b87f502ca29ac1d7853d155a139c04190d10afd02be03b80af00c102162b1808501c213b40ad8077054619f481e908f176e02d41738b56810b060c03b815b05460c5406c9087190d01de04280770ca103261fc85a280ef01dc08c8085076602140648077023205cc839855b0866221a064c26d010b0214196804f020e11043c64085865a01dc064827f010a3d1c2b0855f188a080c61785631896) (ReplayFast.packedGroup 6 0x69c02e91cb0022423c892806f07c208a408380b700fa3a3a008c04300f61ca4017822907f216b4179801100ba06a4042804f020e19341d4807d1d9d017603d822900ed0046021807b0e5200bc8c9915900da042417889f500220742021c12322b208a4021838901c640f48e580f100f602a40b9827900ba0da2054c22901c640f401d822902464564027832b0246472c021915904520e2407884810119010e09191cb211e02a48e6804307f2048400882f12459038e09191cb211e02a48e6804300f60fe46db80e302420a6c00840e384520fe48e58db7211e48140718076824701ec394802f07f2070c74581c3211e06f425d863f0eca06f40e1863f0452423c25d81230cfa0dca091c07b0386059c0de863f04523aa427d8f151f8a048c03b416780f61ca401781bd038618fc1c282290a46059c95b84bb22860dcc30281c99f4e3aa40ef8f3a82cf0fe4134820480f701ec0b381c92395059e84780c501a211fc9298229036607248c991cd02b2059c0e88073076e05142d643b78012054419c861d07120dcc3028fff016e02120e4d08f026e16b203dc3f9040a0fe406880c5095a01ea008c42303923dc410b80112399072621183f90a9e07248e640e3884612ec748857901c50ed6869861d0712407a071c0e3225a046427d90d30c3a0e247e343b3810a06a41d180ee844708fc0d18222874b3d447dd851d05f90e4e10d8329046108f611e82410c5618cc81b42e98ae20ba21c6c24d09a5000600091b2871300048d541a58002069205bc001016d078600081e0802f000400b4009800200221c2c00107110a1e000828686fb000462d4379800237fa1b9c001242d0dc60008c6086df00043a9436d8002258a1b5c00112f50da600088e686cb00045b24361800226121afc00117e90d760008cbc86af00045314355800232aa1a9c00119ad0d460008bc2869b0004512434b80022ff21a3c00118910cfe0008c32865b000462f4327800232ca190c00115a50c6e00089ca862f000463d431580022fb2187c00119b90c060008bac85fb000466542fb8002327a17cc00119710bb60008c8085d7000467142e98002278a173c00115890b960008aa685c3000454c42d980022ad216bc00113510b3e0008c6c858700045b942b78002305215ac00113250ab60008c228553000461242a38002301214ac00118510a260008c2a850b00044cf42838002275a13fc00112a109ee00089d484f3000446b426d80022dea12ec0011765096e0008a84848700045c3423f800225c211bc001169d08ce0008b108463000457a4223800229c2110c001163d086e0008b2883ff000451841fd800229920f7c0011431078e0008a5683b700045aa41c780022d2a0ddc001167d06e600088c0836b000444b41b1800224da0d7c00117b906b60008a10835700045e841a9800227120cfc00115bd065e0008ca283230004642418f80022b820c3c001197d060e0008ce682e7000449c416b80022ed200fc3ef003d058e79b8f39091e3cd20afc57322b6341c12a415ba5360ea447b412f9ade0dea096c0010d7d04762a281050a8a046e00090a4821b0004528410780022d12082c0010485038601787290372038494140f580023854668405f8002017c5d940f380023762043c001010d02fe0008b87222e2432055c001192d014e91e8f20808b0644017d05b0035008e40086071179006e2a28001183a008c00d802f0842080c022805316760c2c059908f239a02d40b280ab019e17bc37540ab800202aa059c00100bf15a45d44053800200bc00d83f9008a4a4401186770cfa24dc5a98c5f19ce0d241d0805324e2058c56f40458036434c0174023803600bc1fc90d32522011402f80b300460004117865f1bfe02f63028f788167000410180ab8ad22d2a02fc00121a62e82022c02f0406006c1fc90d3008a4a4433e80530047423c92080cd0045014e0008bb316a608bc65e84e51eea151c27f4045800224c433e8569126d00be0228037005e000400d804902c602ac2b4854115a501260008df8808b006c2138037005e197c02480770d0202fc0dd84cb207a011405f81bb0996063c100921d00a50116207803b10ca1c24824804504160f748984049800237e4017404580023852017c00119a200dc082801b008a041c02f8049000202cc086800101660f8c017884716f60c9c432904d0e121c2c07a80f32092411439685e70e3a49a40d4864b0c9218341198547000202f46248c3d09d63dd484384cf098102f605e85f1056d041e0008045006e041400d84410166041c086caa7066605f2083c037008a02aa059c00111560e3447f4045820a00dc1f1801b033e011402480b3020e014e0008a85068a014c5384107882206b2059c00111ae078c46040458002006c0cf8105006e0e1483984fb00ee2b3414d81f5084e20a41a382a705ba0114000841107c60ccc826912d087603cc7ba886f168a1c241d582310dfe1c6c69f85e1035202ca022c24d008a05fc3fa410580c219c402740ab80020f8c0178c5080371514000801b01de02ac03b40fd800202aa077c001183903ae8dd821701c30f0c6db401b8a8a000400d8be4815f0004662403b80022e8200dc03b0cbe006c05784330d0210340d58e77232603c4070831b010a15a40f787090dde352430582ed0ada0004659909f172d)))) (q (q (q (ReplayFast.packedGroup 6 0x14ec2c18003008211b483990f503560284910819323ce01ac8ca820f216a07541ce81630379000e00685830006083c91081ab066e14ec8f3800501b6052c01f8471248a162c8cd837f022e1ffc0c990b504160e7410f400d8b06000c19b91990a8614ec00280db029600fc07692452335001623691fb0019000e0d585730006051409f84f109e6456c10a821921760f3c0e5842904ca461c29789f48007000c002853b004a16ec00780c701fe072c8ad40258a8611aa007c5730a76000c0fb858f0b1a12dc0128297250e003c231850b000e1572012c5bb000a15cc0d5802501a6072c10b853513e9009629d80030a8611b2001c0050ae6083c9108337054e046425c80db03be052c07f8103004a16942c58e510bf61194230846906fe432c0e5829704aa025c10b81c9025e36441ce804d00063cb4369802b1d0d009633a8024806b145c01a402581b615cc0ef814b020600140fb820f24420cdc153861d0a6a14ec2a1800708e242cc007802500960dec11281c9057e116c285863d0b4236441ce821f059608441ef421f9e5a3ce42298e8d1e5e058c10f4225a27601361ce8f2d1e721cc402686211e8101362d390b70e9a188489a848f1e8500162b981f7000a0b1c15e82c50b7e013478981df029603fc0818447064608447ed881c841f06ac910853b138215ac4a5420b82961ffc6c84203801642cc0d8813b22b60b5410a41df8276466410a41d18c3644dc4c541cb878645c20e1c59f073506c60d8875f0b8220c20dec9f10ae22cd20dcccaf0c222f620d5c545035506d66a2913b0f8a479c24241b18ebe06c424b84891db506c676a8491204906ae00b86d1001204820cdc29905562f4a0bfc447237505f61f3870282e7416c02c838482d70e4c19783250485043e087824302cf0c741b2412b87460a22092c2c302d60dac180887704d9048e00480870022048603d810c821f0c4c19481aa81cf26cc08340e389be0d5206ac6750155033e0558675021e02ac04d861101ce038c0ce80cf0cf603544cc853513621dbc20b40d58242035408780ab01361844206831d20da048c21b86870e11048e06a80ab01ce0e9c61f853b0ad230e2090c0d501ce04841d383b116310486055922101aa043c04d80e7063a047c50e867b147e1c4c29a8a3a823f15ac055853b1925043e055810f244229042b5853b1939043e055867b021e29042b88ca4821f043c055809b171e0a4c0738c4101aa103418e927900b2329460785ef0f65043e0558c910cf615b465240e781aa326c055842922b603c404d831d0c820ee428f40e381aa038c0558573042a040c10b84291936039c3428535180e30dc0be8c9481cf02ac29d836681c702ac04d831d01ab02ac33f8c62819f151405540bd8c3a024c7cd40b784b215cc152817f0b79026e912809b0a762f82059ca0b24422d7204dc5690cf648945f3401d803a026c33d8ba2813703f412e800904f1021e0048680803b1994219865f0ae228041ff801d0136416c02c838501661a04912852916b22d8c0d3808681670fa428f408796b22d8c326808681370ffc1f4865f0cca10cc11a851f0d0215cc294809b0fe204946db401d8ae228041f48433003a2a0c82d89570a3e29dc05988a3066615b481f8a7d0c9a047c53c842721860d145348f0b00fa0ec475f40b387fe0c442b68a7c803b15c450083ff003a02cc3c783110ada2bb2059c3e90a3e0ffc20887092092082c2b6819d0166429c82d8311172a1da41c240b386222d7a00ec3e90a3e15c45008665086608d4017801d1fea1c2482490451a1616a40598972813710cc186809b16b10076197801c816713347fa40878a424932013c67d011a0cd405b81070076009c07e8061010e0ad42b881ef04060482043c02700c203f4059822f1ede0e8419a80bd0236021c06a8284810f080c04380ce817b0dcc05e40d58022110c210827b070a0ad41b685ef211e1f2c05a865d0cee1b9c1419049208a433c20e92690ad2182c18d80e3223e039a043c339005e04ac8e68175021e18fa02dc0110219009e19a83390166048c07e802705c2021c06a402783ae0ce4059913b0886108402d8167004d016e8e582f503a9009e0eb927f03aa07dc17a82ef00b6009a091c1d70246059e29b80a32275048e10481d70e52068c00981d522760bdc05182c100d2121c25884af095245d40e68281074a189c7aa4121852a15a4156410181ce0c2205bc0b70119038e184820f073102de19c807681670cd405b80e308864a4408081210bde0de492e80b28243048433e825c8243495c0908f1b243a44e433e829506e60d5c92e80b9061e05bc7748ee7051e3a1a090c2310bde048a080c335016e495c221921d1e36072409081010247066c41941219d523e9c1478fcc8203197c9488f1b24ae040411288688203495c6dd92911e364874002824905de009c2b881f304fd038e19a80b724ae0ce407182790bde06c41fd819a81c702dc19c81b9066a3c6c90e9257000a089412482ef1b76110c0e4802703e606d205bc339015303f403b407b8ae20182037cf331d3e0b047ac405d8b163972021c1010be2072a008c239002201ec394804300ba0674114829d0109004603d8729005e010c02e8d650022108c1148d750af2013a02ec07b0e5200bc114806f00ba06a2037c0430452021202ec07b0e52) (ReplayFast.packedGroup 6 0xd047cc4033806602ca091c569023f15c40f1411d83c2059a08bc00d0151043e02c80a882170cf40018342820b0cbc194831d15c901fe03f809080b708f4120805b0482189c316901681db019c823915d0399039e00480a881cb0dbc7a540e3a132460c18140d586560cc411840cfa09e085c48b80cf04d2207a067cd6513ea039205ec79906ed020e04180908093032402482d681670a141cf82b481130a8c1768089032102c625981b1012102ae22a809081471844935885706261e1c3788784812b46e48ff404d9e1a01347a44091815619fc63180d5193602c407680910156028c59680950866033c51b8045207a02f43e0810b060e0d145c48727180d024655e811f146e02ac04a8045165a26b429a80908147039c0518b2d012a02ac022838501662aec048852f191619ec2b48c8e8147025405580a3122615b407140a3965a0cbc04a80ab0866039c0228385014601f474e80f3868611dc1a240ed812a245205ed03d066602543328433068202f2067c5711931025608f80ab0a8a26b4055867b015614d451b9221019e2af464c8b89012a218a073ca370ade3222048c09101da19ec073409187620fa43f482fb012215c451b40ed876232840cb87e9012228fa073c00905f6198c1434091876210cc04880e70469024691083b1012203b41f287e90cf63282076c67b171902460eb820907d21d240488c3681cf10742cd90490e120e0c071841d0b36412438485b081c719ec48c40db82b622da069c3a917f1032606483b1075e0a8a064c21b075a08ca000c00104fe0ad40b7831a818f436404240b3816215b464c40b18cf602aa04fd2210089024655e800707d2103c2b88091135a02542c4886308760b8c059830b013e2db433a801d171d027e91081fb14290256384870b20921cb437992150ada28ec646922124ea2e2c02c81650bde302c0f88b30812310cc11a89ad081e001c1f492150cc64124384843b06160ccc467908903f623ba040d2250019014e33b805300ee0204869811300c60e242fa4081820e0244064805300ee33ac19a80951cee415c0db92850a9a19b41c48d19240a020403283e1013e12c42578fc709aa44b2040ceab03b20204055409599d60cd401381070122014c2ac8359071218747c5825301090246054805381a6014c04880990006410c1e783cd07ee02540a1813d09ea46b40bb409581a60254001805320860f3421280090d3202641fb923108e2120c1c4861d0c62024412f8eaf0192031c0a781170162036c1da8ffb201a09c408340db89aa038c0868571032d031e063817681a7000c0298eaf090618c408389b3000649bc076814901b60a82029c0d300a60fdc933863100061cf407340ed8006054c0a880c70ffd034e1318009079e000c1fb82d101b60b4c15992670c620984076405384c610941e783f724ce18c40018091012a026412f805301b6050c06980eda1d6041a069d0ad049a3944120823d01c602f2064c2450089030e08380ef045e00ea05fc3e907e2090a036d15900da464a031c0630051029e05c82ae814303cc05f4097801201da000c00101dd024e1d7806f80fa01ba047c16901723cc417f8eee811321dc19f406b89e2145c26d405f8346069c551405ba026188c80a405780ae2bdc5a040578bde17b457640559ef23e6413e8fa680a303f4077404d88ba372201fc333026100ce1d383ad069500961a6856f068d00360828571021a003408280591a620322006c033007e0034087810500120094026857100be280414583730c0a0142026c033006e015408285ef009a00cc012803f001a043c035805b0ad215b41568057056d016e1d6805b0ad215b418a81af00af04e410e4055820a17bc0268033004a00fc006810f05ae0d8415a9287081a0a4c3d98284809b009401980090f4a1a02012c10500aa00cc01f800d021e013408e8057004a01ae2f78571035a07bc1d6805b881a0a4c13a850080af15c413f404d820a01542f7804d024600cc01f800d021e0024224927522b209bc4fa82cd02e2014202ac04d02460034082800900aa129402f40558ae22802028c0171f310136004800d0c0a0dcc00b8033007e043c7cc4049856a0eac11f403f8066211404340338cee048a016c57100b500ae4f9856b168500962b881fe8007000c006c009001a40f4090400f8a6602ba006c0490209000e33a8337004a0034001802b0371000e0128573001e003400181ab066e13c47f685350a760b242a18093040606d48ca81d4805719ec015861101350096007800d041e0cdc19d86750336023c37183b1004900ae2b68cd4804b150c29a80930db6020c0d187550b35003e006800f0cea026c3088b48801f0cec19b800d041e488418586750cf62c94371808f0a6a1b6c2cd90490e1210ec1f383e913f5003633a83370c3a000c15381191f6a36fc0078fa9001a3f1c0a3813f09e63aac78b921900a23efc24680251f1649641c78391047644ec015400d9f5236fc19b82a7023200347558497004a3e2c3e29259071e0e447df823b2276015c015c89d1ef5009601682a700aa09dc044889d0d3e3dec84882c705923bd40938fd2801b04640a0813b0019003e00183370c3a3ed410782a71eaa3ea408c81dd1d56051c0a0813b1f8e003677a8f17006612f405380c30d4e1c647be8fce800b12a48db40038a86)) (q (ReplayFast.packedGroup 6 0x4400e815b22760b1c7c7402380ae0044021806d00ee092c45b8023010211dc18e88b281030c3489187f0804700440368057008601e406e928d004501b6021807900ae004406b913922762c94040805701ae0412021c057070a01b406b808101360474021409b81ae44e406880110a4e039474f8083a27604ec069406d870a004403b806500da184c74f929b01a501b603b806500220c3437a802280af0044843808300da10fc032802300ae10fc04190870022022e1a2859280af01b421f808300ca421c1c2801102ae0d143028e9d1f3201f402b406d8106421c1c28011019201dc0ab868100c2464c03680f10ad2022c250843f021202ca045c1c7062e0c9c03e84e50261020e0068003210e0e149108573040a08043d583070786040c07f8255011600f4025815309e61814113809b1d3a3e4404180aa8137488400880810136041418c40e5826a08648dd81eb0879008e127830b060e181401140df8ae603aa067c57301be132c261852702b206fc34a80ce81572bb40558af0810f430428a814880cf135472b80b1068a0a32032c06500ce05344dd820080cb15cc8dd821700ca0f0c745405980ee05140d44043802200da00ed221117900260b4810c8007002429d804301ca021c63980e5008607640018ac903b615a456d40038012040407d9147026e1a1402c840f02e60394021808700060c2c08581410cea00746928709209241140b385e721b249a40ce860b0e0231542b48c5c82cf0b6c672401d803a2ec207dc0e50086306c07d840f02e60c2c0b683ad07021c3435d81e902e6039402180090a86076c041856916a104060728043020215ac661410181ca010c52740fb81ca010c66140e58a6a0022060cea102ee3a9a035c0c100d6064c0bb8eca81834064764819b203901ae763815f203501767b481931ecd010e28d817300060c2c02e806b0282077c07281010182010c90a801d20920f9407d4101820200242a1853b000601ac0a080e50c0a05cc02e81a30a3607640b381d71ea6167c86d81c882cf05cc0eb81d91e0621cc0bc8f53038a05ba080c0090a86000c035814101ca18140b9805d0346146c0eb81d90202070c7a9410181ca077c035814100ba146c0b980030182010c90a801d20921c2439240e580d6016402e817300060c2c072921502ce0402072c06b0282021c63b8571145901ae185817300ba0024001808703b601ac0a5853b01c9052e90a83e90203412407dc7091d85039600480030616021c0b9805d03b601ac2b4808718e101ae63b913d242a061482483ad0e122dd433a87251859017602e81d903b62b3a02ec1e303b227840f6805d0ada039202ec1e10012146c0b981d900060c2c27880d924ea19d402e8a9d15120eb42e48569152a2b2435a8a75060e03ec0a5405d8006076453f830b02e60024001865f03c244f424f927501b2040402e806a820307640f3405d8006197c02e800906220f1c1e1867524ea05cc0ec830b031605ec8548a9715460eb42e48a8d0d6a04020f6c14103c607bc0f681d913c107b60ec81ec83df076456741ed9a62079e2b48ac883c700240ec867b053d077e33a800882e700242a281e303ce103c0d881730cce1e2c34d830b1a4a07b20b9c1ad041a002429d853503b219d40ef8173062249d41e283c3002a44bc1cb86e483db000c4bc41e783b2257a0f1c087134907860ec80871561077e0048545070905be7548fb302de3ef20edc67b001107660408087021503060438003018231da0b3c3e70561058e0b381d91f62058c7dd41d982ee05c47d641d5821a15c4338806082d305a402841d180fe079a0bec19f03420cb2099c051004a01ea044d0d306a1009608c81bd0cfa19c4299823501120ccc1b8817d01720494839813310ee00920dec0af0ad604320dcc07709fa04b47d141679f723ebc0b38fc2836b19fc0d441b1939219d40d441ad8cf606a2061c0c31ed900ce019833f07460a8a0bacfa11f4605d474f40d38272034c58b83a31611034e89b80d2805f00bc39441ab86620ccc10d41a5866600dc02980d482af0cc41998b24826707f42b78186823f06940ed877d0441002e005847081cb00242b4853b194d00c6149861124d21e0c3bb872d08360fc40ab88110ee21a2c3308569006218ec11640878cfe0022027c127009d0086373904524d6005e2b68182801300240308569002e008429981228043021c00bc017001200842a0905b023d00860998021001a0df40e780e4826719dc01380170042003400481231a62150409981830ae207f2099c37d026620cc196819f082609ea099c22b05d10086006801702660084091c009061e15b41939253024500862a08020826700240998120823f047c1874133802e0024001830b1a621ebc099830f062e071c18d80bf07620c5c190818506a5069e17e8185005104ce0998684810f049c04340918bb602420cdc4990121065e27580908327125c0484177892a02420bac491012105c6247809082df12340484167891602420b1c4890121057e24d809081c742bc071414f869e0dda0a4c18b02bd028608c80a0816f05d405b41478d6e087201ac1ed0069026e04d800c80370d6c00d4145823201120a0c67b01cd04fe04082f2827b0ec409dc3ad074e2c1a09cc61b03a225b2097c59f20b1049e33a85330ce203d2059c3730c0a) (ReplayFast.packedGroup 6 0x497400d40198002025c3d0400d83520064006903d2482416c00f816b000201dc00182470185003600080770006009404b80270c0a016c1b98019003e05ac006830700aa041a006c00100ee0ffc698818124ca151c00691fb0045009e00c8001244201da012c019000201dc0018097004a1f1c368840301ae09ac32a8e510b2a0e32012c01f000201dc001809706e61814083816b2026024404c8ec5051e4012011c00100ee000c8098ec50336401a00fc019000201dc929838507f2499c33b809700a618141b9861d07123f4a00ec10d0002025c03d4019803206a200dc00100ee000c11b83010e4e0aa200bc0090002025c0cf827b02fa060c115835e80230024014400f8006010402140098046000600081a9001219f409081a50012046400b80110cee2cec210811300c618741c48f288013002400e811900021a0433281b1005e0482004c1190002002400787290352006c00cc10d0ad61504057400f800206a408c8045021a15ac007400981ce03ba000c119005a000439480090cc60142004c0010412006408c8009009a1a02004c01902320004104802d0e52009c93b810d009a002401c86c70d8215bc00f82cf20e6090a000c019006e006407e811900660004340804d01ea14f42d8870d0d7601fc0cb81d1057600fa000c0270092000493b80fd0049012607e8019006616c438686bb004e49dc0868009031a14f4024403383ae00cc1d6800105c1009e00c802701fa032201cd2151a160642013c019004e1aec3868038804f05940f48119005a1ca40b281d7004e01f411181e4809301fc0f44027802a075407e81d700a2043400c8119005a1ca43408025000204bc013907301420bfc02482d9014e096a024c051021a198c0d1824301723baa013c02d01fa075c00c868102320094000812f00a204343948095004e198c0d182cf01763baa013c56f05cd006633b802700a204640168729003219f402440198032046a024c183033e21dc000832c804f03f400c8009021a0464016872903ae08240d186770cfa01240278027104215c40c1404980b20122027cf49025e3cc2024c019023200b4394810d0cee19f42b881831e8e0cb200cc0fd023200b439481d70022005c027837d039e00647a4833106560c7c33b8125023e01240444019805a004402781190e5201441728877003100e62d88036805b00b407e80010072007400a8024807300b400081d701fa0044099810c805b00a401c81d70232049c032867d083e013c0868067004e15c401640678412046416e80f70c3a0e2408a406581fa046406485370371016620f830b088a0fdc06a404f802e20b201cc04f01fa075c20e8821010a031c04683b301de06841a486c70d92412479286f70e12182c1c582e304a200dc013867d084200e2012c1d7021a0094028403980c20c14148803880933d1c09540178cfe009c16e8011009240f433b805909ca19f40088017033e17f40c740178cfa208400b405985ce061c41081ae809b075403b81ab00ee03f40a281a9024e1ca43388037009a067c17083e9075a049c0d3404d8cc6052c14a4049800605540134043808e054a01ec3b1046100360a182068003000400a81d480030034000402d81520a5403b844507ee0974195808e800300f433e802d01520a5403b8011000206d40048093106500b6016803d8002003403b86810152005402481ad020e002403740018a820054021803d001a02a40528001015201247994043885206dc1099287001a01dc054814503aa06dc021800d0e5201dc0d281b7032a099c17a8f931e921474009404380ee069468c83890c3a48140cc81f30a8e04b427e83990eae403201ec011037900760938680803319dc0c74015803200540878015001a004400a807702ae006481e801d0192381a00ec059002b006400e80450032007481e8065007a1f2c102843d019a09541e680150252160c05e8043237601c4058404380ea02c200ac019007a007421e87cb040a033412b80432376044429d8014808714ec894403d80320074032903d0ae60f0c1e383cb04323a4410b803d0996033c90281bf02ba131c03c80e3016100f62c183ff003208041e18573042e05640438219078e0074032903d002214d4033401d800613c406c8311028e112493a81530786182401e825480330074021809f0ae6038405b8201087a034406281b30031010e00e81450047003403b401d8046045c0118f0302f2062400e80030b9a111c0bf80ed0b06054200ec0231e0605e42ec83ff040a0e14008806500f2010c23b84bb019600748dd80f124de01b47c78e9d03ba0132036c15700da3a7c7c1827311660c7445b401d88ee0194008826900e600740ab806d1e1e3e0c16f88b304e63a7a036d29b01b500760328e9d01060072021c07900463c0c0c485d907fe081400881f50102037c07488d91b4a02b42924023870a008c021806d0107150c03f4079802203ca036c11900ca00440ab8e9d00da184c1a2406d9d3e015e09e80d28087004401181570232015c1c280c91f1e010c03e8e9f03a6100c09f810a80870e1400880c9004604648bf81ba8047015c1c280230086003406b913901a2000c008809b0a4e01e40418f8e8087008c02b801100860374946808a808701dc032802300ae0e14293801d0c6e037c89186a104320f4c894843c803b))) (q (q (ReplayFast.packedGroup 4 0x5c018802f233200848f3802313ea073c2369245002a002400e803506f600460088174806300bc010804723f611c42c78161000e005c0199165004a00c2019c1f70063008c0e74027804e4592017d21902c500a6014805d0336057c7b2402d8036003c238400ba16611f42c5800a80533a5474981771d2d000612a8000804f160400040258ae60002011c5450001008629d8000803f007c0108edf02ee3b8a010c19b032640ca00fd02b1dae057c814401da5ae136a00dc583000100662a18000802f14d4000401180ae04e2006c6750001002633f80018002025c0308009000201dc2b892210219002600e800100ee0034001800908422cea006c019006d002600c80370002025c004835f0ae200440864009807600340eb8001012e004433b810d07de00242b880170306107c051400980760c4c004800100ee000c04b819f031e17bc3088f990c323e6a008c08d000201dc00183f9245a025c929837300760c4c33b801100360d741a38187038200c200dc011000201dc04b925306e600ec33b8021003634c42b3812280370c4c1498001012e423c05a82b90ee20fac14a4019803210cc00680090002025c093801b04ba096c18080bf007a1fa200dc009005200640008097024e075400680771312068c175856d05f215a406c83531a86) (ReplayFast.packedGroup 3 0x49142c7800123da4592000d19b00020f0c88d82050149004e0078019004a10a400a8216801f008c0048003002e08d400c800b002a004c007851d1f423ee47dd838702be3a8c020809d00d20e6402f899a801f3d347a881711e9d000e0018019004200340079245005a1dfc02d401d803a008c87480190042479c00b81f7039e0f241eb83751b0235846cd83631b4d00760fc83d107ae07dc00b8023003a07340398394803b0f441eb83968017005c01080190015005600b8023002a0084017919923ce44ec01540158042001c017801d006207d42f180150402167c238858f02c2009a018d1e7006a03e41ff814e803b)) (q (ReplayFast.packedGroup 2 0x3a92000c01b001a008c00b800f00260094001800113ea085410b842d1a3100060108023002e006400e800f0002004c0128003000e002c8f3800908e24914236837b002a1dfc0088e910e2a072c1a0805a8023027400840158b1e00942639165122e0584285842d240a0852000c025000e479c025868908e2) (ReplayFast.packedGroup 1 0x1b0002006400280b1243200a40018019002e00040028023036219940588797003e0e6437240058002006400b800502c5000e03581dd0182))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27509 : (runProg 6 (evenMask 217) (s27509,get4 s27509 0) p27509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h39 h46 h56 h80 h84 h103 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s27509 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4260 u84 84),(R Z7635 u92 92),(R u1 Z3 1)⟩,⟨(R (R Z719 u80 80) u110 110),(R (R Z5094 u39 39) u103 103),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1533 93),Z5597,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2782 u120 120),(R Z6452 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z160,Z4687,Z160,Z160⟩,⟨Z1002,Z5215,Z1002,Z1002⟩,⟨(R Z1814 u103 103),Z5738,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z6692 u122 122),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨Z329,Z4847,Z329,Z329⟩,⟨Z1193,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1193,Z1193⟩,⟨(R u109 Z2110 109),Z5992,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3591,Z6951,Z3591,Z3591⟩⟩,⟨⟨Z497,(R (R Z4971 u39 39) u103 103),Z497,Z497⟩,⟨Z1360,Z5455,Z1360,Z1360⟩,⟨(R u128 (R u108 Z2467 108) 128),(R (R Z6234 u16 16) u80 80),(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,⟨Z3881,(R (R Z7411 u16 16) u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4314,(R (R Z7718 u92 92) u116 116),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5131,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u56 Z2841 56),(R Z6498 u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z191 u84 84),Z4767,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1082 93),Z5249,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1846 108),Z5777,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z3357,(R (R Z6783 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z359,Z4871,Z359,Z359⟩,⟨Z1212,(R Z5361 u84 84),Z1212,Z1212⟩,⟨(R (R (R Z2212 u41 41) u44 44) u47 47),(R (R Z6042 u16 16) u80 80),(R (R (R Z2212 u41 41) u44 44) u47 47),(R (R (R Z2212 u41 41) u44 44) u47 47)⟩,⟨Z3644,Z7086,Z3644,Z3644⟩⟩,⟨⟨Z518,Z5000,Z518,Z518⟩,⟨Z1415,(R (R Z5483 u39 39) u103 103),Z1415,Z1415⟩,⟨(R u113 Z2519 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z4004,(R (R (R Z7435 u16 16) u80 80) u92 92),Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4483 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,Z5156,Z927,Z927⟩,⟨(R u128 Z1641 128),Z5671,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2964,Z6552,Z2964,Z2964⟩⟩,⟨⟨Z267,(R Z4794 u84 84),Z267,Z267⟩,⟨Z1128,Z5278,Z1128,Z1128⟩,⟨Z1951,Z5816,Z1951,Z1951⟩,⟨Z3452,Z6821,Z3452,Z3452⟩⟩,⟨⟨Z391,Z4906,Z391,Z391⟩,⟨(R Z1251 u120 120),(R Z5388 u84 84),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6102,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3765,Z7261,Z3765,Z3765⟩⟩,⟨⟨Z554,(R (R Z5029 u39 39) u103 103),Z554,Z554⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5525,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2575,(R (R Z6336 u16 16) u80 80),Z2575,Z2575⟩,⟨Z4120,(R (R (R Z7459 u16 16) u80 80) u123 123),Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4615,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z984 u84 84),Z5182,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1750,Z5701,Z1750,Z1750⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6606 u116 116),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z292,Z4817,Z292,Z292⟩,⟨Z1155,Z5306,Z1155,Z1155⟩,⟨(R u56 Z2044 56),Z5852,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3505,(R Z6869 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z447 65),Z4930,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1316,(R (R Z5423 u39 39) u103 103),Z1316,Z1316⟩,⟨(R u46 (R u45 Z2331 45) 46),(R (R Z6174 u16 16) u80 80),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨Z3848,(R Z7340 u122 122),Z3848,Z3848⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z5065 u39 39) u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1500,(R (R Z5559 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u49 Z2694 49),Z6402,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z4188,(R Z7501 u92 92),Z4188,Z4188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4274 u84 84),(R Z7661 u116 116),(R u1 Z18 1)⟩,⟨Z724,Z5100,Z724,Z724⟩,⟨Z1553,Z5610,Z1553,Z1553⟩,⟨(R Z2786 u120 120),Z6460,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z164,Z4733,Z164,Z164⟩,⟨Z1006,Z5221,Z1006,Z1006⟩,⟨Z1819,(R (R Z5753 u39 39) u103 103),Z1819,Z1819⟩,⟨Z3320,(R (R Z6733 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z340,(R (R Z4851 u39 39) u103 103),Z340,Z340⟩,⟨Z1200,(R Z5341 u84 84),Z1200,Z1200⟩,⟨(R u109 Z2122 109),Z6000,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3614,Z7056,Z3614,Z3614⟩⟩,⟨⟨Z502,Z4979,Z502,Z502⟩,⟨Z1380,(R (R Z5465 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u49 Z2505 49),Z6254,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3885,(R (R (R Z7417 u16 16) u80 80) u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4340 u39 39) u103 103),(R Z7746 u123 123),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5137,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),Z5645,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u56 Z2847 56),(R (R Z6510 u92 92) u116 116),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4776 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1101,Z5256,Z1101,Z1101⟩,⟨(R u108 Z1853 108),(R (R Z5790 u39 39) u103 103),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3382,(R (R Z6788 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z369,(R (R Z4877 u39 39) u103 103),Z369,Z369⟩,⟨(R u56 Z1216 56),(R Z5368 u84 84),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u108 Z2222 108),Z6056,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3656,Z7114,Z3656,Z3656⟩⟩,⟨⟨Z525,Z5007,Z525,Z525⟩,⟨Z1421,Z5489,Z1421,Z1421⟩,⟨(R u49 Z2524 49),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z4020 u39 39) u103 103),(R (R (R Z7440 u16 16) u80 80) u92 92),(R (R Z4020 u39 39) u103 103),(R (R Z4020 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4507,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z931 u84 84),Z5163,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5675,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z3011,(R Z6560 u122 122),Z3011,Z3011⟩⟩,⟨⟨Z277,Z4800,Z277,Z277⟩,⟨Z1134,(R (R Z5285 u39 39) u103 103),Z1134,Z1134⟩,⟨Z1960,(R (R Z5822 u39 39) u103 103),Z1960,Z1960⟩,⟨Z3463,(R Z6831 u92 92),Z3463,Z3463⟩⟩,⟨⟨(R Z400 u80 80),Z4912,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1255 29),(R (R (R Z5396 u39 39) u84 84) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2290 108),Z6114,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3774,(R (R Z7295 u16 16) u80 80),Z3774,Z3774⟩⟩,⟨⟨Z558,(R (R Z5035 u39 39) u103 103),Z558,Z558⟩,⟨(R u93 Z1487 93),Z5532,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2579 49),Z6350,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z4131,(R (R (R Z7465 u16 16) u80 80) u122 122),Z4131,Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4624 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z990,(R Z5193 u84 84),Z990,Z990⟩,⟨Z1757,Z5718,Z1757,Z1757⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6616,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z296,Z4824,Z296,Z296⟩,⟨Z1167,(R Z5316 u84 84),Z1167,Z1167⟩,⟨Z2048,Z5954,Z2048,Z2048⟩,⟨Z3528,(R Z6911 u116 116),Z3528,Z3528⟩⟩,⟨⟨Z471,(R Z4937 u84 84),Z471,Z471⟩,⟨Z1327,Z5430,Z1327,Z1327⟩,⟨(R u46 (R u45 Z2335 45) 46),(R Z6192 u92 92),(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨Z3854,(R Z7371 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5073 u84 84),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1504 29),(R (R Z5565 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2734,Z6412,Z2734,Z2734⟩,⟨Z4208,(R Z7517 u92 92),Z4208,Z4208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4282 u39 39) u84 84) u103 103),(R Z7665 u123 123),(R u65 Z23 65)⟩,⟨Z767,Z5110,Z767,Z767⟩,⟨(R u29 Z1557 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u56 Z2796 56),(R Z6472 u116 116),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z172,Z4742,Z172,Z172⟩,⟨Z1042,Z5230,Z1042,Z1042⟩,⟨Z1825,Z5760,Z1825,Z1825⟩,⟨Z3327,(R Z6768 u92 92),Z3327,Z3327⟩⟩,⟨⟨(R Z349 u103 103),Z4858,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1204,(R Z5347 u84 84),Z1204,Z1204⟩,⟨(R u108 Z2164 108),Z6014,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3618,(R (R Z7074 u16 16) u80 80),Z3618,Z3618⟩⟩,⟨⟨Z506,Z4985,Z506,Z506⟩,⟨Z1403,(R (R Z5473 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u113 Z2509 113),Z6262,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3983,(R (R Z7424 u16 16) u80 80),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4392 u39 39) u103 103),(R Z7804 u116 116),(R u1 Z41 1)⟩,⟨Z897,Z5143,Z897,Z897⟩,⟨(R u93 Z1595 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u56 Z2856 56),(R (R Z6524 u92 92) u122 122),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4784 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,(R (R Z5260 u39 39) u103 103),Z1114,Z1114⟩,⟨(R u108 Z1862 108),Z5796,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z3399,(R Z6795 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R Z378 u16 16),Z4884,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1220 56),(R Z5376 u84 84),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u108 Z2270 108),Z6070,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3756,(R (R Z7190 u16 16) u80 80),Z3756,Z3756⟩⟩,⟨⟨Z541,Z5015,Z541,Z541⟩,⟨Z1430,Z5498,Z1430,Z1430⟩,⟨(R u49 Z2528 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z4052,(R (R (R Z7447 u16 16) u80 80) u116 116),Z4052,Z4052⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4524 u39 39) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R (R Z5167 u39 39) u103 103),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5682 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z3022 u60 60),(R Z6578 u116 116),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z284,Z4804,Z284,Z284⟩,⟨Z1142,(R (R Z5291 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1969,(R (R Z5830 u39 39) u103 103),Z1969,Z1969⟩,⟨Z3489,Z6839,Z3489,Z3489⟩⟩,⟨⟨(R Z404 u80 80),Z4916,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1286 93),(R Z5406 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2321 109),Z6134,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3823,(R (R (R Z7301 u16 16) u80 80) u116 116),Z3823,Z3823⟩⟩,⟨⟨Z562,Z5042,Z562,Z562⟩,⟨(R u93 Z1491 93),Z5537,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2590 49),(R Z6360 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z4152,(R (R (R (R Z7477 u16 16) u80 80) u116 116) u123 123),Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4631 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z994,(R Z5203 u84 84),Z994,Z994⟩,⟨Z1762,(R (R Z5725 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z6658 u116 116),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z300,Z4829,Z300,Z300⟩,⟨Z1177,(R Z5320 u84 84),Z1177,Z1177⟩,⟨Z2071,(R (R Z5970 u16 16) u80 80),Z2071,Z2071⟩,⟨Z3540,(R (R Z6938 u16 16) u80 80),Z3540,Z3540⟩⟩,⟨⟨Z481,(R Z4947 u84 84),Z481,Z481⟩,⟨Z1341,(R (R Z5435 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u46 (R u45 Z2339 45) 46),Z6202,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3861,(R (R Z7401 u16 16) u80 80),Z3861,Z3861⟩⟩,⟨⟨(R u108 Z606 108),(R Z5078 u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1509 29),Z5571,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u56 Z2750 56),Z6420,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨(R (R Z4224 u39 39) u103 103),(R Z7567 u92 92),(R (R Z4224 u39 39) u103 103),(R (R Z4224 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4292 u84 84),(R Z7689 u92 92),(R u65 Z27 65)⟩,⟨(R Z774 u80 80),Z5122,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5625 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2835 u120 120),(R Z6484 u122 122),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z185,Z4749,Z185,Z185⟩,⟨Z1065,Z5242,Z1065,Z1065⟩,⟨Z1834,(R (R Z5766 u39 39) u103 103),Z1834,Z1834⟩,⟨Z3337,(R (R Z6779 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z353,Z4866,Z353,Z353⟩,⟨(R u56 Z1208 56),(R Z5353 u84 84),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6030,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3635,(R (R (R Z7080 u16 16) u80 80) u123 123),Z3635,Z3635⟩⟩,⟨⟨Z510,Z4992,Z510,Z510⟩,⟨(R (R Z1410 u92 92) u123 123),Z5479,(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u113 Z2513 113),Z6280,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3991,(R (R Z7429 u16 16) u80 80),Z3991,Z3991⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4439 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,Z5150,Z906,Z906⟩,⟨(R (R Z1629 u16 16) u64 64),Z5665,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2895 49),Z6538,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z261,(R Z4789 u84 84),Z261,Z261⟩,⟨Z1119,Z5267,Z1119,Z1119⟩,⟨Z1924,Z5802,Z1924,Z1924⟩,⟨Z3427,(R Z6807 u92 92),Z3427,Z3427⟩⟩,⟨⟨Z383,Z4897,Z383,Z383⟩,⟨Z1235,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1235,Z1235⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6088,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3761,(R (R (R Z7196 u16 16) u80 80) u116 116),Z3761,Z3761⟩⟩,⟨⟨Z545,Z5023,Z545,Z545⟩,⟨(R u29 Z1470 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R (R Z4092 u39 39) u103 103),(R (R Z7453 u16 16) u80 80),(R (R Z4092 u39 39) u103 103),(R (R Z4092 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4591 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z962,Z5176,Z962,Z962⟩,⟨Z1735,Z5691,Z1735,Z1735⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6588,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z288,Z4811,Z288,Z288⟩,⟨Z1146,Z5298,Z1146,Z1146⟩,⟨(R Z1975 u110 110),Z5841,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3496,Z6848,Z3496,Z3496⟩⟩,⟨⟨(R u65 Z434 65),Z4923,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,Z5419,Z1304,Z1304⟩,⟨(R u109 Z2325 109),(R Z6146 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3842,Z7310,Z3842,Z3842⟩⟩,⟨⟨Z567,Z5056,Z567,Z567⟩,⟨(R u93 Z1495 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2617 113),(R Z6378 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z4164,(R (R (R (R Z7486 u16 16) u80 80) u122 122) u123 123),Z4164,Z4164⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4647 u39 39) u103 103),Z141,Z141⟩,⟨Z998,Z5210,Z998,Z998⟩,⟨Z1789,(R (R Z5731 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u128 Z3300 128),(R (R Z6668 u116 116) u123 123),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z321,Z4839,Z321,Z321⟩,⟨Z1184,(R Z5327 u84 84),Z1184,Z1184⟩,⟨(R (R Z2079 u103 103) u120 120),Z5984,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3581,Z6946,Z3581,Z3581⟩⟩,⟨⟨Z491,(R (R Z4958 u39 39) u103 103),Z491,Z491⟩,⟨(R (R Z1356 u92 92) u122 122),Z5447,(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u109 Z2424 109),Z6216,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3875,(R (R Z7406 u16 16) u80 80),Z3875,Z3875⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5083 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),Z5587,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2778,Z6434,Z2778,Z2778⟩,⟨Z4248,(R Z7583 u92 92),Z4248,Z4248⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4264 u84 84),(R (R Z7637 u92 92) u116 116),(R u1 Z4 1)⟩,⟨(R (R Z720 u80 80) u110 110),Z5095,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1534 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2783 u120 120),Z6454,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z161,Z4706,Z161,Z161⟩,⟨Z1003,Z5216,Z1003,Z1003⟩,⟨Z1815,Z5745,Z1815,Z1815⟩,⟨Z3317,(R Z6696 u123 123),Z3317,Z3317⟩⟩,⟨⟨Z331,Z4848,Z331,Z331⟩,⟨Z1195,(R Z5333 u84 84),Z1195,Z1195⟩,⟨(R u109 Z2115 109),Z5994,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3594,(R Z6953 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z498,Z4972,Z498,Z498⟩,⟨Z1368,(R (R Z5456 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z6236 u16 16) u80 80),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,⟨Z3882,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4319,Z7733,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5132,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1582 93),Z5633,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u56 Z2843 56),(R Z6500 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z192 u84 84),Z4769,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1083 93),(R (R Z5250 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z5781,Z1848,Z1848⟩,⟨Z3359,(R (R Z6784 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z360,Z4874,Z360,Z360⟩,⟨Z1213,(R Z5363 u84 84),Z1213,Z1213⟩,⟨(R u108 Z2217 108),Z6046,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3645,(R Z7089 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z519,Z5002,Z519,Z519⟩,⟨Z1416,(R (R Z5486 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u113 Z2521 113),(R (R Z6302 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z4012,(R (R (R Z7436 u16 16) u80 80) u92 92),Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4487,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z928,(R (R Z5157 u39 39) u103 103),Z928,Z928⟩,⟨(R u128 Z1647 128),(R (R Z5672 u39 39) u103 103),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2965,Z6554,Z2965,Z2965⟩⟩,⟨⟨Z270,(R Z4797 u84 84),Z270,Z270⟩,⟨Z1131,Z5279,Z1131,Z1131⟩,⟨Z1954,(R (R Z5817 u39 39) u103 103),Z1954,Z1954⟩,⟨Z3455,(R Z6823 u116 116),Z3455,Z3455⟩⟩,⟨⟨Z392,Z4907,Z392,Z392⟩,⟨(R (R Z1252 u84 84) u120 120),(R (R (R Z5390 u39 39) u84 84) u103 103),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6106,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3767,Z7268,Z3767,Z3767⟩⟩,⟨⟨Z555,(R (R Z5030 u39 39) u103 103),Z555,Z555⟩,⟨(R u93 Z1484 93),Z5527,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2576 49),(R (R (R Z6340 u16 16) u80 80) u122 122),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z4124,(R (R (R Z7462 u16 16) u80 80) u116 116),Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z985 u84 84),Z5185,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1754,(R (R Z5709 u39 39) u103 103),Z1754,Z1754⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z6608 u116 116),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨Z293,(R (R Z4818 u39 39) u103 103),Z293,Z293⟩,⟨Z1158,Z5312,Z1158,Z1158⟩,⟨Z2045,Z5855,Z2045,Z2045⟩,⟨Z3506,(R (R Z6872 u116 116) u123 123),Z3506,Z3506⟩⟩,⟨⟨Z455,Z4932,Z455,Z455⟩,⟨Z1321,Z5425,Z1321,Z1321⟩,⟨(R u46 (R u45 Z2332 45) 46),(R (R Z6176 u16 16) u80 80),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3849,(R Z7341 u123 123),Z3849,Z3849⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5068,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1501 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2708 113),Z6404,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨(R Z4191 u84 84),Z7507,(R Z4191 u84 84),(R Z4191 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4276 u84 84),Z7662,(R u65 Z19 65)⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5105,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1554 29),Z5611,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2787,Z6462,Z2787,Z2787⟩⟩,⟨⟨Z165,Z4736,Z165,Z165⟩,⟨Z1007,Z5224,Z1007,Z1007⟩,⟨Z1821,Z5754,Z1821,Z1821⟩,⟨Z3321,Z6736,Z3321,Z3321⟩⟩,⟨⟨Z343,Z4852,Z343,Z343⟩,⟨Z1201,(R Z5342 u84 84),Z1201,Z1201⟩,⟨Z2133,(R Z6006 u116 116),Z2133,Z2133⟩,⟨Z3615,(R (R Z7068 u16 16) u80 80),Z3615,Z3615⟩⟩,⟨⟨Z503,Z4980,Z503,Z503⟩,⟨Z1381,Z5467,Z1381,Z1381⟩,⟨(R u113 Z2506 113),Z6256,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3886,(R (R Z7419 u16 16) u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4343,(R (R Z7757 u116 116) u123 123),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5138,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),Z5646,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u56 Z2850 56),(R (R Z6512 u92 92) u116 116),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4779,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1107,Z5257,Z1107,Z1107⟩,⟨(R u108 Z1855 108),(R (R Z5791 u39 39) u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z3385,(R (R Z6789 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z372,(R (R Z4878 u39 39) u103 103),Z372,Z372⟩,⟨(R u56 Z1217 56),(R Z5373 u84 84),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u108 Z2224 108),Z6062,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3719,(R Z7116 u123 123),Z3719,Z3719⟩⟩,⟨⟨Z531,Z5011,Z531,Z531⟩,⟨Z1424,Z5492,Z1424,Z1424⟩,⟨(R u49 Z2525 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z4024,(R (R (R (R Z7442 u16 16) u80 80) u92 92) u123 123),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4511,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z932 u84 84),Z5164,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5678,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z3016,(R Z6564 u123 123),Z3016,Z3016⟩⟩,⟨⟨Z281,Z4801,Z281,Z281⟩,⟨Z1136,(R (R Z5286 u39 39) u103 103),Z1136,Z1136⟩,⟨Z1962,(R (R Z5823 u39 39) u103 103),Z1962,Z1962⟩,⟨Z3464,(R (R Z6833 u92 92) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4913 u39 39) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1260 29),(R Z5398 u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2318 109),Z6118,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3793,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3793,Z3793⟩⟩,⟨⟨Z559,Z5037,Z559,Z559⟩,⟨(R u93 Z1488 93),Z5533,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2587 49),Z6354,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z4134,(R (R (R Z7466 u16 16) u80 80) u123 123),Z4134,Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4625 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z991,(R Z5197 u84 84),Z991,Z991⟩,⟨Z1759,Z5719,Z1759,Z1759⟩,⟨(R (R Z3237 u47 47) u61 61),(R Z6620 u122 122),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z297,Z4826,Z297,Z297⟩,⟨Z1170,(R Z5317 u84 84),Z1170,Z1170⟩,⟨(R u56 Z2049 56),Z5956,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3530,(R (R Z6917 u16 16) u80 80),Z3530,Z3530⟩⟩,⟨⟨Z472,(R Z4939 u84 84),Z472,Z472⟩,⟨Z1328,Z5431,Z1328,Z1328⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6194,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨Z3855,(R (R Z7398 u16 16) u80 80),Z3855,Z3855⟩⟩,⟨⟨Z593,(R Z5074 u84 84),Z593,Z593⟩,⟨(R u29 Z1505 29),Z5566,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u56 Z2747 56),Z6414,(R u56 Z2747 56),(R u56 Z2747 56)⟩,⟨Z4211,Z7522,Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4283 u39 39) u84 84) u103 103),(R Z7673 u116 116),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),Z5113,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),Z5619,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2828,Z6476,Z2828,Z2828⟩⟩,⟨⟨Z174,(R (R Z4743 u39 39) u103 103),Z174,Z174⟩,⟨(R u29 Z1044 29),Z5233,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,(R (R Z5761 u39 39) u103 103),Z1828,Z1828⟩,⟨Z3328,Z6769,Z3328,Z3328⟩⟩,⟨⟨(R Z350 u103 103),Z4859,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u56 Z1205 56),(R Z5350 u84 84),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u108 Z2166 108),Z6016,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3619,(R (R (R Z7076 u16 16) u80 80) u116 116),Z3619,Z3619⟩⟩,⟨⟨Z507,Z4986,Z507,Z507⟩,⟨(R Z1407 u92 92),Z5474,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2510 113),Z6264,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3986 u84 84),(R (R Z7425 u16 16) u80 80),(R Z3986 u84 84),(R Z3986 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4416,(R (R Z7806 u116 116) u123 123),(R u1 Z42 1)⟩,⟨Z900,Z5146,Z900,Z900⟩,⟨Z1606,Z5658,Z1606,Z1606⟩,⟨(R u56 Z2859 56),(R (R Z6528 u92 92) u123 123),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z244,(R Z4785 u84 84),Z244,Z244⟩,⟨Z1116,Z5261,Z1116,Z1116⟩,⟨(R Z1867 u116 116),Z5797,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z3412,(R Z6800 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z379 u16 16),Z4887,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1221 56),(R Z5377 u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z6078 u116 116),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3758,(R (R (R Z7191 u16 16) u80 80) u92 92),Z3758,Z3758⟩⟩,⟨⟨Z542,Z5016,Z542,Z542⟩,⟨(R Z1435 u60 60),Z5501,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u49 Z2529 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z4060 u84 84),(R (R Z7448 u16 16) u80 80),(R Z4060 u84 84),(R Z4060 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4558 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z941,(R (R Z5170 u39 39) u103 103),Z941,Z941⟩,⟨Z1712,(R (R Z5685 u39 39) u103 103),Z1712,Z1712⟩,⟨(R Z3023 u60 60),(R Z6580 u116 116),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z285,(R (R Z4805 u39 39) u103 103),Z285,Z285⟩,⟨Z1143,Z5293,Z1143,Z1143⟩,⟨(R Z1971 u110 110),(R (R Z5831 u39 39) u103 103),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3491,Z6840,Z3491,Z3491⟩⟩,⟨⟨(R Z405 u80 80),Z4919,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1287 93),(R Z5410 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2322 109),Z6136,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3826,(R (R Z7302 u16 16) u80 80),Z3826,Z3826⟩⟩,⟨⟨Z563,Z5046,Z563,Z563⟩,⟨(R u93 Z1492 93),Z5541,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2591 49),Z6362,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z4155,(R (R Z7479 u16 16) u80 80),Z4155,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4632 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z995,(R Z5206 u84 84),Z995,Z995⟩,⟨Z1763,(R (R Z5726 u39 39) u103 103),Z1763,Z1763⟩,⟨(R u128 Z3293 128),(R Z6660 u116 116),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z302,(R (R Z4830 u39 39) u103 103),Z302,Z302⟩,⟨Z1179,(R Z5321 u84 84),Z1179,Z1179⟩,⟨Z2074,(R (R Z5972 u16 16) u80 80),Z2074,Z2074⟩,⟨Z3564,(R (R Z6941 u16 16) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z483,Z4952,Z483,Z483⟩,⟨Z1350,Z5438,Z1350,Z1350⟩,⟨(R u109 Z2412 109),Z6204,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3866,(R (R Z7402 u16 16) u80 80),Z3866,Z3866⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R Z5080 u39 39) u84 84) u103 103),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1510 29),Z5572,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2768,(R Z6426 u116 116),Z2768,Z2768⟩,⟨Z4227,Z7570,Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4296 u84 84),(R (R Z7691 u92 92) u116 116),(R u65 Z28 65)⟩,⟨Z776,Z5127,Z776,Z776⟩,⟨(R u29 Z1568 29),(R (R Z5626 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6486 u123 123),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z188 u84 84),Z4750,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1070 93),Z5245,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,(R (R Z5767 u39 39) u103 103),Z1837,Z1837⟩,⟨Z3339,(R (R Z6780 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z354,Z4867,Z354,Z354⟩,⟨Z1209,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1209,Z1209⟩,⟨Z2189,Z6034,Z2189,Z2189⟩,⟨Z3639,Z7082,Z3639,Z3639⟩⟩,⟨⟨Z511,(R (R Z4994 u39 39) u103 103),Z511,Z511⟩,⟨(R (R Z1411 u92 92) u123 123),Z5480,(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u113 Z2514 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3992,(R (R Z7430 u16 16) u80 80),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4463,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z5151,Z907,Z907⟩,⟨(R (R Z1630 u16 16) u64 64),Z5666,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2902 49),Z6540,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z262,(R Z4790 u84 84),Z262,Z262⟩,⟨Z1121,Z5268,Z1121,Z1121⟩,⟨Z1936,Z5805,Z1936,Z1936⟩,⟨Z3434,(R Z6812 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z385,Z4903,Z385,Z385⟩,⟨Z1241,(R Z5383 u84 84),Z1241,Z1241⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6090 u122 122),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3762,(R (R Z7197 u16 16) u80 80),Z3762,Z3762⟩⟩,⟨⟨Z546,Z5024,Z546,Z546⟩,⟨(R u29 Z1473 29),Z5516,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2554 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z4104,(R (R (R Z7455 u16 16) u80 80) u116 116),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4592 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z979,Z5177,Z979,Z979⟩,⟨Z1736,Z5693,Z1736,Z1736⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6592 u122 122),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z289,Z4812,Z289,Z289⟩,⟨Z1147,Z5301,Z1147,Z1147⟩,⟨(R Z1976 u110 110),Z5842,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3498,(R Z6850 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z440 65),Z4924,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1307,Z5420,Z1307,Z1307⟩,⟨(R u109 Z2326 109),Z6154,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3843,Z7311,Z3843,Z3843⟩⟩,⟨⟨Z568,Z5058,Z568,Z568⟩,⟨(R u93 Z1496 93),Z5552,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u56 Z2647 56),Z6386,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z4183,(R Z7490 u92 92),Z4183,Z4183⟩⟩⟩,⟨⟨⟨Z149,Z4651,Z149,Z149⟩,⟨Z999,Z5211,Z999,Z999⟩,⟨Z1811,Z5733,Z1811,Z1811⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6676,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨(R Z322 u39 39),Z4840,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1186,(R Z5328 u84 84),Z1186,Z1186⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5986 u92 92),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3582,(R Z6948 u92 92),Z3582,Z3582⟩⟩,⟨⟨Z492,Z4961,Z492,Z492⟩,⟨(R (R Z1357 u92 92) u122 122),Z5449,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R Z2433 u103 103),Z6218,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3877,(R (R Z7407 u16 16) u80 80),Z3877,Z3877⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5086 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1530 93),Z5589,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2779,Z6436,Z2779,Z2779⟩,⟨(R Z4254 u84 84),Z7608,(R Z4254 u84 84),(R Z4254 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4265 u84 84),(R Z7638 u92 92),(R u1 Z14 1)⟩,⟨(R (R Z721 u80 80) u110 110),Z5096,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1535 93),Z5603,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2784 u120 120),Z6456,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z162,Z4731,Z162,Z162⟩,⟨Z1004,Z5217,Z1004,Z1004⟩,⟨(R Z1817 u103 103),Z5746,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z3318,(R (R Z6704 u122 122) u123 123),Z3318,Z3318⟩⟩,⟨⟨Z332,Z4849,Z332,Z332⟩,⟨Z1196,(R Z5335 u84 84),Z1196,Z1196⟩,⟨(R u109 Z2116 109),Z5996,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3596,(R (R Z7053 u16 16) u80 80),Z3596,Z3596⟩⟩,⟨⟨Z499,Z4974,Z499,Z499⟩,⟨Z1369,Z5458,Z1369,Z1369⟩,⟨(R u49 Z2490 49),Z6238,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3883,(R (R Z7414 u16 16) u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z35,Z4336,(R Z7735 u116 116),Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z5133,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),Z5638,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u56 Z2844 56),(R Z6502 u92 92),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z193 u84 84),Z4770,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1091,Z5252,Z1091,Z1091⟩,⟨(R u108 Z1849 108),Z5788,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z3373,(R (R Z6785 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z365,Z4875,Z365,Z365⟩,⟨(R u56 Z1214 56),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u108 Z2219 108),Z6050,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3649,(R Z7107 u92 92),Z3649,Z3649⟩⟩,⟨⟨Z521,(R (R Z5004 u39 39) u103 103),Z521,Z521⟩,⟨Z1418,(R (R Z5487 u39 39) u103 103),Z1418,Z1418⟩,⟨Z2522,(R (R Z6304 u16 16) u80 80),Z2522,Z2522⟩,⟨Z4016,(R (R (R (R Z7438 u16 16) u80 80) u92 92) u116 116),Z4016,Z4016⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4492,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z929,Z5158,Z929,Z929⟩,⟨(R (R Z1653 u80 80) u92 92),Z5673,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R Z2968 u60 60),Z6556,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z275,(R Z4798 u84 84),Z275,Z275⟩,⟨Z1132,Z5280,Z1132,Z1132⟩,⟨Z1956,(R (R Z5818 u39 39) u103 103),Z1956,Z1956⟩,⟨Z3460,Z6824,Z3460,Z3460⟩⟩,⟨⟨Z395,Z4910,Z395,Z395⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R (R Z5392 u39 39) u84 84) u103 103),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z6110 u16 16) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3771,(R (R Z7293 u16 16) u80 80),Z3771,Z3771⟩⟩,⟨⟨Z556,(R (R Z5031 u39 39) u103 103),Z556,Z556⟩,⟨(R u93 Z1485 93),Z5530,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2577 49),(R (R (R Z6342 u16 16) u80 80) u123 123),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z4126 u84 84),(R (R Z7463 u16 16) u80 80),(R Z4126 u84 84),(R Z4126 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z986 u84 84),Z5186,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1755,Z5710,Z1755,Z1755⟩,⟨Z3211,Z6612,Z3211,Z3211⟩⟩,⟨⟨Z294,Z4819,Z294,Z294⟩,⟨Z1160,(R Z5313 u84 84),Z1160,Z1160⟩,⟨(R u56 Z2046 56),Z5862,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3524,Z6887,Z3524,Z3524⟩⟩,⟨⟨Z459,Z4935,Z459,Z459⟩,⟨Z1322,Z5426,Z1322,Z1322⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6178,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3850,Z7354,Z3850,Z3850⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5071,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1502 29),(R (R Z5561 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2714 113),(R Z6408 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨(R Z4192 u84 84),(R Z7512 u92 92),(R Z4192 u84 84),(R Z4192 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4278 u84 84),Z7663,(R u65 Z20 65)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z5107 u39 39) u103 103),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1555 29),Z5612,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u56 Z2789 56),Z6464,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z166,Z4737,Z166,Z166⟩,⟨Z1008,(R (R Z5227 u39 39) u103 103),Z1008,Z1008⟩,⟨Z1822,Z5755,Z1822,Z1822⟩,⟨Z3325,(R (R Z6749 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z347,Z4854,Z347,Z347⟩,⟨Z1202,(R Z5343 u84 84),Z1202,Z1202⟩,⟨Z2136,(R Z6008 u116 116),Z2136,Z2136⟩,⟨Z3616,(R (R Z7070 u16 16) u80 80),Z3616,Z3616⟩⟩,⟨⟨Z504,Z4981,Z504,Z504⟩,⟨Z1383,Z5471,Z1383,Z1383⟩,⟨(R u113 Z2507 113),Z6258,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3976,(R (R (R Z7421 u16 16) u80 80) u123 123),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4364,(R Z7770 u116 116),(R u1 Z39 1)⟩,⟨Z883,(R (R Z5140 u39 39) u103 103),Z883,Z883⟩,⟨(R u93 Z1593 93),Z5652,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u56 Z2852 56),(R Z6516 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4782,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,Z5258,Z1108,Z1108⟩,⟨Z1857,(R (R Z5794 u39 39) u103 103),Z1857,Z1857⟩,⟨Z3395,(R (R (R Z6791 u16 16) u80 80) u123 123),Z3395,Z3395⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4881 u39 39) u103 103),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1218,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1218,Z1218⟩,⟨(R Z2241 u123 123),Z6066,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3722,(R (R Z7188 u16 16) u80 80),Z3722,Z3722⟩⟩,⟨⟨Z536,(R (R Z5013 u39 39) u103 103),Z536,Z536⟩,⟨Z1425,Z5494,Z1425,Z1425⟩,⟨(R u49 Z2526 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z4044,(R (R Z7444 u16 16) u80 80),Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4520,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z933 u84 84),(R (R Z5165 u39 39) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5680 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z3018,Z6570,Z3018,Z3018⟩⟩,⟨⟨Z282,Z4802,Z282,Z282⟩,⟨Z1137,(R (R Z5287 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1963,(R (R Z5826 u39 39) u103 103),Z1963,Z1963⟩,⟨Z3465,(R Z6834 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z402,Z4914,Z402,Z402⟩,⟨(R u29 Z1261 29),(R Z5401 u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2319 109),Z6122,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3794,(R (R Z7298 u16 16) u80 80),Z3794,Z3794⟩⟩,⟨⟨Z560,Z5040,Z560,Z560⟩,⟨(R u93 Z1489 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2588 49),Z6356,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z4136,(R (R (R Z7474 u16 16) u80 80) u116 116),Z4136,Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4627 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,(R Z5198 u84 84),Z992,Z992⟩,⟨Z1760,Z5720,Z1760,Z1760⟩,⟨(R u128 Z3245 128),(R Z6622 u123 123),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z298,Z4827,Z298,Z298⟩,⟨Z1172,(R Z5318 u84 84),Z1172,Z1172⟩,⟨(R u56 Z2050 56),Z5960,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3531,(R (R Z6932 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z475,(R Z4941 u84 84),Z475,Z475⟩,⟨Z1329,Z5433,Z1329,Z1329⟩,⟨(R u46 (R u45 Z2337 45) 46),Z6198,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3856,(R (R Z7399 u16 16) u80 80),Z3856,Z3856⟩⟩,⟨⟨(R u108 Z595 108),(R Z5075 u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1507 29),Z5567,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u56 Z2748 56),Z6416,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z4219,(R Z7525 u116 116),Z4219,Z4219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4284 u39 39) u84 84) u103 103),(R Z7674 u116 116),(R u65 Z25 65)⟩,⟨(R Z772 u80 80),Z5117,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1565 29),Z5620,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2831,Z6478,Z2831,Z2831⟩⟩,⟨⟨Z178,Z4744,Z178,Z178⟩,⟨(R u29 Z1050 29),Z5234,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1830,(R (R Z5762 u39 39) u103 103),Z1830,Z1830⟩,⟨Z3333,Z6771,Z3333,Z3333⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4860 u39 39) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1206,(R Z5351 u84 84),Z1206,Z1206⟩,⟨Z2171,(R Z6020 u122 122),Z2171,Z2171⟩,⟨Z3620,(R (R Z7077 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨Z508,Z4990,Z508,Z508⟩,⟨(R (R Z1408 u92 92) u123 123),Z5475,(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u113 Z2511 113),(R Z6270 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3988 u84 84),(R (R Z7426 u16 16) u80 80),(R Z3988 u84 84),(R Z3988 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4423,Z7808,(R u1 Z43 1)⟩,⟨Z901,Z5147,Z901,Z901⟩,⟨(R Z1627 u16 16),Z5661,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6534,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z247,(R Z4787 u84 84),Z247,Z247⟩,⟨Z1117,Z5263,Z1117,Z1117⟩,⟨(R u109 Z1906 109),Z5800,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z3420,Z6801,Z3420,Z3420⟩⟩,⟨⟨Z380,Z4888,Z380,Z380⟩,⟨Z1229,(R Z5380 u84 84),Z1229,Z1229⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6080 u116 116),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3759,(R (R Z7193 u16 16) u80 80),Z3759,Z3759⟩⟩,⟨⟨Z543,(R (R Z5021 u39 39) u103 103),Z543,Z543⟩,⟨(R Z1437 u60 60),Z5502,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u49 Z2530 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z4088,(R (R Z7449 u16 16) u80 80),Z4088,Z4088⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4559 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z959,(R (R Z5171 u39 39) u103 103),Z959,Z959⟩,⟨Z1723,Z5687,Z1723,Z1723⟩,⟨(R Z3024 u60 60),Z6584,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z286,Z4806,Z286,Z286⟩,⟨Z1144,Z5296,Z1144,Z1144⟩,⟨(R Z1972 u110 110),(R (R Z5837 u39 39) u103 103),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3493,(R Z6842 u116 116),Z3493,Z3493⟩⟩,⟨⟨Z406,Z4920,Z406,Z406⟩,⟨(R u93 Z1292 93),(R Z5411 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2323 109),Z6138,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3829,(R (R Z7303 u16 16) u80 80),Z3829,Z3829⟩⟩,⟨⟨Z564,Z5049,Z564,Z564⟩,⟨(R u93 Z1493 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2613 113),Z6366,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R (R Z4159 u39 39) u103 103),(R (R (R Z7481 u16 16) u80 80) u123 123),(R (R Z4159 u39 39) u103 103),(R (R Z4159 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4643 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z996,(R Z5207 u84 84),Z996,Z996⟩,⟨Z1765,(R (R Z5727 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R Z6664 u116 116) u122 122),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z305,Z4837,Z305,Z305⟩,⟨Z1180,(R Z5322 u84 84),Z1180,Z1180⟩,⟨(R (R Z2077 u103 103) u120 120),Z5974,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3566,(R (R Z6942 u16 16) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z486,Z4954,Z486,Z486⟩,⟨(R Z1354 u92 92),Z5441,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2420 109),(R Z6210 u116 116),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3868,(R (R Z7403 u16 16) u80 80),Z3868,Z3868⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5081 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),Z5579,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2769,(R Z6428 u116 116),Z2769,Z2769⟩,⟨Z4232,(R Z7572 u116 116),Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4308 u84 84),(R (R Z7706 u92 92) u116 116),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5128,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),(R (R Z5627 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6488 u123 123),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z189,(R Z4752 u84 84),Z189,Z189⟩,⟨(R u93 Z1076 93),Z5246,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1841,Z5773,Z1841,Z1841⟩,⟨Z3351,(R (R Z6781 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z356,(R (R Z4868 u39 39) u103 103),Z356,Z356⟩,⟨(R u56 Z1210 56),(R Z5356 u84 84),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2209,Z6038,Z2209,Z2209⟩,⟨Z3641,(R Z7084 u92 92),Z3641,Z3641⟩⟩,⟨⟨Z512,Z4995,Z512,Z512⟩,⟨(R Z1412 u123 123),(R (R Z5481 u39 39) u103 103),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u113 Z2515 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3996,(R (R (R Z7431 u16 16) u80 80) u122 122),Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4467,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,Z5152,Z908,Z908⟩,⟨(R (R Z1631 u16 16) u64 64),Z5667,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2939 113),(R Z6546 u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z263,(R (R (R Z4791 u39 39) u84 84) u103 103),Z263,Z263⟩,⟨Z1122,(R (R Z5269 u39 39) u103 103),Z1122,Z1122⟩,⟨Z1937,Z5809,Z1937,Z1937⟩,⟨Z3437,Z6813,Z3437,Z3437⟩⟩,⟨⟨Z386,Z4904,Z386,Z386⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5384 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R Z6092 u122 122),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3763,(R (R (R Z7200 u16 16) u80 80) u123 123),Z3763,Z3763⟩⟩,⟨⟨Z550,Z5027,Z550,Z550⟩,⟨(R u29 Z1474 29),Z5523,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2555 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z4115,(R (R Z7456 u16 16) u80 80),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4595,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z980,Z5178,Z980,Z980⟩,⟨Z1737,Z5696,Z1737,Z1737⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6594 u123 123),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z290,Z4815,Z290,Z290⟩,⟨Z1148,Z5302,Z1148,Z1148⟩,⟨Z2030,Z5845,Z2030,Z2030⟩,⟨Z3500,(R Z6857 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z441 65),Z4926,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1309,Z5421,Z1309,Z1309⟩,⟨(R (R u109 Z2328 109) u110 110),Z6156,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3845,(R Z7332 u92 92),Z3845,Z3845⟩⟩,⟨⟨Z573,Z5061,Z573,Z573⟩,⟨(R u93 Z1497 93),Z5554,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2652 u60 60),(R Z6392 u122 122),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z4184,(R Z7495 u116 116),Z4184,Z4184⟩⟩⟩,⟨⟨⟨Z158,Z4667,Z158,Z158⟩,⟨Z1000,Z5213,Z1000,Z1000⟩,⟨(R Z1812 u103 103),Z5736,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z6680 u122 122),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨(R Z323 u39 39),Z4842,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1187,(R Z5329 u84 84),Z1187,Z1187⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5988 u92 92),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3585,Z6949,Z3585,Z3585⟩⟩,⟨⟨Z495,Z4965,Z495,Z495⟩,⟨(R Z1358 u122 122),Z5452,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨Z2435,Z6220,Z2435,Z2435⟩,⟨Z3879,(R (R (R Z7408 u16 16) u80 80) u122 122),Z3879,Z3879⟩⟩,⟨⟨Z671,Z5090,Z671,Z671⟩,⟨(R u93 Z1531 93),Z5593,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2780,(R Z6444 u123 123),Z2780,Z2780⟩,⟨(R Z4256 u84 84),(R Z7618 u116 116),(R Z4256 u84 84),(R Z4256 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4268 u84 84),Z7647,(R u1 Z16 1)⟩,⟨(R Z722 u110 110),Z5097,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1536 93),(R (R Z5609 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2785,Z6458,Z2785,Z2785⟩⟩,⟨⟨Z163,Z4732,Z163,Z163⟩,⟨Z1005,Z5220,Z1005,Z1005⟩,⟨Z1818,Z5752,Z1818,Z1818⟩,⟨Z3319,Z6714,Z3319,Z3319⟩⟩,⟨⟨Z334,Z4850,Z334,Z334⟩,⟨Z1198,(R Z5340 u84 84),Z1198,Z1198⟩,⟨(R u109 Z2121 109),Z5998,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3613,Z7054,Z3613,Z3613⟩⟩,⟨⟨Z501,Z4977,Z501,Z501⟩,⟨Z1370,Z5459,Z1370,Z1370⟩,⟨(R u49 Z2496 49),Z6246,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3884,(R (R Z7415 u16 16) u80 80),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4339 u39 39) u103 103),(R Z7742 u116 116),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5136,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5642,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u56 Z2846 56),(R Z6504 u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4774,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1095,Z5253,Z1095,Z1095⟩,⟨Z1851,(R (R Z5789 u39 39) u103 103),Z1851,Z1851⟩,⟨Z3375,(R (R (R Z6787 u16 16) u80 80) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z366,(R (R Z4876 u39 39) u103 103),Z366,Z366⟩,⟨Z1215,(R Z5366 u84 84),Z1215,Z1215⟩,⟨(R u108 Z2220 108),Z6054,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3651,(R Z7112 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z522,Z5006,Z522,Z522⟩,⟨Z1419,Z5488,Z1419,Z1419⟩,⟨(R u49 Z2523 49),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z4019 u39 39) u103 103),(R (R (R Z7439 u16 16) u80 80) u92 92),(R (R Z4019 u39 39) u103 103),(R (R Z4019 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4493,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z930 u84 84),Z5159,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5674,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2970 u60 60),(R Z6558 u122 122),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z276,Z4799,Z276,Z276⟩,⟨Z1133,Z5283,Z1133,Z1133⟩,⟨Z1957,(R (R Z5821 u39 39) u103 103),Z1957,Z1957⟩,⟨Z3462,(R Z6829 u92 92),Z3462,Z3462⟩⟩,⟨⟨Z398,Z4911,Z398,Z398⟩,⟨Z1254,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1254,Z1254⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z6112 u16 16) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3773,(R (R Z7294 u16 16) u80 80),Z3773,Z3773⟩⟩,⟨⟨Z557,(R (R Z5034 u39 39) u103 103),Z557,Z557⟩,⟨(R u93 Z1486 93),Z5531,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2578 49),(R (R (R Z6344 u16 16) u80 80) u123 123),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z4128 u84 84),(R (R Z7464 u16 16) u80 80),(R Z4128 u84 84),(R Z4128 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4623 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z988,Z5192,Z988,Z988⟩,⟨Z1756,(R (R Z5717 u39 39) u103 103),Z1756,Z1756⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6614,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z295,Z4821,Z295,Z295⟩,⟨Z1165,(R Z5314 u84 84),Z1165,Z1165⟩,⟨(R u56 Z2047 56),Z5868,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3527,(R Z6906 u92 92),Z3527,Z3527⟩⟩,⟨⟨Z465,Z4936,Z465,Z465⟩,⟨Z1323,Z5429,Z1323,Z1323⟩,⟨(R u46 (R u45 Z2334 45) 46),Z6180,(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3852,(R Z7356 u116 116),Z3852,Z3852⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5072,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1503 29),(R (R Z5564 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2720 113),Z6410,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z4203,(R (R Z7516 u92 92) u116 116),Z4203,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4280 u84 84),(R Z7664 u122 122),(R u65 Z21 65)⟩,⟨(R (R Z750 u13 13) u47 47),Z5108,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u29 Z1556 29),Z5616,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u56 Z2792 56),(R Z6470 u116 116),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z167,Z4740,Z167,Z167⟩,⟨Z1009,Z5228,Z1009,Z1009⟩,⟨Z1824,Z5759,Z1824,Z1824⟩,⟨Z3326,Z6766,Z3326,Z3326⟩⟩,⟨⟨(R Z348 u103 103),Z4857,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1203,(R Z5345 u84 84),Z1203,Z1203⟩,⟨Z2156,Z6012,Z2156,Z2156⟩,⟨Z3617,(R (R (R Z7071 u16 16) u80 80) u92 92),Z3617,Z3617⟩⟩,⟨⟨Z505,(R (R Z4983 u39 39) u103 103),Z505,Z505⟩,⟨Z1400,Z5472,Z1400,Z1400⟩,⟨(R u113 Z2508 113),Z6260,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3980,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4386,(R Z7803 u116 116),(R u1 Z40 1)⟩,⟨Z894,Z5142,Z894,Z894⟩,⟨(R u93 Z1594 93),Z5654,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u56 Z2853 56),(R Z6520 u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4783,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,Z5259,Z1111,Z1111⟩,⟨(R u108 Z1859 108),(R (R Z5795 u39 39) u103 103),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z3397,Z6793,Z3397,Z3397⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4882 u39 39) u103 103),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1219 56),(R Z5375 u84 84),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2269 108),Z6068,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3724,(R (R Z7189 u16 16) u80 80),Z3724,Z3724⟩⟩,⟨⟨Z539,Z5014,Z539,Z539⟩,⟨Z1427,Z5497,Z1427,Z1427⟩,⟨(R u49 Z2527 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z4048,(R (R Z7445 u16 16) u80 80),Z4048,Z4048⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4523 u39 39) u103 103),Z88,Z88⟩,⟨Z934,(R (R Z5166 u39 39) u103 103),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5681 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z3020 u60 60),Z6572,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z283,Z4803,Z283,Z283⟩,⟨Z1140,(R (R Z5290 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1966,(R (R Z5827 u39 39) u103 103),Z1966,Z1966⟩,⟨Z3488,(R (R Z6837 u92 92) u123 123),Z3488,Z3488⟩⟩,⟨⟨(R Z403 u80 80),Z4915,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1281 93),(R Z5403 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2320 109),Z6130,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3799,(R (R Z7299 u16 16) u80 80),Z3799,Z3799⟩⟩,⟨⟨Z561,Z5041,Z561,Z561⟩,⟨(R u93 Z1490 93),Z5536,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2589 49),(R Z6358 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z4147,(R (R (R Z7475 u16 16) u80 80) u116 116),Z4147,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4629 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,(R Z5199 u84 84),Z993,Z993⟩,⟨Z1761,Z5723,Z1761,Z1761⟩,⟨(R Z3263 u123 123),(R Z6656 u116 116),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z299,Z4828,Z299,Z299⟩,⟨Z1175,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1175,Z1175⟩,⟨Z2069,Z5968,Z2069,Z2069⟩,⟨Z3536,(R (R Z6934 u16 16) u80 80),Z3536,Z3536⟩⟩,⟨⟨Z478,(R Z4942 u84 84),Z478,Z478⟩,⟨Z1330,Z5434,Z1330,Z1330⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6200,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3857,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3857,Z3857⟩⟩,⟨⟨(R u108 Z600 108),(R Z5077 u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1508 29),Z5570,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u56 Z2749 56),Z6418,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨(R (R Z4223 u39 39) u103 103),(R Z7533 u116 116),(R (R Z4223 u39 39) u103 103),(R (R Z4223 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4288 u84 84),Z7678,(R u65 Z26 65)⟩,⟨(R Z773 u80 80),(R (R Z5119 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1566 29),Z5623,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6480,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z180,Z4746,Z180,Z180⟩,⟨(R u29 Z1051 29),(R (R Z5239 u39 39) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1831,(R (R Z5763 u39 39) u103 103),Z1831,Z1831⟩,⟨Z3335,(R Z6773 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R Z352 u103 103),Z4863,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1207,(R Z5352 u84 84),Z1207,Z1207⟩,⟨(R u108 Z2177 108),(R Z6024 u123 123),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3633,(R (R Z7078 u16 16) u80 80),Z3633,Z3633⟩⟩,⟨⟨Z509,Z4991,Z509,Z509⟩,⟨(R (R Z1409 u92 92) u123 123),Z5476,(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u113 Z2512 113),(R Z6272 u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3990,(R (R (R Z7428 u16 16) u80 80) u116 116),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4435,(R Z7833 u116 116),(R u1 Z44 1)⟩,⟨Z905,(R (R Z5149 u39 39) u103 103),Z905,Z905⟩,⟨(R Z1628 u64 64),(R (R Z5664 u39 39) u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6536,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z255,(R Z4788 u84 84),Z255,Z255⟩,⟨Z1118,Z5266,Z1118,Z1118⟩,⟨(R Z1920 u103 103),Z5801,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z3422,Z6806,Z3422,Z3422⟩⟩,⟨⟨Z382,Z4896,Z382,Z382⟩,⟨Z1230,(R Z5381 u84 84),Z1230,Z1230⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6086,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3760,(R (R Z7194 u16 16) u80 80),Z3760,Z3760⟩⟩,⟨⟨Z544,Z5022,Z544,Z544⟩,⟨(R u29 Z1468 29),Z5508,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R (R Z4091 u39 39) u103 103),(R (R (R Z7451 u16 16) u80 80) u123 123),(R (R Z4091 u39 39) u103 103),(R (R Z4091 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4560 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z960,Z5173,Z960,Z960⟩,⟨Z1734,Z5688,Z1734,Z1734⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6586,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z287,Z4808,Z287,Z287⟩,⟨Z1145,Z5297,Z1145,Z1145⟩,⟨(R Z1974 u110 110),Z5838,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3495,(R Z6846 u123 123),Z3495,Z3495⟩⟩,⟨⟨(R u1 Z408 1),Z4922,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),(R Z5417 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2324 109),Z6140,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3830,(R (R (R Z7305 u16 16) u80 80) u123 123),Z3830,Z3830⟩⟩,⟨⟨Z565,Z5050,Z565,Z565⟩,⟨(R u93 Z1494 93),Z5546,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2614 113),Z6368,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R (R Z4160 u39 39) u103 103),(R (R (R Z7484 u16 16) u80 80) u123 123),(R (R Z4160 u39 39) u103 103),(R (R Z4160 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4644 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z997,Z5208,Z997,Z997⟩,⟨(R Z1788 u39 39),(R (R Z5730 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R Z6666 u116 116) u123 123),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z308,Z4838,Z308,Z308⟩,⟨Z1181,(R Z5325 u84 84),Z1181,Z1181⟩,⟨(R Z2078 u103 103),Z5980,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z3575,(R (R (R Z6944 u16 16) u80 80) u123 123),Z3575,Z3575⟩⟩,⟨⟨Z488,Z4957,Z488,Z488⟩,⟨(R (R Z1355 u92 92) u122 122),(R (R Z5446 u39 39) u103 103),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u109 Z2421 109),(R Z6212 u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3874,(R (R (R Z7405 u16 16) u80 80) u116 116),Z3874,Z3874⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5082 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),Z5580,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2777,Z6432,Z2777,Z2777⟩,⟨Z4247,(R (R Z7582 u92 92) u116 116),Z4247,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4312 u84 84),(R Z7708 u92 92),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5130 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),(R (R Z5630 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6496 u92 92),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4760 u39 39) u103 103),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1077 93),Z5247,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,Z5774,Z1845,Z1845⟩,⟨Z3352,(R (R (R Z6782 u16 16) u80 80) u92 92),Z3352,Z3352⟩⟩,⟨⟨Z357,Z4869,Z357,Z357⟩,⟨(R u56 Z1211 56),(R Z5358 u84 84),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R (R (R Z2211 u41 41) u44 44) u47 47),Z6040,(R (R (R Z2211 u41 41) u44 44) u47 47),(R (R (R Z2211 u41 41) u44 44) u47 47)⟩,⟨Z3642,Z7085,Z3642,Z3642⟩⟩,⟨⟨Z513,Z4997,Z513,Z513⟩,⟨Z1414,(R (R Z5482 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u113 Z2516 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z4000,(R (R (R Z7432 u16 16) u80 80) u123 123),Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4479,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,Z5155,Z926,Z926⟩,⟨(R (R Z1632 u16 16) u64 64),Z5670,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R Z2942 u122 122) u123 123),(R Z6548 u116 116),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z264,(R Z4792 u84 84),Z264,Z264⟩,⟨Z1125,(R (R Z5277 u39 39) u103 103),Z1125,Z1125⟩,⟨Z1943,Z5810,Z1943,Z1943⟩,⟨Z3451,(R Z6818 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z389,(R Z4905 u84 84),Z389,Z389⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5385 u84 84),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u108 Z2283 108),(R Z6094 u123 123),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3764,(R Z7209 u116 116),Z3764,Z3764⟩⟩,⟨⟨Z551,Z5028,Z551,Z551⟩,⟨(R u29 Z1477 29),(R (R Z5524 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2558 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z4116,(R (R Z7457 u16 16) u80 80),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4599,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z983 u84 84),Z5181,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1749,Z5700,Z1749,Z1749⟩,⟨Z3158,(R Z6596 u123 123),Z3158,Z3158⟩⟩,⟨⟨Z291,Z4816,Z291,Z291⟩,⟨Z1154,Z5305,Z1154,Z1154⟩,⟨(R u56 Z2042 56),Z5846,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3503,(R Z6861 u123 123),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4929 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1311,Z5422,Z1311,Z1311⟩,⟨(R u46 (R u45 Z2330 45) 46),(R Z6164 u123 123),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3847,(R Z7337 u116 116),Z3847,Z3847⟩⟩,⟨⟨Z579,Z5062,Z579,Z579⟩,⟨(R u93 Z1499 93),Z5557,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2682 49),(R Z6396 u123 123),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z4187,Z7496,Z4187,Z4187⟩⟩⟩,⟨⟨⟨Z159,Z4671,Z159,Z159⟩,⟨Z1001,(R (R Z5214 u39 39) u103 103),Z1001,Z1001⟩,⟨(R Z1813 u103 103),Z5737,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z6690 u122 122),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z328,Z4844,Z328,Z328⟩,⟨Z1190,(R Z5330 u84 84),Z1190,Z1190⟩,⟨(R Z2082 u120 120),Z5990,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3589,Z6950,Z3589,Z3589⟩⟩,⟨⟨Z496,Z4968,Z496,Z496⟩,⟨(R (R Z1359 u92 92) u122 122),Z5453,(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R Z6224 u122 122),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3880,(R (R (R Z7409 u16 16) u80 80) u123 123),Z3880,Z3880⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5093,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1532 93),Z5596,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2781 u120 120),(R Z6450 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨(R Z4258 u84 84),Z7623,(R Z4258 u84 84),(R Z4258 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27509 ok27509)
