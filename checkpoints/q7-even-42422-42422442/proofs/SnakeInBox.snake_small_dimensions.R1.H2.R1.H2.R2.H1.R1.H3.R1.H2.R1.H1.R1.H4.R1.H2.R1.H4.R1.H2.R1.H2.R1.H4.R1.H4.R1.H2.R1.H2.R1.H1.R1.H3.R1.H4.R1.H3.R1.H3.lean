import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s20554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855247886883911794712) (lf 57349) (lf 57349)) (node (lf 10847144912193109418018) (lf 138551887888456) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8707854109071898132676) (lf 8707745983091911983112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16980517057)) (node (node (lf 13490004101) (lf 117658213859356) (lf 13490004101) (lf 13490004101)) (node (lf 35737416622125) (lf 1062934733338279944) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827027) (lf 936838890231824420) (lf 1827027) (lf 1827027)) (lf 3342663)) (node (node (lf 12013723795) (lf 9298239963929923944478) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 1130511268676403222) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 8929278100447367282850) (lf 10939990040)) (node (node (lf 10268893333) (lf 7527136372163099492404) (lf 10268893333) (lf 10268893333)) (node (lf 614467) (lf 1130512371275055172) (lf 614467) (lf 614467)) (lf 1144046262788374758) (lf 1135014321366990912))) (node (node (node (lf 1597579) (lf 9298077831044803428376) (lf 1597579) (lf 1597579)) (node (lf 11141415048) (lf 9371909871923351961676) (lf 11141415048) (lf 11141415048)) (node (lf 7584096337) (lf 7674638245168773726220) (lf 7584096337) (lf 7584096337)) (lf 3293449)) (node (node (lf 42334217805837) (lf 7895981169550786134046) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 1130500272888872972) (lf 16174686381) (lf 16174686381)) (node (lf 8389369933) (lf 891820483057057848) (lf 8389369933) (lf 8389369933)) (lf 3195235)) (node (node (lf 86321931657349) (lf 8265006130714777223212) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548349) (lf 1130512369127571492) (lf 1548349) (lf 1548349)) (lf 7449944167) (lf 1080953531236483100)) (node (node (lf 8117414155484147122316) (lf 8855446060660679245876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 1130534361642156102) (lf 1630279) (lf 1630279)) (lf 13577312604388730732592) (lf 15033720928))) (node (node (node (lf 10000375941) (lf 7895918118056491204636) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307602444) (lf 138554572243056) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 65426780905495) (lf 1062927585304739854) (lf 65426780905495) (lf 65426780905495)) (lf 3260709)) (node (node (lf 783713206178758790) (lf 9371756724247253647390) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 1130485979371716622) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101321431) (lf 936856482417868868) (lf 15101321431) (lf 15101321431)) (lf 3457393)) (node (node (lf 47832446984211) (lf 9298167914032467279916) (lf 47832446984211) (lf 47832446984211)) (node (lf 16980091061) (lf 1130533259983028262) (lf 16980091061) (lf 16980091061)) (lf 1621353597059760200) (lf 1134993975838007326)) (node (node (lf 237593) (lf 123157516910646) (lf 237593) (lf 237593)) (node (lf 57729796874309) (lf 129752774918252) (lf 57729796874309) (lf 57729796874309)) (lf 13724904574675183108148) (lf 6346382606463792283672))) (node (node (node (lf 4765048839) (lf 98966515908636) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 1130485978969063432) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295834777) (lf 7674728322658879438870) (lf 14295834777) (lf 14295834777)) (lf 3211577)) (node (node (lf 106505) (lf 8855355976573503766558) (lf 106505) (lf 106505)) (node (lf 104465887019174) (lf 792718756500865044) (lf 104465887019174) (lf 104465887019174)) (node (lf 942187) (lf 114357128986704) (lf 942187) (lf 942187)) (lf 3506557)) (node (node (lf 6715326495144419672198) (lf 8265060175009817395246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575583) (lf 1130533260654116912) (lf 12953575583) (lf 12953575583)) (lf 132507057627309) (lf 1008901980485435427)) (node (node (lf 1351717) (lf 9371864829330008408128) (lf 1351717) (lf 1351717)) (node (lf 1053954476615417994) (lf 7305586267904576503816) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 14093884496544902398014) (lf 9297870665461944008728)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855256894083166552088) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419399) (lf 9298167929425630068808) (lf 11745419399) (lf 11745419399)) (node (lf 8707854107422429315212) (lf 8707754990291166740488) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175079617)) (node (node (lf 1006739467) (lf 139648446742556) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446959) (lf 85221278908424) (lf 62126769446959) (lf 62126769446959)) (node (lf 2056403) (lf 7674737338654227218470) (lf 2056403) (lf 2056403)) (lf 3375445)) (node (node (lf 46732801122323) (lf 7895990184446622285868) (lf 46732801122323) (lf 46732801122323)) (node (lf 1548443) (lf 1062934734277804054) (lf 1548443) (lf 1548443)) (lf 7047258181) (lf 878296495806578716)) (node (node (lf 253979) (lf 9298023803242437673012) (lf 253979) (lf 253979)) (node (lf 1663171) (lf 138001863475268) (lf 1663171) (lf 1663171)) (lf 1144046262788341934) (lf 13423370312))) (node (node (node (lf 1409359877) (lf 131951596797976) (lf 1409359877) (lf 1409359877)) (node (lf 3020251147) (lf 9298239989218691383372) (lf 3020251147) (lf 3020251147)) (node (lf 1080987069898653896) (lf 936825695286984716) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 3195157)) (node (node (lf 112710479093893) (lf 9371720695450234617886) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466419) (lf 1130511268005314572) (lf 1466419) (lf 1466419)) (node (lf 16980353237) (lf 108858631045176) (lf 16980353237) (lf 16980353237)) (lf 3211625)) (node (node (lf 117110136316053) (lf 8265042159511796252716) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389140541) (lf 1071946881670430756) (lf 8389140541) (lf 8389140541)) (lf 7449927751) (lf 774708756708950046)) (node (node (lf 855771350710796430) (lf 7379562420672666271798) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035945575462789314) (lf 1062963871671484496) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16175194289) (lf 16107724912))) (node (node (node (lf 13221666949) (lf 9371657643955939688476) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 9372081013107238862932) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134423) (lf 7674728321559367811092) (lf 14430134423) (lf 14430134423)) (lf 3211559)) (node (node (lf 95668115988614) (lf 8855256897381701435422) (lf 95668115988614) (lf 95668115988614)) (node (lf 103366241173668) (lf 137998239203342) (lf 103366241173668) (lf 103366241173668)) (node (lf 14967038111) (lf 107760059220036) (lf 14967038111) (lf 14967038111)) (lf 3162487)) (node (node (lf 84023517546404981246148614) (lf 7084369475098456277038) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362592311) (lf 137999850324006) (lf 4362592311) (lf 4362592311)) (lf 16040960235) (lf 783720904101576748)) (node (node (lf 794653) (lf 8855401025763917086774) (lf 794653) (lf 794653)) (node (lf 114912455614661) (lf 138004682162286) (lf 114912455614661) (lf 114912455614661)) (lf 13798700558169410289718) (lf 85772107743256))) (node (node (node (lf 13355786375) (lf 8264961085922410414108) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 1130494775062216712) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1843353) (lf 936831192845123606) (lf 1843353) (lf 1843353)) (lf 3350935)) (node (node (lf 663565) (lf 117658348077086) (lf 663565) (lf 663565)) (node (lf 35737953558581) (lf 1130517865612050452) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925349) (lf 129750291808360) (lf 1925349) (lf 1925349)) (lf 3408255)) (node (node (lf 1253401) (lf 138550143057966) (lf 1253401) (lf 1253401)) (node (lf 17114325175) (lf 138000521396272) (lf 17114325175) (lf 17114325175)) (lf 8855504637150434525356) (lf 1008905279020490804)) (node (node (lf 10773348927598900822020) (lf 131954281152576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928820162573) (lf 7674584199774221926408) (lf 59928820162573) (lf 59928820162573)) (lf 1148555359906676926) (lf 94568200896536)))) (node (node (node (node (lf 1335429) (lf 7822284261949826400280) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 131955086458956) (lf 100617059360903) (lf 100617059360903)) (node (lf 62127843418185) (lf 936823497203253256) (lf 62127843418185) (lf 62127843418185)) (lf 3219847)) (node (node (lf 13624270987) (lf 9298122869240100470812) (lf 13624270987) (lf 13624270987)) (node (lf 7583834161) (lf 698136016963354636) (lf 7583834161) (lf 7583834161)) (node (lf 9224371956932425629850) (lf 936845484885475376) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424599)) (node (node (lf 46732801187861) (lf 7527082324569524437036) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564827) (lf 137998776582166) (lf 1564827) (lf 1564827)) (lf 7852564549) (lf 864776894858919964)) (node (node (lf 1269907) (lf 8265060178308352278580) (lf 1269907) (lf 1269907)) (node (lf 97926681115943860034904130) (lf 1130534361507938372) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 62129856946225) (lf 954875276826345539))) (node (node (node (lf 4630618117) (lf 9298113859841822457880) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 139652204838996) (lf 15772016811) (lf 15772016811)) (node (lf 64327135043605) (lf 1062926485793112076) (lf 64327135043605) (lf 64327135043605)) (lf 3326231)) (node (node (lf 918828891447050372) (lf 7895990176750040891422) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308936883) (lf 1130517865075179532) (lf 16308936883) (lf 16308936883)) (node (lf 16980353181) (lf 1071971067906097208) (lf 16980353181) (lf 16980353181)) (lf 3342697)) (node (node (lf 7822122132367603810436) (lf 116559775957036) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094009373) (lf 792724804284579878) (lf 4094009373) (lf 4094009373)) (lf 6912794663) (lf 878307491057238046)) (node (node (lf 253981) (lf 9298023804341949300790) (lf 253981) (lf 253981)) (node (lf 1035945575395639430) (lf 138004547862632) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16174948529) (lf 17047249022))) (node (node (node (lf 1543577607) (lf 94568469331996) (lf 1543577607) (lf 1543577607)) (node (lf 6936768500368374268044) (lf 9372081019704308629600) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430150857) (lf 936830093333495828) (lf 14430150857) (lf 14430150857)) (lf 3391789)) (node (node (lf 3288457229) (lf 7822284265248361283614) (lf 3288457229) (lf 3288457229)) (node (lf 103366241058964) (lf 137998239596558) (lf 103366241058964) (lf 103366241058964)) (node (lf 15101321425) (lf 8781587036667273412678) (lf 15101321425) (lf 15101321425)) (lf 3449251)) (node (node (lf 100615985504407) (lf 105564793733166) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228309039) (lf 1130511270421233712) (lf 4228309039) (lf 4228309039)) (lf 68727060930637) (lf 918828892922937388)) (node (node (lf 6510092313) (lf 9371954895824997842998) (lf 6510092313) (lf 6510092313)) (node (lf 114912455614601) (lf 7674476113383164837896) (lf 114912455614601) (lf 114912455614601)) (lf 2089211) (lf 9371648634557661675544))) (node (node (node (lf 11208417415) (lf 7822284264148849655836) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 882790748243132424) (lf 96218744414351) (lf 96218744414351)) (node (lf 761931) (lf 7674593222366639472676) (lf 761931) (lf 761931)) (lf 3547567)) (node (node (lf 5436219401) (lf 9298113863140357341214) (lf 5436219401) (lf 5436219401)) (node (lf 1405154423445291032) (lf 1071941933398343700) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1925351) (lf 3539327)) (node (node (lf 1677910025) (lf 8855446057362144362542) (lf 1677910025) (lf 1677910025)) (node (lf 1581121) (lf 138002668585016) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 13087801408)) (node (node (lf 12148056197) (lf 9371909865326282195008) (lf 12148056197) (lf 12148056197)) (node (lf 100344827939109294114947084) (lf 882780298319167496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2089185) (lf 6641611576436974796824)))) (node (node (node (node (lf 1335431) (lf 9371810764144247308312) (lf 1335431) (lf 1335431)) (node (lf 11879637129) (lf 8855392030659290234956) (lf 11879637129) (lf 11879637129)) (node (lf 7583965261) (lf 6493893502061884063756) (lf 7583965261) (lf 7583965261)) (lf 3482023)) (node (node (lf 5167489035) (lf 6420241643651337650206) (lf 5167489035) (lf 5167489035)) (node (lf 132503030849709) (lf 738675560435449868) (lf 132503030849709) (lf 132503030849709)) (node (lf 8389402717) (lf 8707800048277673082928) (lf 8389402717) (lf 8389402717)) (lf 3408225)) (node (node (lf 86321931657363) (lf 9297969755648862617644) (lf 86321931657363) (lf 86321931657363)) (node (lf 2056371) (lf 137999715598372) (lf 2056371) (lf 2056371)) (lf 15906676901) (lf 10469531676)) (node (node (lf 846763051944411276) (lf 123157382692916) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670172896167502018) (lf 138001997692998) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129722695729) (lf 1135019264605519939))) (node (node (node (lf 9463472261) (lf 9372080980121890029592) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 139652339056726) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295802005) (lf 936826794798612494) (lf 14295802005) (lf 14295802005)) (lf 3490079)) (node (node (lf 2080497671) (lf 7084360459103108497438) (lf 2080497671) (lf 2080497671)) (node (lf 31339638464533) (lf 1130533258238197772) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510338079) (lf 891820486144081988) (lf 6510338079) (lf 6510338079)) (lf 3162479)) (node (node (lf 30238650343447) (lf 9371900847131911159852) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559197) (lf 1130512369261789222) (lf 12953559197) (lf 12953559197)) (lf 130857387475110) (lf 954849988058832926)) (node (node (lf 6509813785) (lf 112162400469046) (lf 6509813785) (lf 6509813785)) (node (lf 40136939708425) (lf 1071986464089030764) (lf 40136939708425) (lf 40136939708425)) (lf 68727329415221) (lf 1135030259721961539))) (node (node (node (lf 2617368583) (lf 8264925057125391384604) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 1130481580922486792) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1761433) (lf 7674584207470803320854) (lf 1761433) (lf 1761433)) (lf 3244337)) (node (node (lf 5435940873) (lf 9371810767442782191646) (lf 5435940873) (lf 5435940873)) (node (lf 65424767508503) (lf 137998239711246) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843409) (lf 1062958371630317638) (lf 1843409) (lf 1843409)) (lf 3391869)) (node (node (lf 118208171532435) (lf 9371810776238875213870) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341871) (lf 1130517867491098672) (lf 8523341871) (lf 8523341871)) (lf 110016824881924623630630988) (lf 1080971124496269356)) (node (node (lf 1351843) (lf 112163071557696) (lf 1351843) (lf 1351843)) (node (lf 13490495625) (lf 639585921796259848) (lf 13490495625) (lf 13490495625)) (lf 14020088513050675216444) (lf 7526983234382605828120))) (node (node (node (lf 9740205143286557491204) (lf 109961632350236) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781442908838841073806) (lf 936833943771676680) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1827037) (lf 7674737337554715590692) (lf 1827037) (lf 1827037)) (lf 3342661)) (node (node (lf 1543675923) (lf 9371909846634584522782) (lf 1543675923) (lf 1543675923)) (node (lf 499755) (lf 1130494776001740822) (lf 499755) (lf 499755)) (lf 1990891) (lf 864780748853870616)) (node (node (lf 3825410069) (lf 7822239241346715402292) (lf 3825410069) (lf 3825410069)) (node (lf 12953559217) (lf 138004682096696) (lf 12953559217) (lf 12953559217)) (lf 132507192090799) (lf 963877535526600768)) (node (node (lf 125906229502117) (lf 9298239982621621616704) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724033677) (lf 1071931485487300616) (lf 114912724033677) (lf 114912724033677)) (lf 2072817) (lf 7084360455804573614104))))) (node (node (node (node (node (lf 155653) (lf 7084369463003828371480) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 139651399532616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8117504253868195217548) (lf 882780301674709000) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1974497)) (node (node (lf 13490135177) (lf 123155772080156) (lf 13490135177) (lf 13490135177)) (node (lf 3288719405) (lf 1130533257969762312) (lf 3288719405) (lf 3288719405)) (node (lf 1827019) (lf 936838890366042148) (lf 1827019) (lf 1827019)) (lf 3375437)) (node (node (lf 14161207443) (lf 9372026940224896368670) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 1130512368188047382) (lf 1564861) (lf 1564861)) (lf 1876069) (lf 10201096216)) (node (node (lf 10268893321) (lf 105565196386356) (lf 10268893321) (lf 10268893321)) (node (lf 680003) (lf 936856485035114564) (lf 680003) (lf 680003)) (lf 9372026984762366017710) (lf 1144021520621748288))) (node (node (node (lf 7158066364012550996100) (lf 9371864807339775852568) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11812520072) (lf 8855446073854818779212) (lf 11812520072) (lf 11812520072)) (node (lf 131955422757064) (lf 936825693676175372) (lf 131955422757064) (lf 131955422757064)) (lf 3326217)) (node (node (lf 95118293049483) (lf 8264916051025648255006) (lf 95118293049483) (lf 95118293049483)) (node (lf 132504104607917) (lf 85221546852364) (lf 132504104607917) (lf 132504104607917)) (node (lf 8389369885) (lf 936856480001851448) (lf 8389369885) (lf 8389369885)) (lf 3309923)) (node (node (lf 99516339658901) (lf 9298023798844391161900) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362575925) (lf 137999715991588) (lf 4362575925) (lf 4362575925)) (lf 7986815079) (lf 1135014318951071772)) (node (node (lf 1302559) (lf 9298167918430513791028) (lf 1302559) (lf 1302559)) (node (lf 12027736550504451858498) (lf 138001997791302) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16175194349) (lf 15033172035))) (node (node (node (lf 11074117765) (lf 8264852999531353325596) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 139654889193596) (lf 97318390292645) (lf 97318390292645)) (node (lf 12617996332616565440534) (lf 7674584206371291693076) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3309861)) (node (node (lf 86871016292486) (lf 7084369466302363254814) (lf 86871016292486) (lf 86871016292486)) (node (lf 99517816152213) (lf 738675560569667598) (lf 99517816152213) (lf 99517816152213)) (node (lf 17114603743) (lf 936856482552086596) (lf 17114603743) (lf 17114603743)) (lf 3482023)) (node (node (lf 47830836371463) (lf 9371954890327439704108) (lf 47830836371463) (lf 47830836371463)) (node (lf 12684992669) (lf 1071947981182058534) (lf 12684992669) (lf 12684992669)) (lf 1621357445551800392) (lf 1135014319085289502)) (node (node (lf 4362313753) (lf 131953610063926) (lf 4362313753) (lf 4362313753)) (node (lf 44535120437257) (lf 129750627434604) (lf 44535120437257) (lf 44535120437257)) (lf 69826975260759) (lf 6641530511643681980440))) (node (node (node (lf 9597689991) (lf 7822230220953321111580) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060943) (lf 738675560167014408) (lf 61026184060943) (lf 61026184060943)) (node (lf 1745049) (lf 882787997316579350) (lf 1745049) (lf 1745049)) (lf 3277113)) (node (node (lf 3288440841) (lf 9298077834343338311710) (lf 3288440841) (lf 3288440841)) (node (lf 104465887019158) (lf 137998641856532) (lf 104465887019158) (lf 104465887019158)) (node (lf 942115) (lf 8781713142954398154832) (lf 942115) (lf 942115)) (lf 3539325)) (node (node (lf 7895918115861830975622) (lf 116559910174766) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114341567) (lf 1071953478740197424) (lf 17114341567) (lf 17114341567)) (lf 139104127393965) (lf 1008901984982138926)) (node (node (lf 29140078338053) (lf 116561118134336) (lf 29140078338053) (lf 29140078338053)) (node (lf 1679437) (lf 7674521149379438624776) (lf 1679437) (lf 1679437)) (lf 14093884496544365527102) (lf 9371657641756916432920)))) (node (node (node (node (lf 1106053) (lf 9297978751853001097240) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 9371954905720602493000) (lf 15503581351) (lf 15503581351)) (node (lf 8707854109071898083468) (lf 936823496263729160) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1144052859925168320)) (node (node (lf 9597722763) (lf 9298113862040845713436) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 137997837041672) (lf 7583703087) (lf 7583703087)) (node (lf 1728667) (lf 8707800042780114944038) (lf 1728667) (lf 1728667)) (lf 3391829)) (node (node (lf 29139004497941) (lf 8264925065921484406828) (lf 29139004497941) (lf 29139004497941)) (node (lf 2056381) (lf 1130533258909286422) (lf 2056381) (lf 2056381)) (lf 7047258149) (lf 783715955829489692)) (node (node (lf 221203) (lf 109963242962996) (lf 221203) (lf 221203)) (node (lf 1728707) (lf 1062957274601717828) (lf 1728707) (lf 1728707)) (lf 1144045712696983726) (lf 1080973874818842696))) (node (node (node (lf 2483101701) (lf 138548666662936) (lf 2483101701) (lf 2483101701)) (node (lf 11745468587) (lf 123159530176596) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 8707800028486463782924) (lf 5839167571) (lf 5839167571)) (lf 3277077)) (node (node (lf 112711552966797) (lf 7527055295275178770462) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 891797947766325260) (lf 3691421747) (lf 3691421747)) (node (lf 14832803997) (lf 1062958370958917688) (lf 14832803997) (lf 14832803997)) (lf 3228009)) (node (node (lf 99516339626117) (lf 7822338316140471222316) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074925) (lf 1130534359360454692) (lf 4094074925) (lf 4094074925)) (lf 7449927719) (lf 783715955963707422)) (node (node (lf 999886538786652302) (lf 7527136373262611120182) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 963880284776317062) (lf 1130534362313244752) (lf 963880284776317062) (lf 963880284776317062)) (lf 132507191877809) (lf 16912769148))) (node (node (node (lf 13221798021) (lf 6420241642551826022428) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 8855446079352376918102) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430036119) (lf 882786897804951572) (lf 14430036119) (lf 14430036119)) (lf 3260711)) (node (node (lf 783713206178758790) (lf 7379562407478526738462) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103366241173652) (lf 882790748645785614) (lf 103366241173652) (lf 103366241173652)) (node (lf 17114587295) (lf 1062957272118689860) (lf 17114587295) (lf 17114587295)) (lf 3252619)) (node (node (lf 87421443301523) (lf 7379517380278345973806) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362592303) (lf 96767425577008) (lf 4362592303) (lf 4362592303)) (lf 1941613) (lf 878297596391964716)) (node (node (lf 6510092317) (lf 9298122883533751631926) (lf 6510092317) (lf 6510092317)) (node (lf 13490512069) (lf 16845291636) (lf 13490512069) (lf 13490512069)) (lf 1024123) (lf 8264843990133075312664))) (node (node (node (lf 10134610055) (lf 9297978754052024352796) (lf 10134610055) (lf 10134610055)) (node (lf 97318524510351) (lf 792718755695558664) (lf 97318524510351) (lf 97318524510351)) (node (lf 1646745) (lf 8707800033984021921814) (lf 1646745) (lf 1646745)) (lf 3375425)) (node (node (lf 5436219405) (lf 123155906297886) (lf 5436219405) (lf 5436219405)) (node (lf 31339772813337) (lf 85222084116500) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990885) (lf 1071986461606002796) (lf 1990885) (lf 1990885)) (lf 3441023)) (node (node (lf 1677910037) (lf 8265096203806836424750) (lf 1677910037) (lf 1677910037)) (node (lf 12819226783) (lf 138000521412656) (lf 12819226783) (lf 12819226783)) (lf 9298240007368015970476) (lf 900827140743299136)) (node (node (lf 12148121765) (lf 138551351017536) (lf 12148121765) (lf 12148121765)) (node (lf 59928551661581) (lf 7305658325498614562824) (lf 59928551661581) (lf 59928551661581)) (lf 2089213) (lf 8855211858086892765208)))) (node (node (node (node (lf 1597573) (lf 7896071238244798824472) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 139651667968076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448841) (lf 1062924286098735112) (lf 5436448841) (lf 5436448841)) (lf 3293443)) (node (node (lf 7453250302387237781643) (lf 9371909845535072895004) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124835161333678124) (lf 698139315498287116) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1810525) (lf 7674728336952530599984) (lf 1810525) (lf 1810525)) (lf 3490135)) (node (node (lf 83418980840616371656237074) (lf 7822230229749414133804) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 2056383) (lf 1130494776941264932) (lf 2056383) (lf 2056383)) (lf 7852564517) (lf 878307490923020316)) (node (node (lf 1269899) (lf 8855355988668131672116) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 138001863573572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 62129856913489) (lf 954875284275494988))) (node (node (node (lf 2483200005) (lf 8855446045267516456984) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (node (lf 12544308438262509879364) (lf 7674584203072756809742) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3359007)) (node (node (lf 918828892453707914) (lf 8264925058224903012382) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282388627) (lf 85221547245580) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 129750291808312) (lf 1826911) (lf 1826911)) (lf 3195245)) (node (node (lf 7822230218758660702340) (lf 123156845821996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389107757) (lf 1130500274633703462) (lf 8389107757) (lf 8389107757)) (lf 16040911047) (lf 918841536971112478)) (node (node (lf 4362330141) (lf 109963377180726) (lf 4362330141) (lf 4362330141)) (node (lf 1646665) (lf 138004682096744) (lf 1646665) (lf 1646665)) (lf 1085498367919390896) (lf 1008922871206674499))) (node (node (node (lf 2617319431) (lf 7895981168451274506268) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486564) (lf 698134917183275016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1843415) (lf 8707800032884510294036) (lf 1843415) (lf 1843415)) (lf 3457325)) (node (node (lf 5435940877) (lf 8265006123018195828766) (lf 5435940877) (lf 5435940877)) (node (lf 1499191) (lf 1062934733740933134) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 936857581929496646) (lf 1843423) (lf 1843423)) (lf 3187075)) (node (node (lf 118208171548823) (lf 8265006131814288850990) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228309023) (lf 891809493645049904) (lf 4228309023) (lf 4228309023)) (lf 68727060930605) (lf 918841537910636588)) (node (node (lf 794689) (lf 109964048269376) (lf 794689) (lf 794689)) (node (lf 13490512009) (lf 8707493781512778776584) (lf 13490512009) (lf 13490512009)) (lf 2056435) (lf 6346391613663047041048))) (node (node (node (lf 13355901063) (lf 8265006121918684200988) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 1130511267736879112) (lf 131403384938639) (lf 131403384938639)) (node (lf 778323) (lf 7674638258362913259556) (lf 778323) (lf 778323)) (lf 3178821)) (node (node (lf 663601) (lf 9371900839435329765406) (lf 663601) (lf 663601)) (node (lf 1405158271937331224) (lf 1130534358286712852) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 1990887) (lf 734172511369134104)) (node (node (lf 3825410071) (lf 9298167915131978907694) (lf 3825410071) (lf 3825410071)) (node (lf 4362543153) (lf 16845176888) (lf 4362543153) (lf 4362543153)) (lf 69826572574827) (lf 954868679756505152)) (node (node (lf 15369412773) (lf 8855446067257749012544) (lf 15369412773) (lf 15369412773)) (node (lf 100344827939109294114897932) (lf 936823494652919816) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2089153) (lf 95667712540696)))) (node (node (node (node (lf 1597575) (lf 109961363914776) (lf 1597575) (lf 1597575)) (node (lf 11879620745) (lf 9298113888429124780108) (lf 11879620745) (lf 11879620745)) (node (lf 62128917192777) (lf 7674485122781442850828) (lf 62128917192777) (lf 62128917192777)) (lf 3547567)) (node (node (lf 3020136461) (lf 7084324430306089467934) (lf 3020136461) (lf 3020136461)) (node (lf 12953460911) (lf 1130493675819008012) (lf 12953460911) (lf 12953460911)) (node (lf 6510321693) (lf 8781587024572645507120) (lf 6510321693) (lf 6510321693)) (lf 3473761)) (node (node (lf 99516071190675) (lf 7084369473998944649260) (lf 99516071190675) (lf 99516071190675)) (node (lf 1400987) (lf 882795697320525860) (lf 1400987) (lf 1400987)) (lf 15369543845) (lf 13087506460)) (node (node (lf 990878240020267148) (lf 131953475846196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7822338331541218279556) (lf 1062958374113345606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 62129722499121) (lf 1135019269370642508))) (node (node (node (lf 10000343173) (lf 6346391615862070296604) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 131956428636256) (lf 59926403915789) (lf 59926403915789)) (node (lf 990909030104334484) (lf 8707800029585975410702) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178789)) (node (node (lf 3154370575) (lf 8264952079822667284510) (lf 3154370575) (lf 3154370575)) (node (lf 64325255864357) (lf 1071941932861472780) (lf 64325255864357) (lf 64325255864357)) (node (lf 8523604055) (lf 936856481612562500) (lf 8523604055) (lf 8523604055)) (lf 3285391)) (node (node (lf 47830836387863) (lf 8265105209906579554348) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980123837) (lf 1130517866820010022) (lf 16980123837) (lf 16980123837)) (lf 13282160193960349040712) (lf 1008895937332641822)) (node (node (lf 532511) (lf 7896125297933001785398) (lf 532511) (lf 532511)) (node (lf 57729796874311) (lf 1130534364192292972) (lf 57729796874311) (lf 57729796874311)) (lf 68727329169461) (lf 1144037461594194016))) (node (node (node (lf 4764852231) (lf 9297942725255005323292) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488437388) (lf 698139315229851656) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1843413) (lf 7305658333195195957270) (lf 1843413) (lf 1843413)) (lf 3424565)) (node (node (lf 401423) (lf 109961766567966) (lf 401423) (lf 401423)) (node (lf 65424633159703) (lf 1130485979774369812) (lf 65424633159703) (lf 65424633159703)) (node (lf 843877) (lf 1062963868517335120) (lf 843877) (lf 843877)) (lf 3416479)) (node (node (lf 100615985488007) (lf 109962840309806) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341855) (lf 96767425970224) (lf 8523341855) (lf 8523341855)) (lf 110016382146554406048989228) (lf 1135001672419401772)) (node (node (lf 1368227) (lf 7822338327135587500096) (lf 1368227) (lf 1368227)) (node (lf 14027399305) (lf 8707529810309797806088) (lf 14027399305) (lf 14027399305)) (lf 14020088513050138345532) (lf 86871619387416))) (node (node (node (lf 10268778631) (lf 112160655638556) (lf 10268778631) (lf 10268778631)) (node (lf 8781505959783715651726) (lf 1130517864806744072) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1810635) (lf 936838889426518052) (lf 1810635) (lf 1810635)) (lf 3162439)) (node (node (lf 82814444134824463330082835) (lf 8855446048566051340318) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 516147) (lf 792718756635082774) (lf 516147) (lf 516147)) (lf 1925315) (lf 864774695835664408)) (node (node (lf 31337759285257) (lf 7896026217641687826484) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115624304816) (lf 16845275192) (lf 106115624304816) (lf 106115624304816)) (lf 132507192058031) (lf 1008911880586788928)) (node (node (lf 8412526040113556504708) (lf 9372081002112122585152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306155323533) (lf 7305793433487435923464) (lf 130306155323533) (lf 130306155323533)) (lf 2072801) (lf 7379508360984463310872))))) (node (node (node (node (node (lf 286725) (lf 7379517368183718068248) (lf 286725) (lf 286725)) (node (lf 10847144912192639614982) (lf 8265105225299742343240) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707800064226900869260) (lf 7674737322161552801800) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1974465)) (node (node (lf 900803497552822404) (lf 131951865233436) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 62125695688749) (lf 1071941932593037320) (lf 62125695688749) (lf 62125695688749)) (node (lf 2056415) (lf 1062939679261524004) (lf 2056415) (lf 2056415)) (lf 3391821)) (node (node (lf 7748434236364146507923) (lf 9372080983420424912926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548467) (lf 1130517865746268182) (lf 1548467) (lf 1548467)) (lf 7315726437) (lf 13087473688)) (node (node (lf 10268876937) (lf 7822284277342989189172) (lf 10268876937) (lf 10268876937)) (node (lf 1614019) (lf 1130517868833275972) (lf 1614019) (lf 1614019)) (lf 1080995317913796782) (lf 918844288233209928))) (node (node (node (lf 1089541) (lf 117657945423896) (lf 1089541) (lf 1089541)) (node (lf 11812503688) (lf 9298167931624653324364) (lf 11812503688) (lf 11812503688)) (node (lf 131956429430988) (lf 7674728317161321299980) (lf 131956429430988) (lf 131956429430988)) (lf 3457297)) (node (node (lf 112710479093899) (lf 8855211861385427648542) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174817457) (lf 137998104985612) (lf 16174817457) (lf 16174817457)) (node (lf 15101305037) (lf 107759119401016) (lf 15101305037) (lf 15101305037)) (lf 3342691)) (node (node (lf 117108525703317) (lf 9371810775139363586092) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362575917) (lf 1062939682415673380) (lf 4362575917) (lf 4362575917)) (lf 7047274567) (lf 1144003926019784732)) (node (node (lf 2080563215) (lf 9371954894725486215220) (lf 2080563215) (lf 2080563215)) (node (lf 12027736542807803314182) (lf 138001997807686) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 132507192107217) (lf 15033983072))) (node (node (node (lf 13221601413) (lf 8855148809891132719132) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 8855446078252865290324) (lf 103915728511141) (lf 103915728511141)) (node (lf 12618104422856248672278) (lf 1062930883168108564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326245)) (node (node (lf 95667109314694) (lf 7527091324072197799966) (lf 95667109314694) (lf 95667109314694)) (node (lf 103915996881045) (lf 747682759824424974) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101321375) (lf 1062957271447568452) (lf 15101321375) (lf 15101321375)) (lf 3195253)) (node (node (lf 47832447049751) (lf 98967723868206) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 1130534359494672422) (lf 16980091053) (lf 16980091053)) (lf 1621357445551784008) (lf 1144003926154002462)) (node (node (lf 6509797401) (lf 138550679928886) (lf 6509797401) (lf 6509797401)) (node (lf 57729259970569) (lf 138004547944556) (lf 57729259970569) (lf 57729259970569)) (lf 69826975162455) (lf 7084252369413516525592))) (node (node (node (lf 10134560903) (lf 7084369465202851627036) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 1130493675550572552) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843401) (lf 7674737329858134196246) (lf 1843401) (lf 1843401)) (lf 3473723)) (node (node (lf 5435924489) (lf 9371864810638310735902) (lf 5435924489) (lf 5435924489)) (node (lf 100617260679318) (lf 1130511268542185492) (lf 100617260679318) (lf 100617260679318)) (node (lf 106994141370981130044981282) (lf 1062963869054238800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359103)) (node (node (lf 7896026202252887867526) (lf 117659421818926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292335) (lf 1130534360165761072) (lf 12819292335) (lf 12819292335)) (lf 9298240007368016167116) (lf 918833285130903604)) (node (node (lf 55528894341157) (lf 117660629778496) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928820162629) (lf 675614717875765256) (lf 59928820162629) (lf 59928820162629)) (lf 115457101795695841518534718) (lf 6715389545532692463640)))) (node (node (node (node (lf 1138821) (lf 7379562404179991855128) (lf 1138821) (lf 1138821)) (node (lf 12282290311) (lf 116561923440716) (lf 12282290311) (lf 12282290311)) (node (lf 1712209) (lf 8707800026287440527368) (lf 1712209) (lf 1712209)) (lf 3162371)) (node (node (lf 11476770955) (lf 8265105201110486532124) (lf 11476770955) (lf 11476770955)) (node (lf 4362477613) (lf 85221278924808) (lf 4362477613) (lf 4362477613)) (node (lf 2056395) (lf 1062940778773151782) (lf 2056395) (lf 2056395)) (lf 3424597)) (node (node (lf 46731190542357) (lf 8855220876281263800364) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564851) (lf 1130534358420930582) (lf 1564851) (lf 1564851)) (lf 7315693637) (lf 878297595318222876)) (node (node (lf 1286299) (lf 112162266251316) (lf 1286299) (lf 1286299)) (node (lf 1613893) (lf 1130533261996294212) (lf 1613893) (lf 1613893)) (lf 1974385) (lf 13690830915))) (node (node (node (lf 4630585349) (lf 139648178307096) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 131955623329876) (lf 11611234443) (lf 11611234443)) (node (lf 8929188018558074372242) (lf 8781587004781436207116) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3162391)) (node (node (lf 774704907278172292) (lf 95668115193886) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282405043) (lf 1130512367516958732) (lf 12282405043) (lf 12282405043)) (node (lf 16980353229) (lf 114356189265976) (lf 16980353229) (lf 16980353229)) (lf 3260777)) (node (node (lf 117108525670533) (lf 7896125292435443646508) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074909) (lf 137999716089892) (lf 4094074909) (lf 4094074909)) (lf 7986798663) (lf 878297595452440606)) (node (node (lf 999903581552459926) (lf 105565330604086) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035937878814244998) (lf 138002668879952) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16175177937) (lf 16912449603))) (node (node (node (lf 1105927) (lf 6641602571436743295004) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 9298240000213807661152) (lf 130304007577741) (lf 130304007577741)) (node (lf 999917328870719638) (lf 7674737328758622568468) (lf 999917328870719638) (lf 999917328870719638)) (lf 3309863)) (node (node (lf 1006739465) (lf 7527136360068471586846) (lf 1006739465) (lf 1006739465)) (node (lf 99517749035156) (lf 1130512367651176462) (lf 99517749035156) (lf 99517749035156)) (node (lf 1843297) (lf 936857581124190278) (lf 1843297) (lf 1843297)) (lf 3277175)) (node (node (lf 100615582834835) (lf 7822239238048180518958) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362592287) (lf 138000520904752) (lf 4362592287) (lf 4362592287)) (lf 68726792478797) (lf 864785697394393132)) (node (node (lf 532505) (lf 8855446061760190873654) (lf 532505) (lf 532505)) (node (lf 110514274869385) (lf 6493884492663606050824) (lf 110514274869385) (lf 110514274869385)) (lf 1040507) (lf 8855139800492854706200))) (node (node (node (lf 11208351879) (lf 7379562406379015110684) (lf 11208351879) (lf 11208351879)) (node (lf 97318524477583) (lf 1130500272620437512) (lf 97318524477583) (lf 97318524477583)) (node (lf 1008923978503880856) (lf 1062931982680129558) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3408193)) (node (node (lf 401417) (lf 8265096195010743402526) (lf 401417) (lf 401417)) (node (lf 35737953542169) (lf 137998642249748) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876163) (lf 129750291873900) (lf 1876163) (lf 1876163)) (lf 3473791)) (node (node (lf 13745439023113) (lf 9371900848231422787630) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325167) (lf 138001863180344) (lf 17114325167) (lf 17114325167)) (lf 9298226494919463764140) (lf 12886237248)) (node (node (lf 11611185285) (lf 139650862661696) (lf 11611185285) (lf 11611185285)) (node (lf 100344237589254090412032012) (lf 7674638242969750470664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17114833121) (lf 9297933715856727310360)))) (node (node (node (node (lf 1138823) (lf 8265006119719660945432) (lf 1138823) (lf 1138823)) (node (lf 11879637157) (lf 7896161338824648720460) (lf 11879637157) (lf 11879637157)) (node (lf 62128917192781) (lf 74774710386696) (lf 62128917192781) (lf 62128917192781)) (lf 3350935)) (node (node (lf 1155085) (lf 8855446047466539712540) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 1130484879725854732) (lf 11879702701) (lf 11879702701)) (node (lf 6510321749) (lf 7674737344151785357360) (lf 6510321749) (lf 6510321749)) (lf 3318163)) (node (node (lf 83418980840614172431630340) (lf 8264952087519248678956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1466539) (lf 792723704772952100) (lf 1466539) (lf 1466539)) (lf 6778560549) (lf 918841536836894748)) (node (node (lf 1946329101) (lf 9298077846437966217268) (lf 1946329101) (lf 1946329101)) (node (lf 97926681115941660810297348) (lf 138001863589956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 62129856913457) (lf 1008918473160097859))) (node (node (node (lf 4630683653) (lf 9298239960631389061144) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 131955757547606) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544200348022960848916) (lf 7674638246268285353998) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3408159)) (node (node (lf 918828892453707908) (lf 9297942726354516951070) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8929043885775664726162) (lf 137998105378828) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510338135) (lf 7674737355146901635140) (lf 6510338135) (lf 6510338135)) (lf 3244397)) (node (node (lf 7822230220957683957892) (lf 8265096202707324796972) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953559221) (lf 137999849816102) (lf 12953559221) (lf 12953559221)) (lf 16040911015) (lf 10940039198)) (node (node (lf 6509813789) (lf 7896107283534492270646) (lf 6509813789) (lf 6509813789)) (node (lf 44535120453701) (lf 16845275240) (lf 44535120453701) (lf 44535120453701)) (lf 7986913395) (lf 1080980471888609364))) (node (node (node (lf 4764803079) (lf 9297933718055750565916) (lf 4764803079) (lf 4764803079)) (node (lf 8707655931444491223180) (lf 1130480481410842632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15101255833) (lf 1062930883168501780) (lf 15101255833) (lf 15101255833)) (lf 3359023)) (node (node (lf 122889) (lf 8855301933377975222302) (lf 122889) (lf 122889)) (node (lf 31339772698647) (lf 1071941932995690510) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305041) (lf 1062958370959196230) (lf 15101305041) (lf 15101305041)) (lf 3219847)) (node (node (lf 100615582834823) (lf 8855301942174068244526) (lf 100615582834823) (lf 100615582834823)) (node (lf 8523341879) (lf 1130512369932877872) (lf 8523341879) (lf 8523341879)) (lf 62129722466349) (lf 11544059948)) (node (node (lf 303139) (lf 7896107289032050409536) (lf 303139) (lf 303139)) (node (lf 14027399365) (lf 639585920856735752) (lf 14027399365) (lf 14027399365)) (lf 2056427) (lf 6420178589958019465240))) (node (node (node (lf 13356032135) (lf 9298023790048298139676) (lf 13356032135) (lf 13356032135)) (node (lf 7010555477762724118670) (lf 891797947497889800) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 778315) (lf 936838887815708708) (lf 778315) (lf 778315)) (lf 3195205)) (node (node (lf 10035389090457404407816) (lf 8265105202209998159902) (lf 10035389090457404407816) (lf 10035389090457404407816)) (node (lf 1405158271937314840) (lf 137998642348052) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 1892547) (lf 878287699444989976)) (node (node (lf 31337759301641) (lf 9371954891426951331886) (lf 31337759301641) (lf 31337759301641)) (node (lf 11806208975238779568176) (lf 129752774836280) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 69826572574767) (lf 954870336271843392)) (node (node (lf 15369281669) (lf 9298167925027583557696) (lf 15369281669) (lf 15369281669)) (node (lf 112713566560397) (lf 74773770469384) (lf 112713566560397) (lf 112713566560397)) (lf 17114734785) (lf 9371729699350954491928)))) (node (node (node (node (lf 1204363) (lf 112160387203096) (lf 1204363) (lf 1204363)) (node (lf 11812520100) (lf 9371900864724097204300) (lf 11812520100) (lf 11812520100)) (node (lf 6510223433) (lf 7674584201973245181964) (lf 6510223433) (lf 6510223433)) (lf 3178761)) (node (node (lf 5167620109) (lf 7527046288075924013086) (lf 5167620109) (lf 5167620109)) (node (lf 16174686383) (lf 747682759690207244) (lf 16174686383) (lf 16174686383)) (node (lf 6241820749) (lf 1062946277002412080) (lf 6241820749) (lf 6241820749)) (lf 3490145)) (node (node (lf 99516339626131) (lf 8264961094718503436332) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056363) (lf 1130511269615927332) (lf 2056363) (lf 2056363)) (lf 129757741613220) (lf 1008895937198424092)) (node (node (lf 990895282651873428) (lf 139650057355316) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8412634141899923931268) (lf 1130533262130511942) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129454063665) (lf 14227767363))) (node (node (node (lf 11074084997) (lf 7084261378811794538524) (lf 11074084997) (lf 11074084997)) (node (lf 90673421184014633310388236) (lf 138553498501216) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1761367) (lf 936826795738136590) (lf 1761367) (lf 1761367)) (lf 3195173)) (node (node (lf 96217938911371) (lf 8855247890182446678046) (lf 96217938911371) (lf 96217938911371)) (node (lf 64325255864341) (lf 1130534357749841932) (lf 64325255864341) (lf 64325255864341)) (node (lf 6376054815) (lf 8707800059272789360708) (lf 6376054815) (lf 6376054815)) (lf 3375473)) (node (node (lf 47832447000599) (lf 8855401020266358947884) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685058221) (lf 137999850209318) (lf 12685058221) (lf 12685058221)) (lf 1621357445551800420) (lf 1008913529518686238)) (node (node (lf 794655) (lf 8265060179407863906358) (lf 794655) (lf 794655)) (node (lf 44535120453641) (lf 138004547928172) (lf 44535120453641) (lf 44535120453641)) (lf 13724936101522781798484) (lf 1135039060579942512))) (node (node (node (lf 2617434119) (lf 6715425576528734748700) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 1130484879457419272) (lf 1433647) (lf 1433647)) (node (lf 15101239449) (lf 1071939182068695062) (lf 15101239449) (lf 15101239449)) (lf 3424567)) (node (node (lf 663567) (lf 7896125284738862252062) (lf 663567) (lf 663567)) (node (lf 93696104730989123407855638) (lf 1130493676355878932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 1071971067906293840) (lf 876645) (lf 876645)) (lf 3441021)) (node (node (lf 118208171532423) (lf 8265042160611307880494) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575607) (lf 138000521297968) (lf 12953575607) (lf 12953575607)) (lf 132507057823949) (lf 1135014320024813612)) (node (node (lf 1400995) (lf 8265060184905422045248) (lf 1400995) (lf 1400995)) (node (lf 936859236700815496) (lf 6124994647185017716744) (lf 936859236700815496) (lf 936859236700815496)) (lf 1139548160517701820) (lf 8264852997332330070040))) (node (node (node (lf 13490004103) (lf 7896125283639350624284) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959783715618958) (lf 85221278810120) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 2056413) (lf 8707800041680603316260) (lf 2056413) (lf 2056413)) (lf 3260743)) (node (node (lf 10134659219) (lf 9298167906335885885470) (lf 10134659219) (lf 10134659219)) (node (lf 516139) (lf 1130500273559961622) (lf 516139) (lf 516139)) (lf 1925283) (lf 878307490654584856)) (node (node (lf 3825410057) (lf 8264961099116549947444) (lf 3825410057) (lf 3825410057)) (node (lf 565315) (lf 16845291576) (lf 565315) (lf 565315)) (lf 140203773485231) (lf 1008913531800387648)) (node (node (lf 1368103) (lf 123158724870216) (lf 1368103) (lf 1368103)) (node (lf 121509793800333) (lf 7674728314962298044424) (lf 121509793800333) (lf 121509793800333)) (lf 2072769) (lf 7527082313574408159256))))) (node (node (node (node (node (lf 548871) (lf 100065759117336) (lf 548871) (lf 548871)) (node (lf 12282355879) (lf 8855446071655795523656) (lf 12282355879) (lf 12282355879)) (node (lf 8707854109071898132620) (lf 891787499989942280) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1843393)) (node (node (lf 1138699) (lf 138548935098396) (lf 1138699) (lf 1138699)) (node (lf 4362477615) (lf 1130534357481406472) (lf 4362477615) (lf 4362477615)) (node (lf 1826971) (lf 1062939679932645412) (lf 1826971) (lf 1826971)) (lf 3440973)) (node (node (lf 1220629) (lf 7527055302971760164908) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 137998776467478) (lf 1548459) (lf 1548459)) (lf 7852597349) (lf 878288799225069596)) (node (node (lf 84122707067016) (lf 8265006135112823734324) (lf 84122707067016) (lf 84122707067016)) (node (lf 1630403) (lf 107762542248004) (lf 1630403) (lf 1630403)) (lf 1144046262788374702) (lf 13423108168))) (node (node (node (lf 872488965) (lf 123155503644696) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 9371954907919625748556) (lf 3154485291) (lf 3154485291)) (node (lf 131956429430984) (lf 7674737324360576057356) (lf 131956429430984) (lf 131956429430984)) (lf 3358995)) (node (node (lf 95118293049477) (lf 9297933719155262193694) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080969475564880044) (lf 882790748511567884) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101304989) (lf 936857579513495608) (lf 15101304989) (lf 15101304989)) (lf 3178857)) (node (node (lf 99516071190661) (lf 7527172396562072010796) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362575901) (lf 1130533259848810532) (lf 4362575901) (lf 4362575901)) (lf 7047274535) (lf 1144021518205829148)) (node (node (lf 86441664369572064459407374) (lf 9298239976024551850036) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 98531217821732469624815622) (lf 138002668781648) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175194321) (lf 16107462768))) (node (node (node (lf 11074183301) (lf 9297870667660967264284) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 9371954912317672259668) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134471) (lf 7305793440084505690132) (lf 14430134471) (lf 14430134471)) (lf 3162407)) (node (node (lf 95668115988618) (lf 8264961087021922041886) (lf 95668115988618) (lf 95668115988618)) (node (lf 846776247694688404) (lf 792718756098211854) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 17114587351) (lf 107759925002308) (lf 17114587351) (lf 17114587351)) (lf 3342709)) (node (node (lf 84023517438318590189256710) (lf 8264952088618760306734) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16980091037) (lf 137999850307622) (lf 16980091037) (lf 16980091037)) (lf 7449976939) (lf 1144021518340046878)) (node (node (lf 532509) (lf 8265096208204882935862) (lf 532509) (lf 532509)) (node (lf 57729796874249) (lf 138004682145902) (lf 57729796874249) (lf 57729796874249)) (lf 69826975031351) (lf 7379400274593406222360))) (node (node (node (lf 11208302727) (lf 7896026204447548293148) (lf 11208302727) (lf 11208302727)) (node (lf 91276186993368266130636814) (lf 747682759421771784) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15101141145) (lf 891795196571336726) (lf 15101141145) (lf 15101141145)) (lf 3522875)) (node (node (lf 401421) (lf 116558836432926) (lf 401421) (lf 401421)) (node (lf 104465886920854) (lf 1130512368053829652) (lf 104465886920854) (lf 104465886920854)) (node (lf 1892581) (lf 1062963869188456528) (lf 1892581) (lf 1892581)) (lf 3383707)) (node (node (lf 7896026205551422750854) (lf 123156980039726) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 96767426068528) (lf 12819292319) (lf 12819292319)) (lf 9298240007368016167084) (lf 12080144436)) (node (node (lf 10773348923200854310916) (lf 123158187999296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388872717) (lf 8781325793804024987656) (lf 44535388872717) (lf 44535388872717)) (lf 17114718431) (lf 7527046284777389129752)))) (node (node (node (node (lf 1204357) (lf 105563317338136) (lf 1204357) (lf 1204357)) (node (lf 15503646887) (lf 123158993305676) (lf 15503646887) (lf 15503646887)) (node (lf 53331750395977) (lf 8781587002582412951560) (lf 53331750395977) (lf 53331750395977)) (lf 3195139)) (node (node (lf 11476787339) (lf 8855401011470265925660) (lf 11476787339) (lf 11476787339)) (node (lf 7583703085) (lf 137997837058056) (lf 7583703085) (lf 7583703085)) (node (lf 1663131) (lf 1062940779444273190) (lf 1663131) (lf 1663131)) (lf 3359063)) (node (node (lf 46732801155093) (lf 7084360466799689891884) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564843) (lf 137998776565782) (lf 1564843) (lf 1564843)) (lf 7315693605) (lf 864780749122306076)) (node (node (lf 1302683) (lf 7896125296833490157620) (lf 1302683) (lf 1302683)) (node (lf 46734412161093) (lf 1071964473856475204) (lf 46734412161093) (lf 46734412161093)) (lf 62129856946281) (lf 13691805772))) (node (node (node (lf 2483134469) (lf 8855392002071987912728) (lf 2483134469) (lf 2483134469)) (node (lf 11745452171) (lf 138552693194836) (lf 11745452171) (lf 11745452171)) (node (lf 1744981) (lf 1062926485121990668) (lf 1744981) (lf 1744981)) (lf 3277079)) (node (node (lf 918820095354028164) (lf 7822203200455068467230) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12148170899) (lf 936833944040112140) (lf 12148170899) (lf 12148170899)) (node (lf 14832738461) (lf 1062963868517138488) (lf 14832738461) (lf 14832738461)) (lf 3309929)) (node (node (lf 117110136348821) (lf 8265060173910305767468) (lf 117110136348821) (lf 117110136348821)) (node (lf 8389107765) (lf 137999716106276) (lf 8389107765) (lf 8389107765)) (lf 7986798631) (lf 864780749256523806)) (node (node (lf 999903581552459918) (lf 8265006136212335362102) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8486466154191170060422) (lf 129752774836328) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507057660081) (lf 17046986878))) (node (node (node (lf 1006706695) (lf 7527046286976412385308) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 9372026976508780085344) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101255893) (lf 891794097059708948) (lf 15101255893) (lf 15101255893)) (lf 3326247)) (node (node (lf 122893) (lf 105563719991326) (lf 122893) (lf 122893)) (node (lf 846776247694688404) (lf 1130517865209397262) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1585320401457348688) (lf 8707800060372300988486) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3342711)) (node (node (lf 87421443301511) (lf 8264961095818015064110) (lf 87421443301511) (lf 87421443301511)) (node (lf 8523358271) (lf 882802294390292528) (lf 8523358271) (lf 8523358271)) (lf 68726792478765) (lf 900827139401121836)) (node (node (lf 794649) (lf 9298167919530025418806) (lf 794649) (lf 794649)) (node (lf 14027399367) (lf 630578718380752904) (lf 14027399367) (lf 14027399367)) (lf 2072827) (lf 9297861658262689251352))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221903) (lf 137997836550152) (lf 131403519221903) (lf 131403519221903)) (node (lf 778333) (lf 1062931983351250966) (lf 778333) (lf 778333)) (lf 3522881)) (node (node (lf 663561) (lf 8855392005370522796062) (lf 663561) (lf 663561)) (node (lf 1405158271937331252) (lf 1130533258775068692) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 1876131) (lf 3506559)) (node (node (lf 31337759301653) (lf 8855401021365870575662) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114325151) (lf 138001997414456) (lf 17114325151) (lf 17114325151)) (lf 9298240007367613317292) (lf 12885450816)) (node (node (lf 15369347237) (lf 8265096213702441074752) (lf 15369347237) (lf 15369347237)) (node (lf 100344827885064449117683724) (lf 8781442887394336833544) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 2089201) (lf 9371720692151699734552)))) (node (node (node (node (lf 1204359) (lf 8855301930079440338968) (lf 1204359) (lf 1204359)) (node (lf 11208532105) (lf 8265096220299510841420) (lf 11208532105) (lf 11208532105)) (node (lf 6510223437) (lf 1062924286769856520) (lf 6510223437) (lf 6510223437)) (lf 3449251)) (node (node (lf 3020005387) (lf 9371954881531346681884) (lf 3020005387) (lf 3020005387)) (node (lf 106114751783085) (lf 698140415009931276) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510321741) (lf 936845486496284720) (lf 6510321741) (lf 6510321741)) (lf 3375457)) (node (node (lf 83418980840616371656237060) (lf 8855247897879028072492) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466523) (lf 1130500274499485732) (lf 1466523) (lf 1466523)) (lf 15906676933) (lf 10940022812)) (node (node (lf 103914386137229) (lf 116560312827956) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115943859833552900) (lf 1130517868967493702) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 62129722695761) (lf 1080976073842098252))) (node (node (node (lf 4630814725) (lf 9372026936926361485336) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 138552827412566) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308438262509879316) (lf 8781442890692871716878) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3473695)) (node (node (lf 1171471) (lf 6715425577628246376478) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 1062934733606715404) (lf 1482805) (lf 1482805)) (node (lf 8523620447) (lf 891820485338775620) (lf 8523620447) (lf 8523620447)) (lf 3309933)) (node (node (lf 1237015) (lf 8855392013067104190508) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 1130511269750145062) (lf 12953559213) (lf 12953559213)) (lf 15503777959) (lf 13087522846)) (node (node (lf 253977) (lf 8855337975369133785142) (lf 253977) (lf 253977)) (node (lf 57729259987013) (lf 16845291624) (lf 57729259987013) (lf 57729259987013)) (lf 68727329415253) (lf 1135023662652096579))) (node (node (node (lf 1543626759) (lf 95667980976156) (lf 1543626759) (lf 1543626759)) (node (lf 8707709976289488486540) (lf 698136016694919176) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761481) (lf 1062930883839623188) (lf 1761481) (lf 1761481)) (lf 3457327)) (node (node (lf 3288457225) (lf 9298023791147809767454) (lf 3288457225) (lf 3288457225)) (node (lf 65424767508519) (lf 1130534357884059662) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843421) (lf 108859436630086) (lf 1843421) (lf 1843421)) (lf 3375485)) (node (node (lf 100615985488019) (lf 9298023799943902789678) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 936845489918836784) (lf 4228243487) (lf 4228243487)) (lf 68726792233005) (lf 13087637548)) (node (node (lf 319523) (lf 9371846814931498893376) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 8707502788712033533960) (lf 114912455598217) (lf 114912455598217)) (lf 2072701) (lf 7084261376612771282968))) (node (node (node (lf 1122313) (lf 9371810766343270563868) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715651750) (lf 1130512367248523272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 680011) (lf 7674728330355460833316) (lf 680011) (lf 680011)) (lf 3293509)) (node (node (lf 1204243) (lf 8855401012569777553438) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 137998642364436) (lf 516157) (lf 516157)) (lf 1892515) (lf 878288798956634136)) (node (node (lf 1677893641) (lf 9298239972726016966702) (lf 1677893641) (lf 1677893641)) (node (lf 12953575601) (lf 138004547862584) (lf 12953575601) (lf 12953575601)) (lf 13503521126143666995246) (lf 963875884313002048)) (node (node (lf 99517413499013) (lf 9371954901322555981888) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323589) (lf 1062924286098341896) (lf 130306155323589) (lf 130306155323589)) (lf 17114603713) (lf 6715425574329711493144)))) (node (node (node (node (lf 1335435) (lf 7822338305145354944536) (lf 1335435) (lf 1335435)) (node (lf 96768164659336) (lf 8855401037858544992332) (lf 96768164659336) (lf 96768164659336)) (node (lf 7583965257) (lf 7674593209172499939340) (lf 7583965257) (lf 7583965257)) (lf 3211529)) (node (node (lf 5167751181) (lf 94568603549726) (lf 5167751181) (lf 5167751181)) (node (lf 12953460909) (lf 792718755963994124) (lf 12953460909) (lf 12953460909)) (node (lf 8389369941) (lf 1071953476257169456) (lf 8389369941) (lf 8389369941)) (lf 3514795)) (node (node (lf 117108525670547) (lf 105564659515436) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150015983770) (lf 891802896575283236) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1892455) (lf 1008913529384468508)) (node (node (lf 990895282651873420) (lf 8265096207105371308084) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8412670170696942895236) (lf 1071965573368102982) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13577312605488510795824) (lf 14362001475))) (node (node (node (lf 13221568645) (lf 86871887822876) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 139653010145376) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 65426781003847) (lf 1062927584633618446) (lf 65426781003847) (lf 65426781003847)) (lf 3227941)) (node (node (lf 96217938911367) (lf 9297969747952281223198) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 137998105493516) (lf 64324987297813) (lf 64324987297813)) (node (lf 8523603999) (lf 8781587035567761784900) (lf 8523603999) (lf 8523603999)) (lf 3408241)) (node (node (lf 47830836371475) (lf 8855446056262632734764) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685058205) (lf 1062940781927301158) (lf 12685058205) (lf 12685058205)) (lf 13282160193960349040712) (lf 1080971123556745246)) (node (node (lf 6510092319) (lf 116560447045686) (lf 6510092319) (lf 6510092319)) (node (lf 57729259986953) (lf 129750291808283) (lf 57729259986953) (lf 57729259986953)) (lf 13724936101522781798452) (lf 5829873772398985314328))) (node (node (node (lf 4764917767) (lf 7084360458003596869660) (lf 4764917767) (lf 4764917767)) (node (lf 26941189316623) (lf 698140414741495816) (lf 26941189316623) (lf 26941189316623)) (node (lf 1745097) (lf 7305793441184017317910) (lf 1745097) (lf 1745097)) (lf 3178809)) (node (node (lf 5436219407) (lf 8265060166213724373022) (lf 5436219407) (lf 5436219407)) (node (lf 855784546461073558) (lf 1130494775867523092) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942181) (lf 114356994768976) (lf 942181) (lf 942181)) (lf 3473789)) (node (node (lf 118209782210711) (lf 7896125293534955274286) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575599) (lf 1062946279485440048) (lf 12953575599) (lf 12953575599)) (lf 139104396091597) (lf 918841538044854318)) (node (node (lf 1466531) (lf 9298077853035035983936) (lf 1466531) (lf 1466531)) (node (lf 13758980235) (lf 7231799291609604079624) (lf 13758980235) (lf 13758980235)) (lf 2089087) (lf 8855148807692109463576))) (node (node (node (lf 10268778629) (lf 116558702215196) (lf 10268778629) (lf 10268778629)) (node (lf 1450033) (lf 137997836943368) (lf 1450033) (lf 1450033)) (node (lf 1810587) (lf 8781587017975575740452) (lf 1810587) (lf 1810587)) (lf 3293511)) (node (node (lf 12013707411) (lf 9371954882630858309662) (lf 12013707411) (lf 12013707411)) (node (lf 417835) (lf 137998776074262) (lf 417835) (lf 417835)) (lf 1990819) (lf 900827138058944536)) (node (node (lf 84122774184073) (lf 8855256909476329340980) (lf 84122774184073) (lf 84122774184073)) (node (lf 581699) (lf 891820488761327684) (lf 581699) (lf 581699)) (lf 140203773452463) (lf 1135012667535679552)) (node (node (lf 10846928735012479320070) (lf 131954818023496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130305886822541) (lf 882780300735184904) (lf 130305886822541) (lf 130305886822541)) (lf 16980517089) (lf 98966247473176))))))
set_option maxRecDepth 524288 in
private def p20554 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x386635785409c1338243274dff85aa0af46bf8df49bcb013463b8de517d200b41e280d5186601b4037806b191231e462c8e1902e237fa6f2cc7700d231e40338c71191201346f24e1d8d2a193270dc483080137961db8de51c330edc2a0424d801600542828c7d0a12093463b83ff0161385e28285409c2b15046c486a6832f092c0cb8dde9c2709841014d91870e0f346c84e1180ea351a33ec37d00be0edc220852d0cfa0522707c17318e938360288149000601e2705c2db1be9382633486b10a79381e1d983cb0a82142463b4e058056009c60e4e0386fe0e9c0a3867d8c5e19f2296c52d08820e9a700cde900aa37fe3578dfd80f20b9e34a862085cb0b9418682e69bf700e46e34d8183aa36026fac1d71be937e60eb82d7040a36742a14df788960eba6fac52700ba08121d4c387075137ce0eb80f902de0b5410281490c9618be35d862e85a301bc1d642cd85a20c14166456f8ade2624199890e8adf0ca41918325123115ae00e80a51a1113a62b784e90ad537c62e584a1013e0fcc2ab823f1bdf1b7c329c6c30ca537b60cd80fd1a1137ae4148419103937a629285409bcf15046f2c6a70da619ec6d44de3844e09a26f0c51b03f5377e04580ac9bbb027c615421386ce0dac1094ddb9bb206dc0e688d49bb3203c0dd87da9baf0d9416f4dcf86fe373a6eac1bd0fa9374e0e781bd0fb537462108419141d341613485cd1a09205633486b08ca320543284dcf874a15126e6c5411b731a9c369867b1b4d322629285271911079e0ea802f0476079a60dc0fd0265306660c8db91836039c61a4dcb811603126e4c08b0181371e04580b09a3b371468e88269b8b074c6e1c1cf101d34760e689e69067326464d858f192d205636d86e88fbb063c68e8490823f047c40a47cb8f9620cc0de87de8f9706dc0e788fa8da3071c3e44671818a08b404582588ccf35e43e5465d860219c433342dd85ba1bac368865c8f9737043e581b10fb937060db81c1108520562558cee8faf36fc40a81d3037a1f5a40acdbf0fba06ec40a4dbf836e073c0e688d2874b1a9c6c483a4833f06340cf4d779aee36f60e981cf03921f126ddcdbb039a06ec0e387be9b7736ec3e281b10fad36ee0db81c1107936e606d80cf184136de04580ae9b6b064c0c680ae9b671b543624db18116030a60cc0dd01d203cc60c4daf83ba08b40114dad85ae08126d5c0190a0136a62988da786fe0e926d2c37f00c20e9a6d1c2ad063d2f5606e8bd48893076c29a85008207040c224842c9b43179c0644d9f8a7e080c6cec5870d4d366e00b801d018536661e383bb14ed365e5bd82b915e9365621986dd0d1b1b443464cfd8b9633f26c9c38507b2364601f839e912b22540d888fa9b1f0d2c1ba4d8d86fa0e4a6c5c37f07453626369867a9b0f07540f34d8581c203bc0768c209b070df428483c10725360615c850b006607a26bfc2f10c8e1b4c32f4d0781fa04c205ac1ad06de0dac06440b38166003405a447186ce341a1f9c3330aae176a0d6c18f03590fbe1f7847107e535f624a84ce9af712842a88cfc9af3073c0e481bd0f7d35de6bb87cb038e20526bbc1c1039a21ca6bac0490735184600486110c1d35ce67d86969ae30a5c6924d6f86da17a26b6c5950a42150a6b5c50b03cd354e1c38d529aa316ac06444df8b92137c2a04007800e00046a84d69855a0b826b3c0490265359631e86609ac71b4c35345e98ba217a26b0c6bb0cc535561c38d549abf0e140ec804b004535766ac85408c531b5431446b98da61ae26adcad715aa12426acc63d0d51355e28d804b073919de34a86768c7b1b5431e4d5588960f3c1d54d5388960f3c1d7464581fe0c7a30ac6150c89024e0c980929aa314242a08d2f0729353e1c383aa9a9b0e1c1d64d4b8a6e09da6a3c3871a8d35262e882130a6a17a26a3c537075935160ed821282c303f40b04cf1894e33c26a1c343033904b6096811f00450676255819c87630e1c1d84d41866e0a7c1bd4d3f870e34f629b83b09a6f063469b4d3b83b614dc1094d35831a34d2315c6bb0c551ad636586b48ceb1b5433a468f8dce1a3a69cc6db0ca11a4e36c86988d231a7c34946178c2e1a42695c18d1a5534de2578d358672067a699c6770d2a190a679c4af19e534ae2588d2a9a63001c000850907261504697c6750daa1aa2696c18f0326030a695c347033d34a62a485668dcb0a6c1bd46198c32167a32dc65b0da21b72360c22b04ed1af627384e90b01186637286e70d79128e30c86c086630cc42514d2799f61b5a692c33706f5348e054819e8ac707740ef831e868b173c1a285630bb9348668783749a3f07ac19e8250835f02fc0d74d1d820606b268dc3890716124268cc42b0889345e03983ac9a2b154c11f44a38946154c2ed4d13855a3446115833d063d343e36c866c9a1b073440d4d0b867e048c67747c7839a071c3e34d09833e066c19f81329a0f063c0a881ac8b1318ec2c3c6d30c8d03262c384f10b11031e0638015019119be37883750c37186c3374d058bc61bb432bc6c30cad340e13486bd0cab1b9c32a4d0181fa008a67fc18f035d33f62cf85db0d7e1b6636d86d88c671b9c31946398dde1a7c31c4cfb8dce1b9267cc37b060a0b8267bc33506f533d619e825299e706340558cf18686067a0cec18d024a0672677c18d0339) (ReplayFast.packedGroup 6 0xa43078067073e26d429b8e5c84ab0954183825a8d930e1c21e83aa8c1f3164638805d136a0ecc7078c7118ea31ec014805d073e01a47288c811bfe310a271c6a90d4e1b54369860f0d92002427185c8936b26d462c4c838a6635324dacc83049a31ec4da8523075a382a4dac029073e0f4c0348d4718e1191e29286471ac637a2362c5171c610e961b28d12873f0e7c63a83a50766390c0148c7502d234f4362465f807e02121d2c65f188631ec63c852506fe26d41d246cf8b461602362c17318b119ee15b81328cbf0e7c0bc8c74849b093463d464f8cd2193a323c1d706fe191c33d8205074e0b4c21e8164873f0e7c63c8c7518f6149436783b3076e31dc21c80291902345c63881851a7a316401d82d51c7e191c369865f05e20adc09980f70d8934f601d86609a2f00a463ec1850076019c0424be987be101a367c6cf18e231d44da8c7b0a4a150435386d30c8e3902367cc750d9e31644da8c7b0a4a0dfc2a086a70da619ec2968c82872700c404f83928d9f00a403386cf043231ca367c9b518f614943678540936b00a463d85030a1238b2367cc7b01fa00a40c2852506fe1a9c35686d30d7619ec33183a7087a05941698e228c6316d422082db0c6117060eb82610b2a367a263c4c71add0e7e63a8c4318f631e42928029073e32042e0818318b203e4362cc830b6a0b6422086318292172471586308b83310c63a802918f631e41db8c7719020af4166803f076617046388dff18b2198603280848b83320c0148c7b18f20edc63b821918e631d464085070b6a0dcc3fc82f50c0a198440086d50b321b1463e85c10a2e10bc6c9467d9b5a0eb66ce8540873f00a41cf8c5903060eb463b8c7918f615ae28485251b990e961d28540875b00a41ec8e46873f31e4014856b18e2019c63c839f0052310c63a80f918f6391c1ec83ac8ad738cc64143ad98ee320c16c867c873f310c63a8c7b00520e7c10c8e6c873f310c07c8c7518f631e42928c73043a392c1d6839f087a380a1d6c0db18650e7e0148083073e320c16c844113690e7e1038dca816b12bc2b5402997d231ec01483b3078a0efc63b8c79070a02d4026805300a231c462c85371bed02d65f48c7b00520f1463b8385077e31e41d986cf087201241cf84e71a2e2fa463d8029078a31dc1c286cf08720ecc024839f1902139c1df8c7918ea02d421e8c8305b239241d68c70816b2fa463d8029078a31dc1c286cf08720ecc024839f0a2e139c28183bf18f202d41d746cf80520ecc5f48c7b078a31dc1df8c79070a1b3c2258e708d9f31d45f48c4302f631ec62c80f91a7a10f4641852305b2052431886690d9e17242da8c809a7b00a41d98c7b17d20efc63c8c75188605ec1e28c7718b239bc1c283af0a6e0882358c6990d171b6c345462183b6088226fc26d1b9500a65f48c7b1ce600a421e844b1906316463a82d902ea137c3348e0c89bf148c26f439586fa0e52014ce73070e2fa469e8c7b18ea320c2918e73005214dc6388dad0c9e19a43588541049b141c64040298c422fa40be8e73070e39946398be918f601e401680291c0a31dc62183cb087235d41d783ff049a02d2310ce73070e2fa463d86230c4219a402680530d62398463846219ce60e1c63d86230c4219a434a86b10c9a39dc0398c830a4636b47038c710a6e0eba73cc1d7040939de31086950c9a188c33486b11ce60e1c63d8c591c7e31c403a8e618a6e0ebc7308c829c7f075c2938e3e9ce731e473b867f0d2a1abc7394e7797d2015463d8e758a4a369a739cc7b1cce3202644c1d71c5e099464444df8d621b3c26f4e0d8c4618c47064e1383ae384a69ec04d00a634f46384e7180e60eaa737cc7b00ea39b66388dff190139ae2938de49cd3142429085950a7d399e2838de89ccb03b45f44e639a5e37a2730c5231c0d205640a86229cbf166429f46a58c9e139433486a49cbb0ecc6a64d179a2e31626f9c05d1be53926029852f1c910eb61c380750759396e0bd82bd1afd1ace36a86b29aff0b5c6bf8dac8ab708e428683eb0ab5396600e80ca9caf191c369865f1c451b1e32785c10cd21b1a720c0611c8138b67168d9318ed37960eb8de49cab13e42c24e5385aa37d2728c1851c9f00ec0424e4d8072392e0738c1c9c9336b42da85c91c56193a402c1731009391e6218c7519020b3415e87fa9c8b0e141cf4e4382f2310a720cdad190518b6369862c9c7f0b541024e31870a01147184e2d887238b463b4e3984d60c7a701ce391c0536b60eb8dac9c7b05f403c455b8a8e156a71dc0f9029138e60d18db09c6f13d427b80229c6b09740624e3386fe0b6c2968df51c3b387433f4e3187fe0e721fec3fd07ea1242717c5291b4d38b62888c809c5719a436746a18daa1a842724e2983ae014c6d6c52f1b59389e2a485689c4b15242c24e2386e60bca710c1d70a5e0b6c1024df583ae14c41024de78872341a6f2c25f0405368612e80ca991319fc70e8202816b379405a8c8917d231d4640806718e2019462c800b002e0b540b98dff1bea310c323818508721b4c099865f056e0bc2644c0d5077e30cc0378c78816b013405a8be900d2019c63c8c711912379a05acc7d01aa03b46198c7300da01bc0358c711912388436986a70a7e16342c78c7f04de368405a80c69c4331643238e0b1905387e1b784cb0359)) (q (ReplayFast.packedGroup 6 0x323c08f8e5100ca086c65982e518de33a464386850a16192431e826f07760edc6738ccb087233b41cd82bb07f207a40178c3084df0b54402411f87b2332c67480091882016c1d9856a810318f40f4400980c608646748c8f19660f443158ccb010200241e083b719ce33647288c571a9e1aac21e8df318dd0026040862b1996086c6438ce9023e30c4017850b19660864004840b04de00ec673858d18ae360432186771b1a0f8c21140818c56332c1d98081001118ae10d8c8719d2142c1e88cb30432323c031862b0766020c1e68cd91c06018410286a705aa37e4637801d0c8d18ae6598ce900c608646478611807e35aa04cc62b0c810026674800906fa047c2848c31006206140c18c57196631bc07c8219191e075c02e8e3f0c9219d430880991b190f4629383ad8432323a004c063010a08646748c8f023e00242938c31003a380c35486a70cea37e41f38cd907a2339a004c11f1862086464785270012339c1f386750d52380a004c11f1862086410d8c87005e142c6478cb300c60eb41e8808319b201846b880090c8e31ba1d6c50b0a4e02141d68c571aba36021d6c17f18de01741c9c2d5075909be017850b191e149c68986a90cea18f41c98d86823f00e4045811f19ce380410c821b191e321c293826f19960f0470a426f9966018c13783b31ad702140b48183030a31bc62b8dff19d909be28585271966018c29f86a90d4e1ab431e8df91ac2360466c8c57079a0214676816902fe0aec17882d518dd092e091833f095e33ba08fc08b00c609bc67585210072383c0428219191e086c6b58cb3190e3874665838505260fe42778dfb1b6e0e6c011824b023d38760318e15076e33640c181851a9e31bc62b843d1be5385601b850b0a7e1aa433a863d1b1a361c1f182331bf5383e045806307660f441eb8cd9199635c46fc84df191d35c62848d709ad7022c0318219191e149c70683b31ad60f5c66c8ccb1bf21a9c6ba4e0d8b1a381e26c84269c0b0fe4214426f84de0312701c21b190e142c2a04d6b80c60f446b58ce69c03018c6b5c59d193a164c675867b84de372a205c03d007600e46438c5718620f9c33c86151b0232ca202c037072a07a4217867a8283101423d840a810f161c6fc8c1d003a35aa004c53100c2075c1bf85871b1237e460e83a7010e05040044df98a6201842c38e35040537de2848e6307cd37d613985351a89348e69183e69be30ab41634231846214026f6c6a90a7515de13185769bc312bc6aa4dc187ca360a1b4c369063d36a602e8e3e9b3f150c4dac6a71b1226d26bfc36f1af7132c67f4d758a1215026b8c6a71bd135ae16981649ac7141c2a043e780620f9a288c5110729355e21c8e449aab0ce46774d5386c206a2678c2d519e1352615981048a8b12bc0cd45438a8a136c2a14d3d898a06aa69dc0691a9d34be1ef8092963f2c7c59084909a4734bc6894d1780b239aa68ac5270405344e284853e9a1314cc1d74cf1936a387460e43e787ce360a63acc751369322628385449903131467f4c7f9036274c0e181d105da21e44fe898b094e0cfc0cf4c7b894e066a63cc06518ef060c0424c758d02193c1014c738a6e0eba638c5271bf131661df8e00988706346f646e78b9635ea36dc18d1a11170629385c08da7141472f439386fa0e4a33ec5270cf914a62948c888d9b014c6bf46c3866637c235dc1db1a911a8e1998d1485270e14149469f85ae392234ec0531cb5156e2c8855a8d2b0184719452d86fe14b2342c0611ca507560ea8d6a8cff073c6e043f38b960fca2f2c4af1a4507a60ea81e887230df41c8439786fa0e5a0d3c189034d07fe0eb81fe874f0dfc1d3420383ae080a100c1d7040106be1b581ae8b9b17342f245e18b9a1782198c5cb066117662e585d88bb7172c2ed45e38b9a178a334c69f0d39188e33486228c271a5430946658d2a19fa312c6c30c49189e36d868481f71b9c07d460d8d761b32004c6d30011139635184e48603199418040fb8c4e03ea004c60d0011184e30980089867016c7174c1d80c237d2168c38705a1084e0ed8212871707646f041e78a1e079a081c38b020526d60308da88dab0e146ba46cb86be35c2355c0731aa9198e0398d528cb306346784105832204121f0c38907c106660c68198833706340cd41a1831a06820fdc1d903f50e6e1c2839a875f0e1c1d742b583be0ad2216c38b085906ae0c781aa8353063c0d445dd8b9e17721cec38507390e661c28398875701d469d439f870a355a1a2c4ad06890a4e1fc839c849b0c5418782e08053093422b802884b7057c10380c6805300a41d58c79073e0184638821918e61b5412d80651c9a0212126c3ab18f20e7c0308c71005208646398c7504b61b5402d8c3306e631ec2928065136a02141d9824d07b237a463b86ab0d5a001c69886cb0d7610bc1f186590cc6310c0b2801d018a09741398c7f0b2a0a4c07382331bf63072621c3ab18f20e7c0308c71005208646398c7506e6096c36a805b18660194169820705de0bcc06282b702f200740998c42936b003400780c5040e05921d1c52506fe38541d146d58052060c12d460f8296008a1d5c60f070e00a412d806508960eaa307c3d300510eb628482058a4e075c1d6820484b700a4307806718b2096c02f8c790a6e35340148c5904b6017c1e98c7884b7) (q (ReplayFast.packedGroup 6 0x8f241ec1c9037a20f26fbc1c90e1d35c665d8c0b077233322d2c5a51c4d321e2588c8684fb12c46b8427984fa0c3c13c4d01867e34021f9c4970cf60fca6fac55f080137b610382e49b63129c6854d718246321e1a38cee8d87089c14186c291b7236c6438d708dcb0d7c3724d71837a27f2643c469190d173625f835b0b8e173235fc6bf0db934561ad84bf0bc53406091819899db1544674c4150c31336625085da991f0a1437745cd828a173431c81a6990f236c0db881a98eb14642ee4c6f844e0a1411f4c5b89420fca618c34703391afe3468436842308446eb462b865e16ec2ec44458c5611121f8c6190b3e11d41f886be982f07ac15782c697d707ac1634be18aea178a203c483080d2f7628b8e4497870dd468785da85830cbc16085d8977f048c16546ef8aea1862348c07b04491876275861c8cf71b8433484ce8c3318642f143f18c4e0fc232dc35d06f50b0632d82c0825f04bc67746478b8e1782315c6910ddd0f861f084908c3b13e42b2457786ba33da26ec4a7033d0ad60398d4e84b7096c15a806100be2f7215ac25b17d601745f0425b80a2014c02a8c5a822b357415d8114813303f40c08164809f01ac680404d8a62080a004c647009e002460b8099009a0144029805518de323c66c853504e60eac12d83b0813302642bb8cd881ff03fc15a409999d2002460b8525077e18746748009182e0efc04c8c870d5e31d426e461d99d2358c67644dd98621372195c06d1be90c060358e5902cd02666748647016e013c2b88009182e2efc5e181e1005615dc66c8055077e02640368c8f043e09fc180862b00f10c06285802b0c3e187431e858703aa07a468a832b044e0c02315c64700d618ac6374099813200240f08647009e022c33d821f04e603122bbc647009e01bc29985768603149c0298d151cf20aac1a882690cae0c026abc2e70d5e37a26a8c06f190514462188510999700b462c4c318012305c1738079005a009c6658dcd186134fe17386af19d7149c2a04ce784ba3542659c43d075132762798e5498af0f5470241478a36051a202c515080931062648cfe978b01141cd4bc18796355a1e8c50b07a11ae61e78d4c8c8f38046204623805a01e22bbc3b108ae3532149c50b0a42165430883d0832f112c1e58c72828f012c722404f809e02663238c30809f33a40048c17009e0ecc1e383bf078a339c66c8ccb008a0fe4149839f0736140c2738c87085e10e43318ced0056315c63782bf02da03e404c81e8809f00240a382250012305c0cb804f1882014c647804d09bd065e0cb8ce9028e321c2858d7119d614840048c1700f20b9c70c41978012305c0cb84dd81de339a0cbc62319b2002460b81710d5631ba0a3cd710012305c0cb8c57028e310402784dd00f205ec65944dd828e31046758ce90a4218741738df70d721abc64e85950a7e13742bb4147832e315c02181d91ae2188c66c838719d2002460b808b00de008c07b8db103462f1469f80790c3a161c3168bc1087a05640a38c6e9a7f002460b805100a631bc64781591a7d2f160048177182d065e3118cd91c02065c6204bc180de03141d8825d0a6e37b20cbc043070e0764037808b004603fc0048c17178a2f046d880c506d603b464e81971c71380600480d5182d37de0048c17009e33a4675861d0b0e085464782651a2935c63118cd90012305c015802d190e332c28d82931ae2339a149c3c9052537b668a8c8e8c4733ac0048c1700aa33a42908da71ae2339c0048c1700aa1a043118ded00f205f46594ded8012305c015802d190e332c6e6c51b07aa0a4a6b8c00901de305a63acc7519650a4e02282929ad710f41d8452b8a56384a6aec2bb0a2607a263bc2ad05c504566b282f08133026408a4c75801205f460b480584ba31d2323c00901c2305a315c00902e2305a004c0091965102e0318c768013002467443d1805e08d46c3411f806a0ae40f4408180ba0b5473c4009801232740408c8f0a4e102c66c806907a6047c315853d0d4e161c1e8805d18de19062258d3a8c57141c67643d18a4e080c13083d088170204647852700c218ac66583d919da141c32083bb19ce102c2c386a71c1a14f2320c62b199633b428383d90102323c03085270a821a9c2c3840a8c57020464782f580c2149c28483b71b9902060048c9d19d202041d983d307b60f6466c8ce7199614942ce8df7186215ac02d8c411c2a191a040c217190e020415d8cec810333a410b8c870a1602043158c568103085c6438ce90102019c6c086411ac20bd40424081807e00f46658081190d191e10b8c8685eb002464e816906e60bd2040c50900ce108c0408d4719b118ae0338c8719d202047284423806e0edc21181e881030ecc1e983d919b2332c6f4803701021aa2308c63d1bd9108e31e86a91bd10eb615c8d8104df359417a411f8b2a0f42004c3ad1966002408f8c57043633a464385271b02142c6ae40098012310402c811f18ae09bc6738cb30846332c01a821b190e145415c81e90c76161c67485271c7e0edc1018c6f19b20994331853319d5108e211821b190d108e08f8c57076632cc67682bd0012310402c80330a2607a431d858719d2102e3088e3f00ca31ba1e8cc8319d509be1d98ce919660eec1e08cd9199601a4308411f823e336403483d31ca1047e0c2803b0432) (ReplayFast.packedGroup 6 0x94406684f10b5a15a20b1c03f00762d3c57083b716a606546968ac700fe06340c7816315f605ac0d287be82c706440c7844b02c50c5e5ad8611153e0c5c01f803d007619dc5a78b1515c22d5c1f386790c2a36045a5431787d22a7a167c5230a81026e3088a9f013a0c6c18485170a3209441f48b67162a2d3c184818d08fe0c5c245803b15c210ec1678431057e218c04d89128c2318445ad809d0c7e2d3c0c981910d6a008c54f838716a60edc33b83e88d6b0274308863f169e143c5ad8a9f0d6a0ecc1db8b5305a2033c56346b583b2076c10f8677831e0f6c46d463f8a2e0f54316c3f7073918465ab80e9153d143e0c881931c6d065e278856c814306441888317031e0b840b3409d813a028454f8197169e00fc1f440cd85a20332204c58f0a7903360668ac6832f028454f8b5f013a065c11d8b15007a0fa60708a6a832f11fc247838d0812028454f8b5f07d60274184831b04ae0fa401e804714d6065c0f88910832f2b840cb8927078a2d6a1f4c47f091e0e3420480a1153e2d7c1f5809d06120c6c12b8225031a213c01d819515c102860508ab701a20fa2230c18f11b50fa66968ad283cf033456941d581d629e2050c09d0142079c073802514a600fc01e8aa716862a64559850d0b320754321863d0cee1aa46e08aaf07b6320c55583b70a4a14fa1d5c5330d71079e0718e14832f06344278111021624ac23087e682631adc33b8d8c81430c6c18880a11a5a09ea050c0a103ce064c0c780d10262032c52b413181c602860f383090636095c04e80a102622d0c0128a9914a6143c6c3863b0b0e065c54e80530a55065e2c88a990a1e00946c3863d0d5218ec3168ab30a4214fc1d983c5077e2a9c5558049032e31cc1d58a93152e10f4169826380a205b471d41e786120c6c12b809d014204c45a181e7031a063c5988a9104c6212c0d8889883cf11fc247809d007e1024184831b04ae02840988b430326063c1f481e70c7e1ad42ad80d101822b2a1f4c03f0326063c58d83eb120e098c0608ac282632d0c594850f1576079c3218677026200fc542848f090e11fc2458193031e035c0658d5a82632aec012848f031a11fc2048b8f07d6213c1cb80e3150a00ec03f8af1021a1f9a050c09d06120c6c12b848f0322063423f81931abe011c20480a1171e2aec57883eb0472065442740a188fe123c0c981911abe102404e83090636095c023803d032606446af802503e2386405080e314e1028611c818d07d614342ad884f12221adc33b8d8d072e044452d83c515d50276184831b04ae123c0c8847f0326184404e81d903c2357c38a802308121d54050823902621d2c55940a188fe123c204831b031a0c4455b8bb91c4609dc59f82610ebe0284386409d8c220c2418d825703220c440c983e916c62d0c3a8874904ee076c011809d0eae2aec2c8875918662aca3abc18d154502765a1818d0e12027455b474996861d240c9818f019606440c98ac503b61d5a5a1cb431c3a2ada5b1c3e90c220c2418d8257091e0644188847f032610241c2802303b609dc5988ac50e922d0c5c18ab6968708d411c8b24958b2b14131825f16852b16247848708fe122c56282611ab52cc60c9818f01950fa630883090636095c2478191062211fc0c9818f16be2a7c5b18b1507d208ec20483850046076c13b8b310e9209940658ac68c230c2418d8257091e064423f81930c222d7c54f8715162a08ec1f48da108110fa658a823b0322064c3a883e907d62d5c5a783850046076c277839d07ae087a38aca9f16be0c2418d8257091e06440c6847f032607646af802308122d3c1f5875301361c525c1ca9d15222a6412f82370e9118465c383090636095c308848f032211fc0c98755046e08e454c81d91abe008c2048e2b17061e3a715cd2d09f613d418d831104ea169c2c2475586120c6c12b87548ea306440c987510ea6008a5c1cb8307d20f945534b83955e0fac5c147558322064c3aa87578eae008a6d0c3850eaa008a5c3c3090636095c0c88193156e2e1c01181d9164a08d43aa4b8786120c6c12b8611175e2cfc1c38b9b00c214c41c28b8b076e2e1c3328da6970f01842988193031e193468b82031b422b4a308c48f032211fc0c981db00460e142048611156e2e1c5928e23842e038c5404b87831a08d4711461188fe123c1c28409070e04c411b850f0ea62e1c5538aab006e2acc2cc8525076e18440ea4b87870a00bc1f58b87046e0e1c1c28b7f0a1e166429281d51c4f18f4354853c82630e1c1c2818d026208e4711c753154702743844131832206345538aab1532143410b8aa314a62acc01683c500aa1664292853f0d521abc33a82e7072a01e4217816902f604c45494c33956e2aec619874b95762adc28283090636095c54f81910622064c54e827704c21d2411b8a9903b2357c0118aa7070e2aac03083b70b811d260c881930e961d240114c338a4214142c681910326076c0118385070e2a9c55583b70a7e1a9c6c48c329c3b08dc54c4e19807a294c70ac193031e035c0618a9098670e1c55583b7186634b4548483d83a620f2709c2070445383e6958041190d05760ac815d004538361c283890801057e1b384c902be06b24f8c4b5096e27c2702c36702a206a2701c4c902a606aa700c4c902a606b2120c36702b606a211ec24105f2)))) (q (q (ReplayFast.packedGroup 6 0x143e2ab850e8a530d0c05582568a2b0d9c18f412f867e04ba289c55119b114462db86a08a1f027c11f44df8542137a271c33f19dd137e04184bf83d60892247c5790af61402245c359191d108e28a8422890f0edc2b540b5801a02d223fc35917c1119e25a8d18859f141c16741938a26064a230c33f177d062e02c8de481f7062c07d416f82de37fa139c4bf04e508ce1aa8232880b01b426f404d80c201321f4c49f0c5500d601a8510825f12ac09743e780922f021edc05f0a590f5e1b08c80879f06342f241af831e06ba1e4c33903390e7e03a8c728717012c1c5431186c23802184c19f1c1e02c2096ccef033e022c096427386b61782132c2071bad08ce25d8646843f05441b382de840b33fc46d41e78cea18f420241d580ca03f40bf8164836714cc2c04193857e07a20b5c2d50409047e1fb856481d7018429440df803636aa06bc0d302f637f432140d38a2a047a066c3c90199032e1e483f7073d02ce05981b3037e1c7a059c713036a1df2050c18d031e0282057c7310e0e072c39e40a181421cc40e38706814306c40dd8712813706340c7883c80fb06340c7871d03621cea02dc07d00b62ea405980af1736015404d8b8b01422c9401b807d076606340c780cb00f219fc232807c81970284592807d175e02bc5cd809b171614541d98d56815f01f402d83cf17510286057803d1502002c02180a0815f2ebc03e805b175202bc059c3db150102be03e805b175202bc1e78b9a815f149404d8b8b0a12038402a809b171600b403e83b3031a064c0c78ab701662b4c0578d2d07c601b46c680c7167e19cc12e80ca81672adc0c6819301ae0f5a04dc07d00b60f545d4407d8136118403e8ad300de018c5cd8a81077e2eba03ec0b31716016c5d4807d019e2ada065c587040502ce0c788db01662a041e28bae8167026c0348b9b076e2eba04dc09b156e34b40678ad281432adc69681e681372ebc02d8ba9031e01f45c5809b00722a041e288da81372ebc02d8ba901362e6c6418bb90a420e1c03e8b8b0a1206440c681930a1e02b4075802305a208cc59f81d915a62c9402c8265006e028204dcbaf031e026c46d407d808a01f204dc05b17520efc1db8a81171600e403ec3f91b69016e0c8819301a62adc06f8385008a026c5cd805b00fa008c065878680fb2ebc0ea80651612019c59f809b17360eec6788b7480b7075406f805b00fa05aa02dc3b301662b4c04d8b9b00b62ebc2928da70d02193c0c781db0e6a2cfc05d82028137037c0698ab7008a07541e680690135075605981d481d706440c981db00ea008a06fc40d08fe123c20080b315a6034c55b8db5007203aa059c0b301bd02860508d8681bf34b40368b3f173614c40308d2d00c62a041de818f100a031a059c0d3156e103406f8b5f0166064c0c7806f052a030206fc0df01a62adc206831b061209fc12980b3891e063423f8193016602b4022840081bf034c55b840d091e064423f81930086037c6af821e81bf034c55b827315a60c4406f8b5e8623010c0c68193062109ce0698ab7008606340c9827307af2d7c188c247015909ce03180f11501087e2008db483ab2b4c075c0d91501034e06980e51501034e0698ad30326063c03180c281a30f0469140cb87762eba04ec46708aa0ea204dc50f1a99015e02b809b01060c240c68311031e0dec6dd409b8136039c04d818f11b6027459881d4813b027402b80d101c60c6c188821f04f6032c075421f813a015c06880e3190603aa0eac0db152106960c6818f1b7503ae5538ab3076e2aaa071c517007e0f5c31640d19a5a034404d80eb01c505ae0c88193070a00fc01140e381a2026c06f8a9081a32abc073809a811305ec15c87fa80af015c044809a8143162410140899566038c53e4057813a0c6c0c883090326028402b808901a2357c128816a81a30ecc64180d1078a0efc0ea40d194ea0edc538405780ae022604d827301a1015e05083b30136015c1f383bf01122aac06581a48113087c247848708fe122c58f8089173d0f9e02b809b14a62a1453180898b2a14842858e2707a1015e05083b3013606440c98d5f07ce294c5428a710b2a14841db8a750196295c0c9819103b20e1c011804714b602246af8a71006214241be86ab1a9e35345468a5f087a14dc02b80f914ce14f416d84e287cf064c0c88d5f01360f140718aa681970c6c1888193031e032c6a582d083ab0eac5bf416b8a2e05aa050c1d50141087e6a3821e84e703c40718aae83ab34b404d81a581ae038c54840d183aa294a050c0a10136294c0ea818f079e236a050c09b14a6028453a80d114ae0694538827315090c5e03085c084e714840c88193031e39a43538d891b4e362c02f843d14be059c70980ca814302740d28a7114a6026c0508a790b3a0c5a050c5a30326063c1d58a750a4a2a341f382730196389452b853500b614b41d38a5f087a0282139c3e900c2016c533827314ad0fa60c8818f0a5a0e9c52f843d1c26059a1f3c6650d5e399c54443178a120f9c33a86a90a76148c54641a594a6026c0c881931abe298c1e882930c7a2a1435481930322357c531850b0a8637a42ce8a7514f20f24641416b87ee16920b1c1d903b60872066c5170c59026e5ad861101362a7c04e831b06120c5c1d9816314d60f141e383bf169e2d5c5a9804b07ee) (q (ReplayFast.packedGroup 6 0x86c0718b8906fa0e1c59e8b730baa174c18985d10632076429782d705c20f3428085030a322ec45da85b503ae2ecc2a386d384ba162a2a3cb3d05ae14bc03482010c9618346b585c883af09842a381d6879b2cf416b831d062614cc13b8bb304c20f4c4a540e3870e2cf45b985d5063a174c189831903b2146c1e68501176e0b8429982d704ee2ecc130894a819b00f42ea85d303b2038c1c38bbf0a36140428f85330da6150c6b6859d177603345d54bbf870e17542e981d9177e140428f85331aea35b45c84bbf8a322ebc2938b41168e16646444baf8da6358c5de40e381c60fdc6b18ba31ac62e7c5c943f78a4a149c59c40e3807a17542e981d9070a146c280851f07ee1b4c5a0854301c6167459d43f7975e01841fb8b7d17730b3c5bd43f78da6358c1ec839d177a2f2c1fb8c710b3a2eb25d7cd6317452ea65cc8b89077229fa5cfc509076e37a25cdc339033115fe2e8857e971f06b446d4a19898a0d840d64979886225e22adc5311b4904c61f580310262156a49bc9370aae28625c5c1c9108919ce1b0867285bb0aac16e4b87853e0cdc32d4b8386d6132c6bf81ad0296191a58dc2e906e91afe1f485bb0d7d297e20b8a5e86a70d4c58d41938066064a5bfc02b0051021e03580868c630184318435586aa25225b1c44b16c5230e461823311b10ebe2358459075d2dd607780dd17b12d9e60880d518792d8e03983ae96bf14dc28045dd868217725adc30d06060b225abc01d001e02c2594c1d316512d4e25885dc8e7b1cf46db4515831e14525a7c497092a276a5a5c73d1b8d0c262588d2b01160c223c9c509062d03ce24b84950f25039e0738d8501d203cc5e64b43867e18ac16582c903b2047259fc4af080118860ec8620832f139c0cb488b8932126c24a888a864f0c9c192832910a90da62e882ad06d121960e48864966305fc0d642af855e046c082489980d601b444c4a1b8932125c24a8a1a8faf13343eb453b802a14ea594c1cf0df92c9600b800b02692c6e25e8145034d1946637865108fd2c5623f8d270a250aa669385da81af00b406b40c1855203042804b098a02004c0fd4afb871607ec28c840095e3029c090819881cf36145e880e717d91c7638e80e901de2f3a38ecc2301c22fca1e7c71d038e1dea06fc00d079d030606f802101811a9664381190d4a3812575c0c503512b8623588da95a7071c4414acb93ce21ce0dd88ea856712bc09082b2908721cc0e381bb108521ce43981b111a519be3378232958f0ca417483e91a1e363a42cc8b303622162562c463126919ce2648672954700e40c34611868618424c8ccf3132108a61f48a2a843f087c1368e04812f08a404b823e856702a40cd426585660992352ce0f0c8d075e0eb86a504010f7e24183de8a5315842944a798b7623b22a4cd290a922a8a316c62d144a25042aa8a4c8c5b29e42a8862c94f329e449f4ac3840e087a55dc18303590aa600f8019018107f617f82a903fa099a55bc01d002e0312559c2e913810b062dd849f021e0b02557c5750b992aae197851283db07b403f8224954f28fc4b3857514752a8e2738582953f0d841bd4a9d853e2a661b08d2485bb04f416e4a9785660b8a549c20705360d8467c42dd86aa171c16e82328afb018c06244ab8afa12aa548c325047d2a36165804705912a2600a800b01612a16010801301591c560f8871489530d0425485dc9503107c4fe4a7d853a182a53cc557144529d611780a51a5d08460ad821094e314642b34a6b841609e2138c2711bad299e0ad8157004516262e985888e7b010402182cc8bcb0dbc33f43cf80160312095c33f02561cf20fec1fd05bd02d6097833f031a12bc12583cf016a17942714a638aa615d45dd4a5f882627f2490c07302c9145615685148b8317044908952847b027c2ab823c94b7087411280671a892486143828312411cd6093873484d30d642ba826894af0d8467f435186a20d644e84a5386c233da0b3c18708b2059a495c4cb1a350fc620c828b06b215d41f8492789ea13ec2c049138906028c0494907876e301244cc2ad05bd218e0d6806b19fd213e19e812b014e0662425c6d7100b33ec11947e79b9606a23eec03901091efe0318dca8f0f0b0c18f475f853e33da3abc03b059915fe1b6857e8eab12ec23f431b89960dbc18d4751855e03f41634615861a19fa094c129059915fe2bf857d0c291d2e2a5823e8e9307cc166473d83e20b1a39ac1f105991c7e18782588e2b049c163470d86de132c34041178826044e1c783ee8007045c00181128c57077c315440788f2101a35dc5611b6d183e0918bea829f053c30746118156184235bc181035907e60fc82cc8d6b06441578d108c8f02fc32341f783ee049c16646819a0219fe67f808b0ac919e626584708cef023c2b2411d823a04ac011467382ba06b21efc3df0ac90c6e35d806d1af50c1e143829112e108c618a8307063608c2327c315060e0b22323c0bd0045190e0d687dd02c918b62a9892e8c570abc0114615867a34442b182b10a01184625781a08bcb047401142318ac608c418f434d869a0d2446345c1850e0a3448545a5869616922dbc19f19de01046e345a58692253a2c4c2b1063d15e603886ba8ad702ec4754565835a33fc03580c48a7700740b2452d89960dbc2f444ab8afe1402096c4ab0259) (ReplayFast.packedGroup 6 0x51a0c5c17b03fe148c0b580531c5219342c382e70d4e097c58581750d9a0adc0c5825b1719062e0ff838b048e038455c417b8a4605ac2c682a10316150c29e83b3078e0f141df8505019605ec2d88b8482f7051c1c582b70d9a05d40bd40cb96762cdc59c80cb1681062e35386ad0d5e161c6b082e71c522be402882d902ea0bc412d82b707162cda012c0e302c205ac18c831305be0094150818b0b522d120c5c02504c2148c0298e2918e2161c1d983c7078a0efc353853d0a06062c15b86cd02ea2c342d58b04831717542e981d903160e2c58485331721009613081ff07261414585802516810e4e291853d0d4e161c13b8e2907262d1213bc27700a619f213bcaf905b205d44db846b10110986291858d03fe09845a08af9168a14141c985410d4e36241ed827687270efc13bc1b3167109862c681ff0a46014c6d685870d4e00945868b0b1c2e0efc0d98b0283ff17542e781fe804b014c6d685870d4e1934173852302ea1b3415b82610cfa01e40708e170a0600940fd8249048e2ae2130c1750d9a0adc0298dad0c9a0b9c12d83b3077e062c0d98b9102a62bcc0b78bc6836717542e881b283171214244844d1702051c2178439031505ae01e8a7f14d22984293816b04ee09d4543853314ee1a54220826084ef382c2c386a70a4e00f429e8507151509d62ea85cf0b1a163c54181ff849229c20b5ce0b0b0e1a9c293803d0baa174c2e881d903ae29cc2848b9f0a7a29dc2c683870a021464541858f0b022a1a071c03d01c62a3c5a4805302d6147c5db8b111b5205d4326858705ce1a9c12d8b9504ea0ecc0a3843903fd096e1e2862282d7014c1c385d50ba607640eb85010a06096c5db816b1621096e5db83c51729038e01e827703ae038c12d4301877e0f145c0425b84b62c441808a7f14d20e4c539430196220c040ba83cd0d0a36a45cc43cd8c9a0b9c03c802d17290c0659e8af916722cdc0ba8509199509de5a4851f007a2edc5478b11174a0efc6d485870d4e09d66b18bca82f705ec21c8ada84c30ecc01e8a7f14c20edc6f98a7314ba10e40a3425f8a0a10220b0c03d0445038e5478ba507722e52040c2d705b62bfa02fcb3515fe2dbc34a8b7c809b0b54588403d8102017c02683b30436085c18583130b9e174407183f7007a021c0b08b6f16722c0c5c08da90a12161c353853d0b1a13641bd860a82c30edc0b040f9974a0edc5ca403d890a1224226803d06160c6428d8147073a10bc21c82cb03f6184407c820196fa2d2458881ff95ee05bc5e540f986160c6416583f706260b7c0c58b3515fe2dbc5718b7b05b6110407c863112f6042c433418b87ee062c57c8b3915be2d1c16c8441057a25ea0c5c2d703162c3c56d8b030a0e0af42da86c71839062e6d4864b0c1a062c2208ba302de2b9a0c5c2d70b9e37cc4e5897b0b9216e457a416196022cdc5b68b511b520b540b98e5682a7146c1f340e380d2020402683b3043600f42428313010a06b4189806906160dec23e83b31ca233bc06684551a75033641e8842810302040264087810e0eec1e08b80810f2e5c1db8b8480bf013402f8081876600f463c405f842e2cf402f8b9904362dcc583868505aa192c6b08b5d16e60dcc0b982f280bf086c5ae8217167a01341d9854700be098412f8bb31aa22b4202fcb3d16e62c1c16a831906260b7c1d9831d0102354413b805e81032cf45b98b0705aa0c6418982df063a09d402fcb5d16e60c2c189837b06e62522026c21b042e0c4c18c80e30b0e017c5b98b3d16ba0204583804d17320f4c5db82e1079a2d8a026c05f01c6161c5b98217167a086c5ae8081160e0184298804d183a062c04340818baa174402e808105aa14ac28f81ff0da62eca02fc0e30b0e086c10b8641019a017c68b852702a62bfc5608b1105ae30741008b0304c20f4c6a88b0c82a7149c0408e0b16f9017e10b80cd01c6362457c815307ee2ce402f8da682a70334242831307a62e3a066c2170436038c32080cd0d5219d40a9851f0a4e05841fb4153842e086c07186410b0e054c22b8d17040639e4043c25d05a6038c6c483011592151c5b7855b087a060c043430181c6161c6c4821b06161214189847d1b5a2b642a3837b174a0dcc2ad843d03aa0c0457b8cef1006020c436867f032a2afa401cd890ab610f4043445782a6085c0718d890a8e369c59c445188960ad20b0c3190626085c17081d7166e2d1c01a8adf089607520a9c2170436038c32080cd0d5a35842c3803d0a8e200c0b0825d02a6018410082d71749054e5a4880306320c4c170830b06f60dcc4a5815302f22b7c0ea845718f1054e2e8815282c3200c18c831305c20c2c2e8837b06e62ccc5a4894b02c2054e0a980831032171c22b881282a7236c4eb880d0b8e054c4ea416180ca05a40bc8adf03aa05840428485062611f4228867f1886341a4a5c9a905e605e44a58ade966701845d282d713520bcc0bc8ae71297115c0ea480396de018459a46418b0e2ccc5a68da915fa2dac16b8c1d16aa151e1e9864081c7086c10b86a701c62d7459985271ac62da2071c6a70436085c1898319019a2dcc59e80e3173201842a3869505ae36b41708b070c9a060c332855b087a07545768b7306160c4c1bd837302f2200a2a3c2170d4e03345db41d78baa174c0ec83850a361402071cbb7042e))) (q (ReplayFast.packedGroup 6 0xf8c02c8b9c813317542e9838716bd01d600380010baa174c0ec8b9917620e1c29b809880d700140038001042a17542e981d90a3e075c035807517322ec41c380998a32140203ac0050a4603c4000821516d501ae035859b0b2e2d72035c06b00e703c45a8406b89b600b41f28d8d0cea1aa42a1803581e22d72002c0070002085401e85d5091a174c23e81d914fe29bc5368a77070e14dc03a81d70a0229cc281851903de07cc1be8a83151616642a186a90cea36cc01a8a87075629ec2008dc107ca00141c8807300d6148c54740738b9e138403985bf14520ebc302882105da277a039c5bb0a9e2442035c6b30a22156201aca6d14fe2a0c2cc8a73091a11f42e785710d7229ec2d9840107ca264c51485bb0721001e04c803d00e629fc29280070cca1abc6b18a8a800f000410a830b06260dec0ec85d30baa00d401e8001042a01cc53f809900d629cc54785090196001c2808b9f0d5a35845368a6f0b9e17441b987810ef21dac3c1846508be11ac21f85c70efa1dd437e82ef0932038a003ca73173e1ab46b0852514da29bc18583130b9e1744107837b06e639d46c580071a6210fc24e89ed0b8e26c417982ef01c705e435f40cb887a0e8a01ac001007a01cc53f806b14e6142404c8525042a29b41bf851903ea07cc5418a8b175e1aa401a8a6107b62a3a01ac675006a29746d9818101fa2a3c09985b5085e16f41c883950a9a0014350406b8132000401e807314fe149410a8a6d14de0c2c18985d10a36075c035820f151e150c3538d891b160dec1b989ad0b8e27b2025c001042a0c2c18c83d500950266000803d00e629fc1d0821506160c641d983b71b3229cc53d804b828e10e4165804a80e701cc0008215004901ce00082150baa174c29283bf00e60e1428d8449013217542e78e170a86163406580e31ada2eac08f8bba81c717542e78b61023e2d62065c59d0b262d9204cc3bf0a4a01546dc407380aa121c5c983bf0a4a0154072406b8baa173c2c6859d0b3229ec08f8a8280bf0f145c24059849e15b2025c38b00960c741858dcd0c7e095a012c0ed16b900061898319004a017c0008059167a0b840358b99176e02640398aec813303f42258181124101ce34e8bb480d7017c0008b3d00b200f45db8e290c9a0b9c02983a100d62e245d4802d1c7901ae000805900be00f41118b3d074217440eb85390b5201ac14a80c880d72edc1c582b702fa1b3202cc001007a29fa000c05f004a00f4111806b013229a453985270a120bd453b80cb0002016452c807319d614f41d982751aa22a1a039c5270d5219d42258073007a0ec42998a8704ea038c3558a7a81c700f40688d8314aa0f8c02182471b8d032e01e80cb0d4e161c6d68a8e819700f417a8a7700e61424293844b151e19f429e83b304ea3424543409980d600f4111805f0132015424383bf00aa2cdc5ca8e291b3a032a04cc06b007a088c02f802501322cdc5c08053172a38a42c386a701960f1c3558b848197149c6388e170b1a07fc5c64099804a017c04c83c50a12032c17386af19d62d22065c02500be02645a4805302fa096a04cc3c50a120c4c18c852305c2150435486a70cea161c7148b39168e01cc01a8adf08960262035c06b01960efc02a80e3168e075c28f80e59b72358a071c06b01960efc0eb851f007a088c02f80e3179626d46b140e3877e015433e8c710a0a141c2c681ff1779032e035803d00be29a4030803d1516141c0658147085e10e452e82bd151e36b42da86c6819701841d9867d151d01ae0eb803d0446017c189831900d629a453b853305c22a3c54382d704ea00f4185831902a6297454582cb057a0e2c150897e80d7075c01e82230b9e032c0358b9d049207fc0cb85af07fe2e5c0728aac80d7032c02f803d04460c2c18c815305960e2c1248b4100d60022065c02501c6141402f803d0446032c0eb851f16722e947048e28819716340ff80cb16722e740298505174a19f41d9814708722b9c34e8ba28197075c29980cb1792163c00440cb83ae14cc0658b4502a62bcc34e8bc681970e342c785930196054c035caef0d3a2ef202fc02500be2db40358b6f01c701cc22583cb1a9d01ae5b9805f16da075c01e8a6f166a014c1df82231b3e147c2e8858d03fe2ddc2c7859716f22dc470b86a70b0e339c101405f966a00f4537802500be2dbc29883b904462dcc0b08b7901d62b24071806b077214c402986a70d5e161c6c48df905ce30741d3801d04b60b4c21e816902c90586284803d14de0ee429880531b9e173c2e8858d03fe2ddc2cb8b7109b2182c14d80c880bf009401e805f14dd038e689858d0b1e07fc5bb405f81de1aac5b84025804a2df401e802514de2cd457f8b7306160c6470585870d4e017c5dc83c5077e2db45b7815305960e2a02fc161004a2dcc59a8aff1c16161c3538527007a29bc150824916ee017c1df8b6f0366097c5bc405f8a0a2cd457f8e0b0b0e1a9c293805f0a7e06cc2c78b78804b058401e80e302d6009459e8b0700a614bc71481750c9a0b9c0c58b89005a01e41d98ba90d9a0adc130817b03f62ed42738cb30d3d0986005804715da1b246f9418b967a05d40bd838b056e1b320bdc24701c22ad2012c16101c605ac18c831305be00940bd81ff03162be45a082d902ea14142c7827710120ecc1e28b3708c6) (q (ReplayFast.packedGroup 6 0x97c3d240578c0e1e94101802119e6015c078814103e6181c3d282cb0c0a09840de82770e661cb439f828b06b215d430c85510bfa02820f9c021066e2a7c14f8020831712dc23f40f180420cdc372802109ea006c078414186be0a5c36040b38536093a010c0b308d600843038605084d04c604184268187126433d8098804302cc23580208167181c0b087a480431e2405980210c0e1e9412381fe816702cc010801b04ea39446f0402182621e24059801307120e1401080ad080611e430387a50036004c010841d03fe02141528c19018a030c1af8aba82631e2405984af067204c400d81f28263181c3d2841d03fd038e19c865a8167181c3d280e3049213ec27680b3031615a2059c0b301c60e1c1c28ccf197a336c1db87850e9e004c01080b11bb902ce07186070f4a006c00980210166180417981ff02620a6c0588c791a56097c1b08aea826304c42a5805702821664419414181c6152c059860105e604c430387a509da004c1c280210f2e1d640a082f1047200a40fd84a90f6a0e3c0588c248167062c059413181c604c40c5c2a505d904c602b8cdd070a32ec0988c97031607fc179c74f0f0a15543c5418b870a32ec0098021043600a4180875307d60bd2098c0b30a9613b400985910f2e1e2c3ac838f046e1ed401484a903f5038e27d84ed070e004c1c280210766062c302856907ba038c0148217043602c41c582f3062e32ec6148131192d0bce02b8c2d193608e417943178a0a004c01080b1070e163c3cb8759013e309c6108317183d0e2e02b8387070a333c6718cbd19b6322c3c98c988603004c010823b05eb02c461442f380ae0e1465f801300421d4c1f580b118590bc611b85990eb1038e2fe8385070e13ec27686050ad2062c0598ccf197a336c65780e319c90bbe2aa848a82631434098418b8c0e062c3d242ed80ae13ec27685b30c0215b2169c29b018907ce7288cee81c70aec21140cb863a0b4a035c3bb078e2fea01ac035172e29dc1e18b8080af015c03587a50c1201ac3d280cb094e06340f98d1b00d61e9406584a70616067c000831d00ae004c01085a70b52168c12980e3016107ce0f9870500d61e94262817a85cf127c215810f0d7d032e02b806b0f4a1824065877083e701ac23487a481e711943d240cb80d61e940e681c708d21bd2035c1f31652118c06580f300d607ce302805682c3073c382406b83e6058425b806a84931e3c207878883e7032c0c5c4170f1d05061c38385081e325c64983b7192901ae26785710d2e33ec03540cb80ae0e241c280cb03e6168c59f40cb80ae032c2d3818a81970724391849900ae17bc39384b7019607cc0a0854b0ac21c24199867b0bb507ce2d380568283015c1c28141150a097c0e982490e25032e1c48385081a032c59f81f284930a8c54c41f383921c6a0b0c0570bde1ec208fc2a91a29032e2d1805680d7178c1a7877080af047c0658057124e179c03584d7049101ae2e881f31a36063402d8161016617b4035416187120e1420084d90491047e493805709f613b42f58566819717cc49340b3823e1ef43ae85550f3502860de874280af249c02b81610491015e38d89270492015c49385d10195015e05084fb09ea161414a80568143249c0e487a5094a02cc2fb80a085a700041294025804a2ea2165c4b709721d1a13bc1bd0e8d09d627d84ed07120e145428403028212b42b342618842105c3cb425f839206f4383424f86720dea124c7a5040717cc1018b28848f108420e878a83ff0e1c1c281fe8407080c1b784cb08d617bc2668427070e0e140d681830f521e2421081ff83fe35c41db820f877e2ff2101c1bd0e6d07fe1c38385196a034466641f3831e07ca0fac36702a231da0f9c5d11255062e256818a83430d1c0d041ef866a06ca0ecc36f1c01075e1b7856483870cbc69083e883670ab416541979ae6133a0c5c389070a37d20bdc1b7039a1cc20b5c6f703761bf202bc01b002636d402b4161831a129c05941538e361dc40e18704823f047c3cb85570eb1047e2a885530ea504561b08c4081e32e1c6a240ed86d63802075c47919dd03966ae8d6505dd038e2528e0c81a30f1448340cb89ae134c68d40b38ba2130c68d40af88620e5a001c19502f2000a04cc3330aa612642ed4075867204b2039c033022901ae05980ae80b300dc1ca404b8a6a162a016c02d02fa316201eca030aea27fa01ac035077a0ee45c2403594f60ed45394025860229dc1db8a72800f366453d83bf172d00165cc8b89076a2e9a000c001000a0ecc7088005000e00f453b8b99078e0f145cb804b170100160128007000208545aa80ed0009009602c8035000a000410a81d90a6e026428c8075004a01ac0768b4d15fa01440ba8543102a096a035c06b00e62d82035c58d0baa1744035407581da198c5ac40738baa17442c6858f0b022d92035c5990b2a16045dd405980b20014000821501da2d4202cc035000e00040ec851b0132012c5cb4035800a000410a81d900d6016403a85370132075c28180350b2e14fc3548675019601ca03ac005000e000410a8074819700b46e04059800a001c000821503b2016428d809900eb03c45aa4059800a000410a80590a3203c45b0405980ea01ac0028007000208542ea85cf03b202645aa8ba3170216746b1802d01a21aa455686751b06) (ReplayFast.packedGroup 6 0xb2418982df090a06b40038025010200b403c8049087204cc00b8e51044100b63fb81b7116d0096000831906160b245be8b11004a08d2003c007030e0f9c2738459075100960008b7d165e0aec5e5400780d2118c1d784e71b2100160008153000e001401f8c79004a05a40c280db07762dbc5d28ae717462c840408072804b001c002803f010a000418c830b000e0014164801700c6058401a80dd01b50036001800106161214189847d11b608145c788630442087402c81830cc2067c00682d30f8e20340e0886c80070094000822500061214189802d03062e3a016c0250006076c015848506262e3c02580671c2200040ff8059005a2a8458b8b55005e142c6f486a90c7a01fc0f4402d83fe016401685950a861aa4079800116320c2c189837b18fd03ce31e8059061611f41498aa51b022a5401d80f31552067c6f340598072102a016c00117422cac2858de90d5218f41e88dcb15790096012800300020c6418582c700f2262a012c00106160c6410c82c90006009401581db000603f4708808700021234242847d0912016458c8b1d163e00b45324059810e050406b808902d62dec5be82cf00b21aa20b5c087057600b454541418ff605045b7842316d905060be8a77084629ca07ec3130632012421c8e4509ce00946b3801701fa0b8c6a24025890a0c4c0c08b8e8007076c0158e1100020c2c242831308fa173c2e883190912000c10c8007004a13642d882c90c160dc40a0804903ce10e40c08e4507360b8c27383f91a8a067c5924141800205041df8b6f16422b9c0be83ac828300045328a6f14ba032e0bc83ac80ab0004246848508fa122458e83b7163d000e02a80671c22000c26c84690cbe0012001c30b06260dec02a8067000601867288078800701540ed802b00c23844002803f019605ec2e785d10c161634001804b0b65000e00280870002173c2e8814117ba1b140b7842f087205ac29e86a90c5218f41e88b1900062b72025c5d50ba2012a030c5cf0ba2182c000831906160b2403385ad00020c741858253090a0c4c23e81f3033e0184487884d039624520f9c0391ca231e467781f283b7076c10c848503b600ac708826d0626173c2e8819509b2001c10242098856080e24f86be83cf10e46b3846d01fa11320edc0130412174c2ea81db041614040f3820300020894728831306160dec00083190592384403c823708d2197c11c4237802638442e985d503b614042e785d10c1616cc28b823884070004112830b090a0c4c23e85cf0ba21364728837b19de182c2d6851d007e31e40f9c1ad0199079e00985d30baa076c1058501040e08242e8832b0d9e0004112830b090a0c4c23e85d10a3a00fc35e86030c0a33fc042818519de03320cac29b14f905be2918521179103ce07e817f0076079a06dcbad16e22c140b78ae881af2e8c15d8b6e81a70b6457c40a18142034c4888551122d034e2ab8553132502864ca89190aaa269a044cb6d05762e4a03fc001169a2c5c15d8b6880f3000403c8b19165a0af456e40799b2e0aec15f8ae280c300040798b17154208ec5b0402b80560154030807900262bb4000831906160b1c0b18b5d16e61214189847d06f633bc1b9817910be1fe40ca807f156a036c0d88ad11172022c0a781ac80f301540008c7d043901860008b2316e6015410e806705722bb40c2800116460ae47278aec80ab0004112402b800201841108485062600ac5c78b7314fe035c29b82d101aa2b42015c0a100e2076c0008b2314fe00ac5b98b9900aa035c044816900f2187c31e8d5d176902265b980d714fe022406940d780022c8c53f802b0b9e17440f985b109b2182c5da817d06e20aec1378d5c81130004185831901ae02241648035809200d2044c00116462dcc1858319058e022206bc00116462dcc185875101fa02260448aec81a7004c53f8b9900aa0004591848506262e2401280d715da03f40708ab50082008c045820480c3080c11b821900022c8c5b98b3d0cc200ec01f8aed1712034c31d8587176e36b40308547173108de000830b06320b240008b2316e608dc15d8bb4846f080c10c8236847300144c54237960e2dcc189831905be2cf411ac2d502e61fda101c1830406121418981ad046a08dc5d380dd15a108de5d38063053a37240748ab4846b080c2428313171e2c1c5d3800116462dcc1858313063206145db82e3058e2bb416c82b9083e25fa101c5b11c0d07fe24283130409017e02f83c7078229ca02fc05f14f5021e000850b0a0e2cb2002c087000907ce0038ba714fe0ef45cc417b96ba2d641dd8b5482d72ad455883bb1559058656783bb1599054e59e8b3907762cea079c00102a603cc5934153846e08d455c40cb80020c7418582510d8a032a0a0c5a30a9101662e78059140103ce11c8a9a81e328e44b28575146900f601e895a80b300dc33a863d00b216ec0f440a18a6e2d8a01ac4390265008601d806502fe0212009c0130f4a074c050401b8d1a1a1a009c46902c21e9407884a7031a008407986fd02f6131468d846502c21e94010801b0026021401a876a81e705843d280f1094e0634010801b002607340b584c51a3603cc04286ff006b136401a40f382c203ca078c02102a500d61c3838500690286010877080af0a2c1ac86ee8043008419b8057053e2a7a02bc0570c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x8162108417143d0806156821e83ff12dc67641e78192327a0efc367023a022c6404195990e01e4695416b804609ea0b0c32905121b9a06bc0d70392077a092c3610992049408a40a9814a02a400240d3844e034a06bc0d703be1e7c0e784590e05054e264811506c234ac643812580f206b206bc71903be08143c681ff040a035c0b48417190e041c6958095032a074c2fe815281af08040b587a3024a035c11a878d096a2e6c04a837d070208da092c0d7046a0df41c08107024a048c10581e7012a077c25a81610f2208de20b83ed0c4e1a64267416183be12d411a837d070610d4345869902c2133c20b87648417077c09281230416041c11a823703a61dca11bc4b506fa0e0c21a868b0d32105c26741e78246049406b81e704171e44105876483cf048c092816b03ce1ecc105876883cf34d423c8125082e08dc0de84b503ce1ce211bc3610d6d035e0b5837d07060dfc3cc87b9082e12d424b8237020e04943db8435032a1a2404a809f0d1e1d6c2218343026e074c0de819f0efe035c3a0423782d61ee411b8b9b03a61dfa11bc16b0f72125c25a841706fa0e0c1bf8381012a0fb4341868f088604dc0e981bd0efe07cc3a0423582d612642508794846301340f9420583fe0814231879d0f5a092c1058766843b0dac01781a88417127c0b042058bfa08060b587a303a61dba0ffc1ff0e05035e1b080d683ff073c0ef402586720d8401241fd80aa07520f9c36101ae35520f3c49506fa0e0c5cd8107086a1ac426741df82d61e8a0d1ce1f1a56321c03c8d7e832b0df41c18381093a006e1f6801b086905ae0b586070edd05ae23481cd0e05058e1d48d4f09ce002c1ce416186fa0e0c1f485bb1b29057625383430cb201e467741538df61dcc6188710829f0cd46d1411d898a01540d640fd868e0c22072c343033d004600881de80f3004403c40258022009203fc01100fd004e008801280e700440394069802201a2033c01100cd0166008805880ab004402a404d80220132025c011009500de008803680670044019402f802200ba011c01100450036008800c800b0044002405d80ba388206bc4790359034e1ac8d0481832d6c59882cc802300440b1401f844e09a2008c011054a034c00f407d893219ec1f4401f81ae1e82008c7a70022054c3d5401180fa007c0a980c1038e1c5c1a180110c16039408e40d383a61db203ec07d031a007c153815304fe00440ca85d106da158c190815d0e9a1dec2a984990842026467e86e10ae219a42638777019712d426740c1803e1db203ec01f01a6053a00fc37902a613f427b84ef06ee01f414d80c102d6158c2c1829f0ace007c395874514c61ca200fc485003d03060a984fd09de030402d829f0acd03060c780cb00fb0a6c0d1837709fa13dc27784ff0182079c0de807d0bee13f427b8583017606c40b08563031a03f456a416182c22b5a03ec0bb09fe13bc27e81a309ee030403e816b0ac6160c3dd857515ad079e30381bd0ec5032e14f80ca83bf02fc05e800500aa09920eecd631ab23572075c0eb0359076e27c856883af0d1c5a9400f801e002c0b240b386be02ca068c3c101a1068617582dc80c3003c030419386ba35a2015c30f00550616431864283070bec0fe417b8666143a015c31d005505be115852882d707740ef85d106c60c7a0b0c5750f5d054e0a9801102bb074c3d041538bfa1db20a7c3cf03a637da0a0c4b700ad04b621683e0823b047439781d30e7504760de81bb0ef503f638587210aea1c9200fc01f0ac903e615582c081cb063c07240f3896e178a072c5d106de158a00cc4b103410046008846900321194042862081b71b7c37186530c362a4417e837481af11a438081cd0ed9034e23480d701a61be206bc1cd03821c3a069c1c70de5032e2a98728816b108441440af87da11dc21a408986d63202043c4cb03ad02061408d8e80ff0ce425384dd00fe33ba012ccff10c60092030c01d002e018203fca1900f20f5a029c50900a634fc12d407981160104009407580de353a027cb7516cd004e009804e80e7004c03a406980262e0a033c0130ce501860098b4280bf004c31540598026047202ac01314cd0136009814e8097004c3524037802612aa019c013016900be0098646805b004c2bf402b802608c2012c0130259008e009848e801b004c0ae4007802636ba002c0130045000e0158003001a0094043800509b2000418985cf0ba20c64110821d0b6210a430582e107c60dc40178007006e2c645bd8ae316da00cc0c98d33015d001e0008221000a087426c85cf0ba216c43058371005e0c6418982e106160b242428021030a39440d6800700d200b402a80d7076e022201bc00106320c2c164847d091210ec03c804b15ba2b7c57a8ae5006e0b5c072404b800205e41d68b13163a2cb416b8978805f00045be8b2f01f201a472880cb15ed00960158003001a001426c800106161214189847d005e00fc10e8c790b6206b462b819f0cce061403d8025000e0802017c00100060882003c08101a62cd2002c00508a200140038b3516922cec57c83c705b229a40348024800f0014003805f00d20094040804d16f90096000831906160b242428313035a0b7c23e8025030a33bc03c885d036222da012c00106320c2c1648485062606b416f80610059001e00083190616) (ReplayFast.packedGroup 6 0x340427180a7014611e402681ab0afa061a1afc1c9110d0d561258b4b1a0105360a68a96820b0c14082417782ee05e40be8bda82ef2fdc0bb8c44869f2fdc65783bd19550cde19b817d02e62f9a19bcbf902e2317200cc347096231d400c432d869e19ba093c4a11785044e46d84110225046e08d812700090226413860701110cae05d85cc82c3349c23f415d846618e41a940898112180c4134089903a203c4138089105237640b0815d06d61fca0b0c5f108320c940b0832a82bb131464081ad02ba1b420f0c1c70f8502264138dd91052203c40e832b0fd20ca428986df0ca6189414886c30fe6022420c80b7013e08f407a81e100ee08841368224865717ec415411f8aea047a006c4c90019033e25085510492033c1f84327905a201c2e3882482231f1440881110ff10c962ba882c864304f409d88c4858b0b141178004863b132c1b786771afd0c662fe84e88627383c60d8c86861f12d451c41b9803e0c3a0dac6930131007e20b81cf003e074c2f9880e803f007c0e781b5105a074c0e484b7101e1f240a983f3105506d602b87e8803f007c0dc87da803f06fc0dc880f003e06e405981b4840f0a742bd8a6a83a3081c11041c586ca368a0dcc1d10372233c00f80b3038a06e441f401f9b8a17cc00f830f839e2072185c1bd039e1f6200fc01f05df073c3f9401f8626371418581cf05de045405b882d02a6015c187818b0dda195c00f82490fd90c3e41a86c30fd50bbe0e7882d096e073c1898057061e0bbc18bc4cd0f950c2e0e7882d0626073c25b805706160bbc0e487cc85df105417743138c0a3712187c1bd0fa50c2e0e487c0836b06d43e442fd882a221216ac5510aaa229a11ac28f0469011e02382fc858b0b1416a4309867a305a0f6c2a103d9007e142801e829f0d740a7411d86ce047206dc32501b50c064d88c5b123504360868984801b00340d64081864a020217ec91f05060a3c4aa42fb8aea27a20fdc9250d862782023c291050e0a34486404399a233741db8cbe803307ec023804300310bc619382f10add014e1e2805285ef11e470d42f583d60b32179c417131908b62138c18832306443224093845a024a178c32f065a21d2176c42113d1095e12b88ce828310840a042eb882e21ea16fc49b092a21fa12bc0bb12a1095612b8255008e001a16ec1eb054233d216cc5510516167a16bc421082e284216ac0010f0d083e6b880d1041e32d2169c34f06b20d52168c0a3014e00320f1c0a303c50b2e20b8a128587277c4ed83e913010a661878863000d039620b89d880af015c0728293839209460de883e81cb094436580e484a3039402b81cf037a11643ea8cf3037a073c3ec84cd0be617f43f187e104b618143e540e5837a074c4678057831e13240af8293068633cc02b836b045633fc0d680bd032a0034053884f03320394023847d04a2096418f82990c3a03fa02bc1cf0596015c18885f31059015e0e782cb052612dc2648361035a056443181150622054c6798343031e181441582d1109e001c33f8d35173611f418f82c30ce2152c3f98deb00ae20a2168c31119e60b443fe880104b61fc2168c3110fe61324012831119e60b4440f825b105d0b4618883e90dae33ec167c18b1051024e051809308f6039207cc2eb01f10b2e22c8dc485830d0c30742bf83920ae60e787c885272a7422c8dbc851312dc0c5841b1ae635f213ac1c910dd09be0f5864f1a3d076e07f81d709d6076a129c1e5049f17f40784133802e002c099423f81aa2fba0f2c0f10bf609d20f1c0a70009035e0f181e501ad08d604f8555047d03c651b8235049e03c413a826f12760a3c3028a4a849f09d4302827501e209bc144825304fe0d7c127829284a703c413782b90392094a15cc27501e209fc155c339153d0a26302828912de0a3c484428985160a0c49e425384a6223a137c27501e209bc144888d066e09fc54f81b111e90a26137827501e20a24149c1bd03922102137ca3304ea1b2c13a8293037a09ba149c27501e20a2613f8a9884f70dac115834304d203ac10e802f009a244c67f40eb8296046407540f1946e03c411ac469046903c651981c9110209d41b880b301e109de10e84810232352213aca3303a62792134c34315e103c64f280f1146507fe6f786a281e3072444081bd03fe03c211dc0a91a6d03c62f980f104d234dc04a8605047503c611a83610c0a03c42578d370566092c6aa80a50cfe046402684830152354c03d826180da11ac102c42715f60882078c6050be613a41028425019203c46718261146907fe0ff826f916233cc46e85f311f2096c30288f684b7105c2a8814083ff08d4679825b079217cc30281ff12be287c50a8a21131e062c69383e884b7097c68081230463028c11841ff81e2259451a8a3906b207fa06bc25b01ad09162578d37056635540528119009a0872121c243048a0c7a134c8b111ba1b0c45042658b0a14b2130c5510aa624b212fc121014e2e6a11ac825039a08d206bc0d709c9096e06b8612846b209411a81c11101094e1478852849315d4123c55108320a2c373859f05f20bdc681417b8506089c0bd4235846a06dc474423b91f223dc45888a10666154c63786510ca611bc36f85da84730a7c0714237978a1b5463d4235841601fc4f2416f853205ba10fc02f14e9082e51981cf1049)) (q (ReplayFast.packedGroup 6 0x21bc43d85fd10a2221c16283f2815b03b410881d300c221bc06585fd0c0a099405640cb803e2182061c2e90659026e188807d0bfa2242030c2df039221fc03080918bde17ac2f981d901e212d400f817b01fe024403e406190fe0184302809a815b01f4443409b80c20c441278061096a17f4061406180c211640f24061803e05ec06584b70856018404d84711c0a054423c84830bf203fc03e83e90b76080c20686dd020e1a34219838d0806022c55180ac82f7074c42f40ff83a621d204dc0ff036a08cc2e386e90dd61b6430b8467026e05ec01983e90bf2216c04d887482f7103400f836b037e152c2af82f10bb60d7a030c0cb096e024426780ff0d2e054467d8ded00c1050623f8a40817f27ac10489e481371ba437886d90c360fa404d886b05d20202030c37d10ad007e030801f0936126405f812f0282073c2fe87ce828301846e240bf80c2007c24a84991b8a17f40e7883080c3007c2498d0b08c60b7a00fc061003e371204dc8550396248a00fc061037a0adc04d80bf04fa092c10381ff028200dc120801f096a05ec34c81ef099d05ee69c81d311ae05ec44d4037849634045448b571a1611e4091833f06da06cc0b38039016208bc3a48589006e17a2103c24b1a02342c23c82b700660dac5a58cfe83ff074c4664141817e06cc0de8061028212dc125827d08b2079423588db083a133c0e98300817f018415b883d0066118c05f873500d102fe03082b7107a00cc1b58e0103ea07fc06581e501fe06d420682330b8e1bac30b82c5063a119c09b81a9035a06fc05e848108f2120c2ae82af017e046c10e81871b2600e420141ff8196079404880ff896a03fc0da41ef83a603920dfc1ad05320bba0dac1d310c905060e988d8819707240e9887680c317cc30282b7028206fc0ff8335040e0dfc12985fd00c2073c065406180c207ba065c0b50196084426786970d3233ec36c828904660ddc40540cb906e20e43f781b50195081e0a082be83ff374c0a0c335056e05043728032828305040de82b70526048c1258b9b012a17cc3028207048207fc47080991139081e05982928283081c68584790702081c12581bd04fa238c15b85f30c0a241448082d5028202cc12042078bfa0d7a0b5c4b705b100ae10a824c80470a743a482070056008c0b58279061a085c16341b382460cfc0d940c38122030c442416b853a05aa162c1c905d5084625b830e83df0cd41b5818f055a08440f782c9151a0b12177c1a9035a377c2034299880e011417b42898fca08cc3f741f183e21d5a0dfc01f048200cc3eb81bd0be6073c3f18d790bfa04bc14c81b90c0a1f7a0dcc4b50842065c3aa401f803e00cc0de88e8803f06fc1208033037218140de801e8227189c2358112803f015c00f85f305110b660e4884885130724144401f80ae0f8c00f849704fa340404a85f303fe240448282d507e10a2641d8849108a0d6410541ff8d86229412d88a8837306f40df8241006607fc0dc42859202241414488f083ff015c2f981ff113a23942fe860511c60b6447041ff849607fa12fc1c9108d07fe0e4883e837306fc12080330c0a06e42fe84cd00ae199c12f87cb03fe34dc04a809883ff073c3e94099844e0a140ff809884bf073c3f041bf84be00cc47481bf13c9097e019825f05f90a6624c849511e109d60de88ce84bf1f5c125883c823f154c199811e848715d40694241806606f445642058932026420d867a82ff342c23e8123031a0cd41ae82ad01c6090c6f840ff832e08ca019c1d3006603fc4a289510706072442b4005956e001207fc03305dd02860c78269068603ac23885e50532066418f852d01fe17bc64e40338142074c0198a9d1305024e12f8093009a354a050c24106e600cc1c280a103922182050c5fd06c2133419c820509d202841c384791aaa34d42db8275084a2a243f38c3b02fe0354606438786c206b42668275084a19fc6158b9b01c205fc606420585560d8418884af056634dc6aa80a50cfe01340fe84831aa611ac2028204870b18141b9c03306d3074c4c142758842266a120c03306e907f60fe81fb8f7e354a036c06d048100ce0fd85f30065030e42880c3110d00ce01981fb03a6132c1b7868104e900ce01985f303f50016047800481230724048431d839221fa019c1fb09960dbc0c78d7f1c3e218c18e8ab7006605941b4833f1b7900ce0dc80331b79082e142837283f7082c0e981c903f60e0c44483830c0a17f4188825308c602441be8d73096a222c26743839a160d9423c838186aa295a192c301099d07ee437827d04960d9419281fb13f50c9622c89f1049609f41b2845901e2048c271847908e20c0419f819d04962d3c07284ce86031a5c34c8cfb0db208cc18089aa841707240e983250bfa082a192c20b039e1f1440c84b10bba17e42a58141102d082e6e181cf04161f243028325103a20ac12d8828864b33cc41587e910520b662a9814084170cd426687d11072181424c883708420b64065820a85b3108434c869b0db2128c04c87ef19e6208c19282d88417082c1bfc37903710df60c5888486f312bc6aa8125033d0dde04c880886eb073c3ff4373896e15d42aa8ce885fb11640dc426585fa21ea048c4211109021e70f814b1afe076426585d1031e12bc23180870122124421684f309f217bc13243658246) (q (ReplayFast.packedGroup 6 0x15c0788d4304d233cc03e8165006602b40838209012628342eb801900ae03c430280e50dd21b645558a2c81cb044c5168233019e2532049c0190126038c057c47108f234d4202814a815b08c45cd407d800205ac00c8cf30002006c0de807d0c0a042a03ec1bd003233cc2eb805701e2126400f807d11ca22ac0dc860511c101f60de80191a86007c03e88f3115e096c30288ee80fb181424c85d70032015c07884b5099e1a5c67d807d037a007c056817f015e240c11989c2815f06f424c85d70032015c07884b5099e1a5c67d801f00fa02b468080950d32189c2a8811715c1000600d886f0bae006402b80f1096a126400f8d4319e602bc13d80eb01e606f420b8000815f00646798d430bae015c078827500660394057400180fa133c000869719f6230a057c07d13c5006e00d85f90c0a27aa00dc1050036221c05781cf105502be25b80191a8633cc02b8a1b04a602bc0b582d7099e1a5c0bd8cfb028225da0bdc1b912d102be00c805704a633cc6a18a1b13f202bc0b281b912ad006e2fe810510de073c4078c87020e34ac04a81bd0032350c679805704a6006c0b28b4f13d206e44a8401b919a11ac00d416584f60062082c01f148617f4082400184f608ac1a1818d02ca22e40918df1000207120b5c6cb0031059614b80e28297054417240b1862202c2089c01f1461044654e8018821f007c4164105803e27b2050c10510dd007e2f780a10ba2052c00f810f031e132c1b780331c3e35fc0d786b5074a00bc02b81f702c9043e0a585f303a61334066801f0fae340404a805703ca12d413e8cf3067a044450d810f015e03ac0798551082a133c08986988297074c05085f302d6052c0bd8019039e1fe20bdc0a1006609ec1ba414b814217cc0a5416b839205ea0a5c1d3037a22e2050c1d30392028203ec4b500f902862f980a110dd04861468291114904460ce87d68143074c2f980a100ae00646e140a18be604440508dc2822317cc0f284b50fae00646798d4301ca03ac03e85eb015d02861b784cb056e174400c827b0141043e0de88d4821b006408681bd0fa61f7c04c86c3012a34dc185410d837a1f82085c421082e2382082c111020a0432037cd4f056a01bc0d441058216043c438401d803a041208dc2fb12a1041608d830881fb15441748bc28187041444a40bf8646030a058c33906fd029619c8378812309044a3401988c606f404881bd017e11ac0528605024203f405285f3092a006400f88db029606f420e80b10b760fa403e86dd08e612dc34682030866041c1c78d55095e2392058c0fd014a17cc00c80b0829706f445e88bf118212dc10240b1816602c2090c1210c0a0292090c0a5003203f42f988db020a048410284b902d504860de825e820b06f45c540fd8bfa0292079c1bd119903ae0de88d0815f06f446b401b91a2232c24b840f071e02bc34c84cf08ea11cc00d40af8c4e1a2c05740c386922c6a052c1bd03a6029205fc01911cd02c614288b4815b22f4460818b0481029600c88ce8123006444f4087851e090a00cc4630031018619180c28033006403085f301490186030801903b2094c25a804d034617cc2f782d7010e01f405f4087803217cc00f8368809b032c0434019815a01340488019016203ac302896306b224c4506820b145903ae00c80a48163292449c8a1d0d8625b2026c019009a094c18880a4809b01840488019003e133421e80a5056612bc02640ad803217f4052c1d313c5024600c8061019603b4129801f007a286c5188091132e0cbc04d81d3014a278c30289bf04661ba436c85db155624da052c0cb0166276a048c01900c2007c517803d819602c200cc06101220064052803d015a03fa05fc1d313d502b605682d703a6181407240ad806612dc24a84cf00fa1a5c67d8233138a11c40a883671c0a11e42db830505c500f6030801901fa380c1298e05190e041c05280910bfa07bc169842b096e125426786970d3233ec345823301e610d44dc838f0bf211ac01e40a580320244052806101da094c25b8495015a026c0e980bf0c0a0b5c267807d0d2e33ec11989c4817f12dc0728324813711c40a8809b08f20484551819a815b018425b801f05e6133c34c86d90166007c0e989890586316c48740a580c2321c70781810159006622c801900c2032c15984af003e13340e980bf009b0ce469b83610c0a355407580a501520f7c02681fd04c2354a05fc0cb006602fc08380cb056612bc2a28cef014a0c0c02681a90fce018c0c3401980c2024400c80ff88b2094a00cc4b70856074c6438107003e006469580cb006612542fe85f9008e0a9c17684cf0d321a2c21b81d707f600a415d8c9081970acc056814b043e0132056c36b043a06b408c80eb09020412048c061015a074c04883111c0603b44f0892512b203f436189fa812302b40308253096a024401980cb059603fa065c1d30195024625a801f059602c404880ff80fa290a058c36b031e173c6438e0f1a56012c1a380b1045e0c7c2fc81da815b018422c84af04a610ac0e980ad0066032c4f68a431aaa041c10140cb8bfa27b2056c24513d9026e238815104ed0206113828106460ba4040866d1a721d2c0eb4091803e2672030c1c910fe0724048831d039201840e980ad0066032c437831110fa224c20b84b70135032e0e98061096a) (ReplayFast.packedGroup 6 0xa7c11140718a6a3514038818708c62c9203dca9d0d96181414f808300f6031c1164093800223fc0d8889680f718140118a9d0186020c46d841f00f61b2c048828b053e372409880010ad630d2048c00110b1014e029806d83d62d6a030c2a105ba1aec68f40538046350470080cc809b000451d404b8002220a01bca5f1ba2288a016c0010b8100ae00089fc8047006407f401f80020c1a00cc01f0056006419f86e4803300ac00f80191a1611e4011836b06aa33fa011c019005636c4680824b16ae2a24016804b003e06cc091833f031a00dc0b3860b1bf6008a016c2b108c10066025802b003e36c4091818d03f23404685884f014611e401680190c1500b60168d6e809709f4015c469000200ac4cc403d80020cbc48e8935128616ec24f80a88057007c05980010096006c015801f00a600f4065816f069a013446388a305d20a34048403d800201b42f7803d137a289c497828d00c100f6000832f094200f448e8943015216ec562406d80020cbc13d85ef037623fc46388df094202a46a18a7880a7000400f805301960d3403681bb0242231c17480918386118c476406d99e6014e000801f00a609ec0368a0f007b0004559803c80db00042eb862d065e24fc48e892f05220ba41a4812680a70004197834d037623ec46388df0522024a025c01f013601b201ec28d0aae027c06d8c5a8057000451e801b0056007c0258053007a17e400081bb0242018446340538002012c00d802b003e09ec2fc804d11f6231c1488060809b06ec00d404b8002007c0258aca805701f42f58056803f11a4000801f009a024413e824b1a1625cc4b08479092600ac459847107060d94386894f12a6242c4ba85c70b4a0ca42ab84bb05521782015c001025e25ac21584bd0376254c2f989750056253c0a285c7088a08ca015cd0b08fa048c19f818d1be2038c015814e809b007c026809700a60e0c0194053800217cc0b480ad0bfa092c68080950c0a02bc02980b1019e15d446f832b137902c600088fb138602ec0ae405380020d4447f89d1149e289c05d83530c6a18dc31386d90c4a195c2518052815f000447e89cf14a2293405d8aae815b00044be88bb134a02ec2e685750c0a268204bc06d012e340468584790c2a1182054c84b0bb1025e00f803280a70a2c20c85510a2603d41f785a105f2014c133404d803e02a419c85fd0be60d7407180970c0a013409182ad1be20854170404d80020f2445d89a5133e268c4d0849f019e047c02640a9803e01b423884791a1600ca036c001159501364c88914806700044cc401f88d200044b38001003e013414380b1000200cc51f401f803e11c423c8e0502a20d9c0364099800228aa019c5ef0065021e0008932809b0004026803280db052c171806d060a372c0cf404d8c0a279a019c0330bae007c04383710c1600041a5804d0cf235fc05b828701022b1c05f866b0caa14b42b88de30132091c5228d43127d02660008a171a8624ba049c4a101f9021e00080330bae007c049860b0792025c043805704661ba436c8228810f00044e889c3010e271a04bc339153e02bc7024093800217cc4f3408180022702019c4690002259c23480010126025c51e85f90002007c6958095190e0464143837100660a9c04c80a9015a0204058c06113810206000894301022742056c06d029502660008347096216dc55380c9084a30dc06e8c9a8067000464381191a560a1c0f1805700c200cc4e040978002007c0d18a3c8127000451e85fd0035007e234801f008f0004475401f837611a400f86050035007e2348001003e011c46988b311f60f242f988ed11fe021e1f484bb02c1011e000801f097a011c4a989710ec20f242f9896b12ea0fa41ad86d70dbe18cc67d8653046609cc68a894f0b8a170c2b9835d01c6053413f8239121600cc11d8961010e050c05c81a6810f154c1978097085608d411e82ff01ae04fc08480fa808f000402383c913cd011e00080bb097a007c1978087003617cc02383e90dae18cc67d83530126274423f89cc81270d74071827f0125011e0008047148d024e00083570312172c36b86e30c6633ec32a81a7026e060c32e8227127e11fc4a140878002007c05d84bd065e006c2f98cf3010e0fa436b863306a608e44e889cd162a26f2043c001148a291c58a8a16803f11a400f407d800228f200fc01f000221ca02fc00112cd00ce0aa820d05c9007e019860508d20004019805f19e6007c25d85fd149a23f44b989410176021a02fc469000200cc00f84bb0bfa289452688fd12e615d4145841906b602ec2e68619139e08e431640478002291404389348067007c019804700be17fc4f5405f8002007c01980470bf227d2023ccf3008e0a9c2ef80c70192046c12b8c36806700cc2fc89ea8067007c23480010976234c4fa89dd12a627cc1ad828b08321bbc2a581d6803f007c01985fd003d015e0008a3e806717cc521401f88d2006e4f3800183a6000200cc1eb05820a84348805e8003072400082b9003602cc00c401b8032006c0008605039e00cc058805719e634dc04a801f0fe602d42eb80f1096a12640cb82ce803f007c3fa883701321fba02bc10f0fe620a4067881c8067073c18b85d71baa0434679830b019e007c0de87e28033073c40780018002006408882508033000400d85d70032)))) (q (q (ReplayFast.packedGroup 6 0x6400d828d038e010c428409180163912047cc0f19ba01dc668404f809e239a023c1b7008d023600c845504a5022e038806f198100ae1e2802a8107104c015407f883e00aa03dc3c3005501e61e0802a80ef0efc0154073877a00aa038c3bb005501be1db802a80d30ed40154067878e00aa030c00d008d014e0b481a4800f17ec0034037806e30e406a8c0a806f03bc5ea4033882200aa012c3dd006600aa003c0070bfa3472002c8990009001e1a085cf00a6001c1b385151c0a0544047889900ce0312003c053000e00dc0128a52806f09f402f400788b2175c034858d04a609f412e828b0bfa00dc2f580710aea171c0f38007054d014e13e8030809f0e3c015c02b13a6013c40d806f038221e2027c5fd0c0a01cc46d860700de21e418880531366013402780b106621b5c67d82330be60182027c06d009d01ce303809080a71164303806d009e01bc43c80b10bfa18142f98091009a018419886d719f61d5402980250cb60c1456188da80df01bc00688da80df274c015c02b08d2343200ac3a909e613c46a78015002e04b2035c44f073501a602685f900f9019e18a8270807700ec19089ba80bf006c02cc1c7009501561e98d3a80830c0c38f40338066083c068806a80770c8409c88dc8067083c01983c3076a301a019cbff077a32da018c04b005f06c402340258536181c02f4013827604f4464400d8be601fc0178361001a13240098311014a0224012815302be02e403d80b301f21d7c04f402f801a029408a801306c213240d6886302a6057c188807f0066097401d85f50af203042748039084a033c33f80df1916031c615802f010a0f6410d83b319ca32f4657802919b600c429381dc8077020c03486c300f500e61458283012d00ce01c800d00fe02940a981150082019c01980130622022402b85f500ed00e6006807f014a054c08a804100ce00cc01d8013062202241b084c910c6057c0928059007217d405c809f01f201ea01cc0c109d200ba009c00d022a01fc0098039006601040334039801a0c44052808902a601fc01c82ab054a03042748177024a00be21280cf005e03846154041817a017a01dc00d0992009403f8098807300341b084c9035a056443180a500fe0ce416881990072039c12a85ad084900e6009807f052e017a019c03b00722e6a017cbd301d23032009c00d022a02dc1b08153014a01fc19c80bb00fa0924026837b05461b0c043400d80fe094c00c809300820d84009825300320034019853b0aca12cc09b807f005e0202020c25300320034019853b00260d8403f85650996015a019c2ab04a6006403f809306c2004c0d684791a6a07ec70f807f054a03240008336805f171c0d082330dd6185c68c8099025e00ca009c29b05550036302807f009a01fc0068cf3010e01fc02a8e1f00ae0a3c02a8d5306c206b40098e1f00fe000425980b701a6017a009c0551aa60d840d684791a6a022c0f98041067200bc009826b0cb5003602a8d5306c206b423c8d35011607cc02083390b6e0034017822b0025003603f8361035a0ce46a984790b6e34d455b800c80ab094c00c833902b601cc52b8479090a34d46aa804100aa023428a8c1b00de117c3ee406f86720d840ad807314ae11e469a837b02ae078c11d82a50632055c0ad823b00fe01cc19c8a5708f234d40f1836106f60a9403785fd018101be19c836104a600640ad807314ae121423c8d351aaa010402a808d0a2a306c0ab823b00fe181412980190112109403c817d08be01bc0614079884a2f5c06e8c0c80e7094c00c815702b608ec044807f032a01cc5cd81e31bf6181403bc0c109d205da039c6050472028c03c815b04a600640ab823b011201cc03b817d0e3901ce03f825302ae056c11d819500e60ce4051836109d203041bd8019019e303401d82190326306a051c15b02ae08ec03f86050849004e1b08339031a028c52b81ad0202004c18f847d1aa9028e1b0833908f212140c88d54801b02ac0518361014e003412980190112078c43184790996355421280cf01ae1b2c06480011961035e1b0800d02fa1b2c064800103fa303a067cdd10099032e2e882ad02d235dc6df812b067e387c6bf8055011e1452063c0c109d23262061c34f005500060008aa68113000404440c1800218b205fc001121502ee0008a0e817300044e840b5800227ba059c001148d02c60008a04815f00044fa40ad80022452054c001130d027e00089a4813700044a04097800224fa04ac00112a5024e00088268123000450440838002289a03dc00114a101a6000894280c30004505405380022572027c0011251010e000802300da2b4c00d4037800221a40e389ae800f01b401180cd03d607d400384cb0e6a0304034831b044100760008a80800f00040f5812900da008c06681f500a6079419e80710976001c13f829505420b4c30583450e6a2d6c3278aa70192109404085e308d6171c376806f0736128c00e8db704b2152c01b80010b3e010c503401d809e2d6c16680210351001e0368023019a07d402981eb000e0bd4137834516b61cf40d481d5097d001e011806d03d6033430584df03da12fc348801d000e018463c8b5b035101c60008897038e27da036cd4100da18143658d4106c62e1c54e829f00460244061828b012615d403d80c7010601c411f8c368107) (q (ReplayFast.packedGroup 5 0x139c0268398805300a401acc01000e0202014c067015600a401a800d009610e4629816d08a231aa01ac02900ce112c006809a8053019c0068047010210f4026844b028e0024635802916fe3844028850b19160b6c02e86490c9618f431781e904c6052415b8c5301ee00d2040c0230097353c04883a8808f011c02580811a9e024627380908157019c0068cbc815302a40388079188d02a662780691895029e109807c8117022c053807900d2335a053ccb900e2331a037c06f18a102960388c6281472f8c5ef807917c9022e66f808b19a501be626806f1891020e1538a5a8003020c000406b80d6000204fc237000102760ef8000812717c4000408d823a0002040c09d000101f6640800080f734f4000406198f6000202fc4c100010166269800080af1344000404d889e0002025c45d0001011e22a80008087180c0004039898a0002018c4d5000100be2538000805b1294000402388b6000200fc6070001007600e801f182201e460a401f805601ec670401d9992300c0338cc2803711a40004019800600462328000801b1364000400788a60002002cc6118ca01bc6344001805a18140038093005a0014025800d000200ba006c02d0bfa00b42f980570022012c016801b00fa00640068030803700e40164019809a0cc436b880501010046002802c801b0c440784007808e07340e0809f009500160468023012606dc03040018002118c002804b000e0704021400780be0016051809280030d9c00d8001000a003400c860b000e0c4c6438d2b1c1e06a409980110fcd0066006815f04a6001400085df034600f40e680cb016a02a417380ae801b00140008d76800b00040af801900bd00061b3818f001a012c0e0804308e238142428001055a15dc19a814f04021c5400240018036003402581c1008638140a886791526007c02680df0002032455b8135030e11ac00e842705ca086464d401b8c0a006c02c800d005b00b402f40a3839a027e006801a810712945f4407f80fe020c508409b98d605c460640998136026403d807917e9026e6518bf3005632b204ccbf100ce329204bcc6900f6318a04accdb00f6304a047c07900563032043c5970b1e023a036ccad194601bc65340438c0e024a01ec82d0be2024a016c0231a39007e016801f009a0a3c01cc06d010d00b6302801f803e00b200cc01904a500b601180cc803f11a401e802d007201b400f402d8c0a00f4021802c803f007c026828b012900e60268039051e02fa01ec09708d20134148801b0be611a404b804d0522006c036828f04fe294c05686e5060a2b0c19d809b0622094c231803c812f11a4076860503ca) (ReplayFast.packedGroup 4 0x2c001801b011205cc002804300fd003e0158c5e8007003400d8089000200440018009804200240bc802880130044000800a80070094000c00d0036001c00480010072000c00781ab035a0dac06f40038046006c0038011009a002400080390006051c00f8e4517ba0e6c2738043002e00b443181af0082020a016c085044208946a2826d014d005e01684eb00720fd41fe8185020610b41b58ab70355000600480110046000401f836700fa051c0e880de80032f741cd808d013a0002004c0230022012c0228e4509d62f74049809f00060134023801f000e006c0218059005e005c04280090d7a366c6ed8011010e00da017c045005e1b6c21683fc808b011402480608097006c025404d803606340c7804b803e36ea023c00700460044025403580f201a4633402b814a0012014c0a900dd009e05180970056019c630400b80da002c03480791951002e65280711941002600680090016302460680711825002e005806700e63352005ccdb00ee333a004c00d0012023c04a4009801600a45d8803500a23844646805b008e1144636800905b60174324864b0c7a18bc035843d00be111c026826307fa051c62a8c2f190a0f9c013850309ce07a46a682b7026501ae0068cdb00ea036461f405180523312005c029198a058c035800b1a9a))) (q (ReplayFast.packedGroup 3 0x843ee80610da1000e00180630036003c09b801f00f63762001c01b00221f7400780030002007c00880070036008c6a7800b0116394404280290a8a07c415e81e10141003e0008011000e01540b9800a80070004008800700360224001802b002e003c0188055002705cc04c400f801e015c00c80030036022400f8011000e008c0298014801f010c00c802b002e00440038003073e006c0448001003e008c0078013031e00e400a4013813205d4172803b002600cc0f28bfd0276013a009c013139204e447b402b80221144001401780020044007800d004d003e001800700a900160028035001d000e00680110002) (q (ReplayFast.packedGroup 1 0x1c0008003003600f42ef8025073e007417283268007002c00180010022001c02a80090009002e00d800700aa007c40780030002004400280650036) (ReplayFast.packedGroup 0 0x1a00040088003004a114401380130022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20554 : (runProg 6 (evenMask 217) (s20554,get4 s20554 0) p20554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h39 h72 h80 h84 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s20554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4987,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z958 u20 20),(R (R Z5766 u39 39) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1971,Z6843,Z1971,Z1971⟩,(R u128 Z3305 128)⟩,⟨⟨(R u84 Z183 84),(R (R Z5166 u39 39) u103 103),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1203,Z6010,Z1203,Z1203⟩,⟨(R u109 Z2318 109),(R Z7543 u122 122),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3651⟩,⟨⟨(R u65 Z446 65),Z5308,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),Z6256,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2521 113),(R (R Z4090 u39 39) u103 103)⟩,⟨⟨(R u108 Z595 108),Z5599,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6536,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2834 u103 103),Z4548⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5027,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),Z5806,(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R u8 Z2050 8),Z6974,(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z3357⟩,⟨⟨Z267,Z5216,Z267,Z267⟩,⟨(R u84 Z1240 84),Z6056,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u45 Z2337 45),(R Z7688 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3767⟩,⟨⟨Z496,Z5459,Z496,Z496⟩,⟨Z1500,Z6368,Z1500,Z1500⟩,(R u49 Z2576 49),Z4174⟩,⟨⟨Z722,Z5643,Z722,Z722⟩,⟨Z1765,Z6588,Z1765,Z1765⟩,(R Z2866 u64 64),(R (R Z4630 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5067,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1121,(R (R Z5833 u39 39) u103 103),Z1121,Z1121⟩,⟨Z2209,(R Z7165 u123 123),Z2209,Z2209⟩,Z3493⟩,⟨⟨(R Z347 u72 72),Z5246,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1330,Z6108,Z1330,Z1330⟩,⟨(R u109 Z2409 109),(R Z7745 u122 122),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3829⟩,⟨⟨Z528,Z5501,Z528,Z528⟩,⟨(R u93 Z1533 93),Z6432,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R (R Z2652 u20 20) u60 60),Z4247⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z5682 u39 39) u103 103),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1830,(R Z6682 u123 123),Z1830,Z1830⟩,(R Z2970 u60 60),Z4906⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5119 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,Z5968,Z1155,Z1155⟩,⟨(R u108 Z2283 108),Z7354,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3582⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z5281,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R (R Z1408 u92 92) u123 123),Z6186,(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u49 Z2499 49),(R (R Z7806 u116 116) u123 123),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3878⟩,⟨⟨Z559,Z5554,Z559,Z559⟩,⟨(R u93 Z1582 93),Z6476,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2776,Z4401⟩,⟨⟨Z883,Z5724,Z883,Z883⟩,⟨(R Z1920 u103 103),Z6770,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z3234 u64 64),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4998,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z968 84),Z5781,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1975,Z6851,Z1975,Z1975⟩,(R u128 Z3310 128)⟩,⟨⟨(R u1 Z195 1),(R (R Z5171 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1210,(R Z6018 u122 122),Z1210,Z1210⟩,⟨(R u109 Z2323 109),Z7597,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3707⟩,⟨⟨Z469,Z5425,Z469,Z469⟩,⟨(R u93 Z1487 93),Z6274,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2525 49),Z4132⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5606,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6548 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2838 u103 103),(R (R Z4560 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5032 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1050 29),Z5812,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z2082 u72 72),(R Z7010 u116 116),(R Z2082 u72 72),(R Z2082 u72 72)⟩,Z3413⟩,⟨⟨Z291,Z5221,Z291,Z291⟩,⟨Z1254,Z6064,Z1254,Z1254⟩,⟨(R u109 Z2361 109),(R (R Z7699 u92 92) u116 116),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3794⟩,⟨⟨Z501,Z5468,Z501,Z501⟩,⟨(R u29 Z1504 29),Z6386,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2587 49),Z4194⟩,⟨⟨(R Z771 u80 80),Z5653,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1812 u103 103),Z6610,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u128 Z2875 128),(R (R Z4636 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5072,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1134,Z5852,Z1134,Z1134⟩,⟨(R u108 Z2219 108),Z7249,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3500⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5254,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R (R Z1355 u92 92) u122 122),(R Z6128 u92 92),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u109 Z2421 109),(R (R Z7757 u116 116) u123 123),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3850⟩,⟨⟨Z536,Z5521,Z536,Z536⟩,⟨(R u29 Z1554 29),(R Z6444 u123 123),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2708 113),Z4314⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z5694,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨Z1845,(R Z6696 u123 123),Z1845,Z1845⟩,(R Z3023 u60 60),(R (R Z4913 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5133,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1172,Z5980,Z1172,Z1172⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z7371 u116 116),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3613⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R (R Z5286 u39 39) u103 103),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1414,Z6204,Z1414,Z1414⟩,⟨(R u113 Z2507 113),(R (R Z7835 u116 116) u123 123),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3882⟩,⟨⟨Z565,(R (R Z5564 u39 39) u103 103),Z565,Z565⟩,⟨(R u93 Z1592 93),(R Z6484 u122 122),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2783,Z4451⟩,⟨⟨(R Z907 u20 20),(R (R Z5728 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1940,Z6798,Z1940,Z1940⟩,(R Z3263 u123 123),(R (R Z4958 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5005,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,(R (R Z5792 u39 39) u103 103),Z979,Z979⟩,⟨Z2042,(R Z6861 u123 123),Z2042,Z2042⟩,Z3320⟩,⟨⟨(R u65 Z233 65),Z5181,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1221 8),Z6030,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z2328 109),(R Z7635 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3719⟩,⟨⟨Z478,Z5434,Z478,Z478⟩,⟨(R u93 Z1491 93),(R Z6288 u123 123),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2530 49),Z4147⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5620,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1733,Z6556,Z1733,Z1733⟩,Z2844,Z4595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5040,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R (R Z5822 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2156,(R Z7029 u123 123),Z2156,Z2156⟩,Z3430⟩,⟨⟨(R Z296 u72 72),Z5229,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),Z6072,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2365 109),(R Z7708 u92 92),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3800⟩,⟨⟨Z507,(R (R Z5481 u39 39) u103 103),Z507,Z507⟩,⟨(R u29 Z1508 29),Z6402,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2591 49),Z4212⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z5661,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R Z1817 u103 103),(R Z6656 u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u128 Z2886 128),(R (R Z4648 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5094 u39 39) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,Z5868,Z1142,Z1142⟩,⟨(R u108 Z2270 108),(R Z7266 u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3528⟩,⟨⟨(R u8 Z356 8),Z5261,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R Z1359 u92 92) u122 122),(R Z6148 u116 116),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u108 Z2466 108),Z7772,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3861⟩,⟨⟨Z544,(R (R Z5534 u39 39) u103 103),Z544,Z544⟩,⟨(R u29 Z1564 29),Z6456,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2748,Z4334⟩,⟨⟨(R u16 Z796 16),Z5701,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1851,Z6723,Z1851,Z1851⟩,(R u109 (R u93 Z3147 93) 109),Z4920⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5141,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,Z5990,Z1186,Z1186⟩,⟨(R u45 Z2299 45),Z7493,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3620⟩,⟨⟨(R u8 Z372 8),Z5296,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6218,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u113 Z2511 113),Z3886⟩,⟨⟨(R u16 Z570 16),Z5577,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1606,(R Z6504 u92 92),Z1606,Z1606⟩,Z2787,(R (R Z4524 u39 39) u103 103)⟩,⟨⟨(R u84 Z923 84),Z5742,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1948,(R Z6829 u92 92),Z1948,Z1948⟩,(R u128 (R u124 Z3296 124) 128),Z4966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5011,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1021 84),Z5798,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u8 Z2046 8),Z6889,(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z3335⟩,⟨⟨(R u8 Z251 8),Z5208,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1231,Z6046,Z1231,Z1231⟩,⟨(R u45 Z2332 45),Z7662,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3759⟩,⟨⟨Z486,Z5441,Z486,Z486⟩,⟨(R u93 Z1495 93),(R Z6360 u92 92),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2555 113),(R (R Z4159 u39 39) u103 103)⟩,⟨⟨(R Z718 u80 80),(R (R Z5627 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1759,(R Z6580 u116 116),Z1759,Z1759⟩,Z2853,Z4615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5056,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,(R (R Z5827 u39 39) u103 103),Z1111,Z1111⟩,⟨(R u108 Z2177 108),(R Z7146 u116 116),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3465⟩,⟨⟨(R u8 Z305 8),Z5236,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1321,Z6084,Z1321,Z1321⟩,⟨(R u45 Z2386 45),(R Z7738 u122 122),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3818⟩,⟨⟨Z518,Z5493,Z518,Z518⟩,⟨(R u93 Z1529 93),Z6416,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R (R Z2626 u116 116) u123 123),Z4227⟩,⟨⟨(R u16 Z784 16),(R (R Z5672 u39 39) u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1822,Z6674,Z1822,Z1822⟩,Z2953,Z4703⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5110,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,Z5960,Z1146,Z1146⟩,⟨(R u124 (R u108 Z2278 108) 124),Z7312,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3547⟩,⟨⟨(R u8 Z360 8),Z5267,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1370,(R Z6164 u123 123),Z1370,Z1370⟩,⟨(R u128 (R u108 Z2478 108) 128),(R Z7789 u123 123),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3874⟩,⟨⟨Z551,Z5541,Z551,Z551⟩,⟨(R u29 Z1568 29),Z6464,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2755,Z4356⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5717 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u108 Z1859 108),(R Z6746 u123 123),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R Z3181 u64 64),Z4928⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5149 u39 39) u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1197,Z5998,Z1197,Z1197⟩,⟨(R u109 Z2313 109),Z7531,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3641⟩,⟨⟨(R u1 Z408 1),Z5302,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1470 29),Z6244,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2515 113),Z4078⟩,⟨⟨(R u16 Z577 16),Z5591,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u128 Z1647 128),(R Z6520 u92 92),(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2817,Z4532⟩,⟨⟨Z927,Z5748,Z927,Z927⟩,⟨Z1963,(R Z6835 u92 92),Z1963,Z1963⟩,(R u128 (R u124 Z3301 124) 128),Z4980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4991,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z959 u20 20),(R (R Z5767 u39 39) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1972,(R Z6846 u123 123),Z1972,Z1972⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R u84 Z187 84),(R (R Z5167 u39 39) u103 103),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u8 Z1204 8),Z6012,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u109 Z2319 109),(R Z7544 u123 123),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3671⟩,⟨⟨(R u65 Z447 65),Z5309,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),Z6260,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2522,(R (R Z4091 u39 39) u103 103)⟩,⟨⟨(R u108 Z600 108),(R (R Z5600 u39 39) u103 103),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6538,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2835,Z4552⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5028,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),Z5807,(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6984 u92 92),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z3359⟩,⟨⟨Z281,Z5217,Z281,Z281⟩,⟨Z1242,(R Z6058 u92 92),Z1242,Z1242⟩,⟨(R u45 Z2339 45),(R Z7689 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3773⟩,⟨⟨Z497,Z5462,Z497,Z497⟩,⟨(R u29 Z1501 29),(R Z6380 u116 116),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2577 49),Z4184⟩,⟨⟨Z724,Z5645,Z724,Z724⟩,⟨(R Z1786 u39 39),(R Z6592 u122 122),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u128 Z2868 128),(R (R Z4631 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5068,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1122,(R (R Z5837 u39 39) u103 103),Z1122,Z1122⟩,⟨(R Z2211 u44 44),Z7207,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3495⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5247,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1341,Z6114,Z1341,Z1341⟩,⟨(R u109 Z2411 109),(R Z7746 u123 123),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3830⟩,⟨⟨Z530,Z5502,Z530,Z530⟩,⟨(R u93 Z1534 93),Z6434,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R Z2653 u20 20) u60 60),Z4248⟩,⟨⟨(R u16 Z789 16),(R (R Z5683 u39 39) u103 103),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1831,(R Z6683 u123 123),Z1831,Z1831⟩,Z3011,Z4908⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5120,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1158,Z5974,Z1158,Z1158⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z7356 u116 116),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3585⟩,⟨⟨(R u8 Z365 8),Z5283,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R Z1409 u92 92) u123 123),(R Z6192 u92 92),(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u49 Z2503 49),Z7808,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3879⟩,⟨⟨Z560,(R (R Z5559 u39 39) u103 103),Z560,Z560⟩,⟨(R u93 Z1583 93),Z6478,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2780,Z4402⟩,⟨⟨Z900,(R (R Z5725 u39 39) u103 103),Z900,Z900⟩,⟨Z1924,Z6771,Z1924,Z1924⟩,(R Z3235 u64 64),Z4936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5000,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z969 84),Z5782,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1976,(R Z6857 u116 116),Z1976,Z1976⟩,(R u128 Z3314 128)⟩,⟨⟨(R u65 Z221 65),Z5176,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1211 8),(R Z6020 u122 122),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z2324 109),Z7607,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3708⟩,⟨⟨Z471,Z5426,Z471,Z471⟩,⟨(R u93 Z1488 93),Z6276,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2526 49),Z4134⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5609 u39 39) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6550,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2839 u103 103),Z4576⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5034 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1070 93),(R (R Z5818 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2084 45),Z7011,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3417⟩,⟨⟨Z293,Z5226,Z293,Z293⟩,⟨(R u29 Z1255 29),Z6066,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2362 109),(R Z7700 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3795⟩,⟨⟨Z502,Z5474,Z502,Z502⟩,⟨(R u29 Z1505 29),Z6388,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2588 49),Z4198⟩,⟨⟨(R Z772 u80 80),Z5654,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1813 u103 103),Z6616,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2876,(R (R Z4642 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5088,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1135,Z5853,Z1135,Z1135⟩,⟨(R u108 Z2224 108),(R Z7251 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3503⟩,⟨⟨(R Z352 u103 103),Z5258,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1356 u92 92) u122 122),Z6130,(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u109 Z2424 109),(R Z7761 u123 123),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3854⟩,⟨⟨Z539,Z5522,Z539,Z539⟩,⟨(R u29 Z1555 29),(R Z6450 u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2734,Z4316⟩,⟨⟨(R u16 Z793 16),Z5696,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u108 Z1846 108),(R (R Z6704 u122 122) u123 123),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u45 (R u29 Z3115 29) 45),Z4916⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5136,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1177,Z5982,Z1177,Z1177⟩,⟨(R u124 (R u108 Z2288 108) 124),Z7372,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3614⟩,⟨⟨(R u8 Z369 8),(R (R Z5287 u39 39) u103 103),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1416,(R Z6210 u116 116),Z1416,Z1416⟩,⟨(R u113 Z2508 113),(R Z7844 u123 123),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3883⟩,⟨⟨(R u16 Z566 16),Z5567,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1593 93),(R Z6488 u123 123),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2784,Z4516⟩,⟨⟨(R u84 Z920 84),(R (R Z5730 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1943,Z6809,Z1943,Z1943⟩,(R u128 (R u124 Z3291 124) 128),Z4962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5006,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,(R (R Z5795 u39 39) u103 103),Z988,Z988⟩,⟨(R u8 Z2043 8),(R Z6869 u116 116),(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z3325⟩,⟨⟨Z244,Z5182,Z244,Z244⟩,⟨(R Z1223 u20 20),Z6034,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2329,Z7644,Z2329,Z2329⟩,Z3722⟩,⟨⟨Z482,Z5436,Z482,Z482⟩,⟨(R u93 Z1492 93),Z6352,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2531 49),Z4148⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5621,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1735,(R Z6560 u122 122),Z1735,Z1735⟩,Z2846,Z4596⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5047,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R (R Z5823 u39 39) u103 103),Z1095,Z1095⟩,⟨(R Z2157 u44 44),Z7087,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3460⟩,⟨⟨(R Z297 u72 72),Z5230,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1292 93),(R Z6078 u116 116),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2382,(R (R Z7725 u92 92) u123 123),Z2382,Z2382⟩,Z3811⟩,⟨⟨Z509,(R (R Z5483 u39 39) u103 103),Z509,Z509⟩,⟨(R u29 Z1509 29),Z6404,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2613 113),Z4220⟩,⟨⟨(R u16 Z780 16),(R (R Z5664 u39 39) u103 103),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1818,(R Z6660 u116 116),Z1818,Z1818⟩,(R Z2889 u116 116),Z4655⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5096,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1143,Z5954,Z1143,Z1143⟩,⟨(R u124 (R u108 Z2274 108) 124),Z7267,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3531⟩,⟨⟨(R u8 Z357 8),Z5263,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1360,Z6150,Z1360,Z1360⟩,⟨(R u128 (R u108 Z2467 108) 128),(R Z7773 u122 122),(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,Z3866⟩,⟨⟨Z545,Z5537,Z545,Z545⟩,⟨(R u29 Z1565 29),Z6458,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2749,Z4336⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z5709 u39 39) u103 103),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u108 Z1853 108),Z6726,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u109 (R u93 Z3150 93) 109),Z4922⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5143,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,Z5992,Z1193,Z1193⟩,⟨(R u45 Z2302 45),Z7504,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3632⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z5297,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R (R Z1438 u20 20) u60 60),Z6220,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u113 Z2512 113),Z4050⟩,⟨⟨(R u16 Z571 16),Z5579,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u16 Z1623 16),(R (R Z6512 u92 92) u116 116),(R u16 Z1623 16),(R u16 Z1623 16)⟩,Z2789,Z4527⟩,⟨⟨(R u84 Z924 84),Z5743,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1950,(R Z6831 u92 92),Z1950,Z1950⟩,(R u128 (R u124 Z3297 124) 128),(R (R Z4971 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5013 u39 39) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1027 84),Z5800,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z2047,Z6893,Z2047,Z2047⟩,Z3339⟩,⟨⟨(R u8 Z261 8),Z5211,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u84 Z1232 84),Z6048,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u45 Z2333 45),Z7663,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3761⟩,⟨⟨Z488,Z5443,Z488,Z488⟩,⟨(R u93 Z1496 93),Z6362,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2558 113),(R (R Z4160 u39 39) u103 103)⟩,⟨⟨(R Z719 u80 80),(R (R Z5628 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1760,Z6582,Z1760,Z1760⟩,Z2856,Z4616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5058,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R (R Z5828 u39 39) u103 103),Z1114,Z1114⟩,⟨(R Z2187 u122 122),Z7147,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3488⟩,⟨⟨(R u8 Z308 8),Z5242,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1322,Z6086,Z1322,Z1322⟩,⟨(R u45 Z2394 45),(R Z7742 u116 116),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3823⟩,⟨⟨Z519,Z5494,Z519,Z519⟩,⟨(R u93 Z1530 93),Z6420,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R Z2649 u60 60),Z4234⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5674,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1824,Z6676,Z1824,Z1824⟩,Z2965,Z4706⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5113,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1147,Z5962,Z1147,Z1147⟩,⟨(R u124 (R u108 Z2280 108) 124),Z7323,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3566⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z5269 u39 39) u103 103),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1380,Z6172,Z1380,Z1380⟩,⟨(R u49 Z2490 49),(R Z7803 u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3875⟩,⟨⟨Z555,(R (R Z5543 u39 39) u103 103),Z555,Z555⟩,⟨(R u29 Z1569 29),(R Z6470 u116 116),(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2757,Z4363⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5718,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u108 Z1862 108),Z6759,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R Z3182 u64 64),(R (R Z4929 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5157 u39 39) u103 103),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1198,Z6000,Z1198,Z1198⟩,⟨(R u109 Z2315 109),(R Z7540 u116 116),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3642⟩,⟨⟨Z429,Z5303,Z429,Z429⟩,⟨(R u29 Z1473 29),Z6246,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2516 113),Z4079⟩,⟨⟨Z579,Z5592,Z579,Z579⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z6524 u92 92) u122 122),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,Z2820,Z4534⟩,⟨⟨Z934,Z5752,Z934,Z934⟩,⟨Z1966,Z6839,Z1966,Z1966⟩,(R u128 (R u124 Z3302 124) 128),Z4981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4992,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z960 u20 20),Z5774,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1973,Z6848,Z1973,Z1973⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨(R Z189 u72 72),(R (R Z5168 u39 39) u103 103),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1205,Z6014,Z1205,Z1205⟩,⟨(R u109 Z2320 109),(R Z7552 u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3672⟩,⟨⟨Z455,Z5312,Z455,Z455⟩,⟨(R u93 Z1485 93),Z6264,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2523 49),(R (R Z4092 u39 39) u103 103)⟩,⟨⟨(R u108 Z606 108),Z5601,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6540,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2836 u103 103),Z4556⟩⟩,⟨⟨⟨Z35,(R (R Z5030 u39 39) u103 103),Z35,Z35⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),Z5809,(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6993,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z3395⟩,⟨⟨Z282,Z5218,Z282,Z282⟩,⟨(R u84 Z1245 84),(R Z6060 u92 92),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 Z2357 109),(R (R Z7691 u92 92) u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3774⟩,⟨⟨Z498,Z5463,Z498,Z498⟩,⟨(R u29 Z1502 29),Z6382,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2578 49),Z4186⟩,⟨⟨(R u16 Z729 16),Z5646,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1788 u39 39),(R Z6596 u123 123),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2869,(R (R Z4632 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5069,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1132,Z5843,Z1132,Z1132⟩,⟨(R Z2212 u44 44),(R Z7243 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3496⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5249,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1350,Z6118,Z1350,Z1350⟩,⟨(R u109 Z2412 109),(R Z7754 u116 116),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3843⟩,⟨⟨Z531,(R (R Z5513 u39 39) u103 103),Z531,Z531⟩,⟨(R u93 Z1535 93),Z6436,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R (R Z2654 u20 20) u60 60),Z4250⟩,⟨⟨(R u16 Z790 16),(R (R Z5685 u39 39) u103 103),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1834,(R Z6684 u123 123),Z1834,Z1834⟩,Z3016,Z4910⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5127,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,Z5976,Z1167,Z1167⟩,⟨(R u124 (R u108 Z2285 108) 124),Z7362,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3594⟩,⟨⟨(R u8 Z366 8),Z5284,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1410 u92 92) u123 123),Z6196,(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u49 Z2505 49),(R Z7809 u122 122),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3880⟩,⟨⟨Z562,(R (R Z5560 u39 39) u103 103),Z562,Z562⟩,⟨(R u93 Z1590 93),Z6480,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2781,Z4435⟩,⟨⟨Z901,(R (R Z5726 u39 39) u103 103),Z901,Z901⟩,⟨Z1936,(R Z6773 u116 116),Z1936,Z1936⟩,Z3237,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5002,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z970 84),(R (R Z5789 u39 39) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2030,Z6858,Z2030,Z2030⟩,Z3317⟩,⟨⟨(R u65 Z226 65),Z5178,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u8 Z1215 8),(R Z6022 u123 123),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2325 109),(R Z7618 u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3710⟩,⟨⟨Z472,Z5427,Z472,Z472⟩,⟨(R u93 Z1489 93),Z6280,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2528 49),Z4136⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5617 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1712,Z6552,Z1712,Z1712⟩,Z2840,(R (R Z4591 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5035 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R (R Z5819 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2133,Z7012,Z2133,Z2133⟩,Z3422⟩,⟨⟨(R Z294 u72 72),(R (R Z5227 u39 39) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),Z6068,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2363 109),(R (R Z7706 u92 92) u116 116),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3797⟩,⟨⟨Z503,Z5475,Z503,Z503⟩,⟨(R u29 Z1506 29),(R Z6392 u122 122),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2589 49),Z4200⟩,⟨⟨(R Z773 u80 80),(R (R Z5655 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1814 u103 103),(R Z6620 u122 122),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u128 Z2880 128),(R (R Z4643 u39 39) u103 103)⟩⟩,⟨⟨⟨Z88,Z5089,Z88,Z88⟩,⟨Z1137,Z5864,Z1137,Z1137⟩,⟨(R Z2241 u123 123),Z7257,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3505⟩,⟨⟨(R u8 Z354 8),Z5259,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1357 u92 92) u122 122),Z6136,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨Z2435,(R Z7770 u116 116),Z2435,Z2435⟩,Z3855⟩,⟨⟨Z541,Z5525,Z541,Z541⟩,⟨(R u29 Z1556 29),(R Z6452 u92 92),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2742,Z4326⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z5698,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1848,Z6719,Z1848,Z1848⟩,(R u45 (R u29 Z3121 29) 45),Z4917⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5138,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1180,Z5984,Z1180,Z1180⟩,⟨(R u108 Z2290 108),(R Z7383 u116 116),(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3615⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z5293,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1425,(R Z6212 u116 116),Z1425,Z1425⟩,⟨(R u113 Z2509 113),(R (R Z7846 u122 122) u123 123),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3884⟩,⟨⟨Z567,Z5571,Z567,Z567⟩,⟨(R u93 Z1594 93),(R Z6496 u92 92),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2785,(R (R Z4522 u39 39) u103 103)⟩,⟨⟨(R u84 Z921 84),(R (R Z5731 u39 39) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1946,Z6821,Z1946,Z1946⟩,(R u128 Z3293 128),Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5007,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1016 84),Z5796,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2044,(R (R Z6872 u116 116) u123 123),Z2044,Z2044⟩,Z3328⟩,⟨⟨Z247,Z5183,Z247,Z247⟩,⟨(R u84 Z1228 84),Z6036,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 Z2330 45),Z7652,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3756⟩,⟨⟨Z483,Z5438,Z483,Z483⟩,⟨(R u93 Z1493 93),Z6354,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2532 49),Z4156⟩,⟨⟨(R u16 Z682 16),Z5623,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1736,(R Z6564 u123 123),Z1736,Z1736⟩,Z2847,Z4603⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5052,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,(R (R Z5824 u39 39) u103 103),Z1107,Z1107⟩,⟨(R Z2158 u44 44),Z7110,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3462⟩,⟨⟨(R Z299 u72 72),Z5233,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1304,(R Z6080 u116 116),Z1304,Z1304⟩,⟨(R u45 Z2383 45),Z7733,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3813⟩,⟨⟨Z510,Z5489,Z510,Z510⟩,⟨(R u93 Z1527 93),(R Z6408 u92 92),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2614 113),(R (R Z4222 u39 39) u103 103)⟩,⟨⟨(R u16 Z781 16),Z5666,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1819,(R (R Z6664 u116 116) u122 122),Z1819,Z1819⟩,(R u49 Z2895 49),Z4660⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5100,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1144,Z5956,Z1144,Z1144⟩,⟨(R u108 Z2275 108),(R Z7278 u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3536⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z5264,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1368,Z6154,Z1368,Z1368⟩,⟨(R u108 Z2472 108),(R Z7782 u116 116),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3868⟩,⟨⟨Z546,Z5538,Z546,Z546⟩,⟨(R u29 Z1566 29),Z6460,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2750,(R (R Z4338 u39 39) u103 103)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5711,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u108 Z1855 108),(R Z6742 u116 116),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u109 (R u93 Z3151 93) 109),Z4923⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5146,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1195,Z5994,Z1195,Z1195⟩,⟨(R u45 Z2303 45),(R Z7514 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3633⟩,⟨⟨(R u8 Z376 8),Z5298,(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z6224 u122 122),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u113 Z2513 113),Z4052⟩,⟨⟨Z573,Z5580,Z573,Z573⟩,⟨(R Z1628 u64 64),(R Z6514 u92 92),(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2796,Z4528⟩,⟨⟨(R u84 Z925 84),Z5745,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1957,(R (R Z6833 u92 92) u116 116),Z1957,Z1957⟩,(R u128 Z3299 128),Z4978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5021 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z5801,(R (R (R u84 Z1037 84) u92 92) u116 116),(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨(R u8 Z2048 8),Z6951,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z3351⟩,⟨⟨(R u8 Z262 8),Z5213,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u84 Z1234 84),Z6050,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u45 Z2334 45),(R Z7680 u123 123),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3762⟩,⟨⟨Z491,Z5449,Z491,Z491⟩,⟨(R u93 Z1497 93),Z6364,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R Z2574 u116 116) u122 122),Z4170⟩,⟨⟨(R Z720 u80 80),(R (R Z5631 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1761,Z6584,Z1761,Z1761⟩,Z2859,(R (R Z4623 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5062,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R (R Z5830 u39 39) u103 103),Z1118,Z1118⟩,⟨Z2189,(R Z7150 u123 123),Z2189,Z2189⟩,Z3489⟩,⟨⟨Z340,Z5243,Z340,Z340⟩,⟨Z1323,Z6088,Z1323,Z1323⟩,⟨(R u45 Z2395 45),Z7743,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3826⟩,⟨⟨Z522,Z5495,Z522,Z522⟩,⟨(R u93 Z1531 93),(R Z6428 u116 116),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R Z2650 u20 20) u60 60),Z4236⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5675,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1825,(R Z6680 u122 122),Z1825,Z1825⟩,(R Z2967 u60 60),Z4716⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5115,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,Z5964,Z1148,Z1148⟩,⟨(R u108 Z2281 108),(R Z7349 u92 92),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3575⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z5279,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1383,Z6180,Z1383,Z1383⟩,⟨(R u49 Z2491 49),(R Z7804 u116 116),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3876⟩,⟨⟨Z556,Z5546,Z556,Z556⟩,⟨(R u93 Z1580 93),(R Z6472 u116 116),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2772,Z4364⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5720,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1867 u116 116),Z6766,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z3209 u122 122),Z4932⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5159,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1199,(R Z6006 u116 116),Z1199,Z1199⟩,⟨(R u109 Z2316 109),Z7541,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3647⟩,⟨⟨(R u65 Z434 65),Z5305,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1474 29),Z6248,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2517 113),Z4080⟩,⟨⟨(R u16 Z582 16),Z5593,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6528 u92 92) u123 123),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2828,Z4536⟩,⟨⟨Z936,(R (R Z5763 u39 39) u103 103),Z936,Z936⟩,⟨Z1968,Z6840,Z1968,Z1968⟩,(R u128 (R u124 Z3303 124) 128),Z4982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4994 u39 39) u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z967 84),Z5779,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1974,(R Z6850 u116 116),Z1974,Z1974⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z194,(R (R Z5170 u39 39) u103 103),Z194,Z194⟩,⟨(R u8 Z1209 8),Z6016,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z2321 109),(R Z7559 u123 123),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3674⟩,⟨⟨Z459,Z5422,Z459,Z459⟩,⟨(R u93 Z1486 93),(R Z6272 u116 116),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2524 49),Z4124⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5603,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6546 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2837 u103 103),(R (R Z4558 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5031 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z5810,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z2081 u72 72) u103 103),Z7001,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3401⟩,⟨⟨Z290,Z5220,Z290,Z290⟩,⟨(R Z1251 u72 72),Z6062,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2359 109),(R Z7697 u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3793⟩,⟨⟨Z499,Z5464,Z499,Z499⟩,⟨(R u29 Z1503 29),Z6384,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2579 49),Z4188⟩,⟨⟨Z750,Z5648,Z750,Z750⟩,⟨Z1789,(R Z6608 u116 116),Z1789,Z1789⟩,(R u128 Z2874 128),(R (R Z4634 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5071,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1133,Z5846,Z1133,Z1133⟩,⟨(R u108 Z2217 108),Z7248,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3498⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5253,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1354 u92 92),Z6122,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2420 109),(R (R Z7756 u116 116) u122 122),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3849⟩,⟨⟨Z534,Z5516,Z534,Z534⟩,⟨(R u93 Z1536 93),(R Z6440 u122 122),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 Z2682 49),Z4252⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z5688,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1837,(R Z6692 u122 122),Z1837,Z1837⟩,Z3018,Z4911⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5132,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1169,Z5978,Z1169,Z1169⟩,⟨(R u108 Z2286 108),(R Z7364 u116 116),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3596⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R Z5285 u39 39) u103 103),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R (R Z1411 u92 92) u123 123),Z6200,(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u113 Z2506 113),(R Z7810 u123 123),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3881⟩,⟨⟨Z564,(R (R Z5561 u39 39) u103 103),Z564,Z564⟩,⟨(R u93 Z1591 93),(R Z6482 u122 122),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2782,(R (R Z4439 u39 39) u103 103)⟩,⟨⟨(R Z906 u20 20),(R (R Z5727 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1937,Z6775,Z1937,Z1937⟩,(R u128 Z3245 128),Z4957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5004 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z971 84),(R (R Z5791 u39 39) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z2041,Z6859,Z2041,Z2041⟩,Z3319⟩,⟨⟨(R u65 Z232 65),Z5179,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1217 8),(R Z6024 u123 123),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 Z2326 109),(R Z7625 u123 123),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3716⟩,⟨⟨Z475,Z5432,Z475,Z475⟩,⟨(R u93 Z1490 93),(R Z6284 u122 122),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2529 49),Z4146⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5619,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1723,Z6554,Z1723,Z1723⟩,Z2841,(R (R Z4592 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5038,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R (R Z5821 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2136,(R Z7022 u116 116),Z2136,Z2136⟩,Z3427⟩,⟨⟨(R Z295 u72 72),Z5228,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1286 93),Z6070,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2364 109),(R Z7707 u92 92),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3799⟩,⟨⟨Z504,Z5476,Z504,Z504⟩,⟨(R u29 Z1507 29),(R Z6396 u123 123),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2590 49),Z4210⟩,⟨⟨(R Z774 u80 80),Z5658,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1815,(R Z6654 u116 116),Z1815,Z1815⟩,Z2882,(R (R Z4646 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5093,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,Z5865,Z1140,Z1140⟩,⟨(R u108 Z2269 108),(R Z7259 u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3506⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R Z5260 u39 39) u103 103),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R Z1358 u122 122),Z6140,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7771,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3857⟩,⟨⟨Z543,Z5527,Z543,Z543⟩,⟨(R u29 Z1557 29),Z6454,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2743,Z4332⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z5700,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u108 Z1849 108),(R Z6720 u92 92),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u109 (R u93 Z3141 93) 109),Z4919⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5140 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1184,(R Z5988 u92 92),Z1184,Z1184⟩,⟨(R u45 Z2297 45),(R Z7390 u123 123),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3619⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z5294,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z6216,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,(R u113 Z2510 113),Z3885⟩,⟨⟨Z568,Z5573,Z568,Z568⟩,⟨(R u93 Z1595 93),(R Z6500 u92 92),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2786,(R (R Z4523 u39 39) u103 103)⟩,⟨⟨(R u84 Z922 84),Z5733,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1947,Z6825,Z1947,Z1947⟩,(R u128 (R u124 Z3295 124) 128),Z4965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5008,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1018 84),Z5797,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u8 Z2045 8),(R Z6876 u123 123),(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z3333⟩,⟨⟨(R u8 Z250 8),Z5186,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1229,Z6038,Z1229,Z1229⟩,⟨(R u45 Z2331 45),(R Z7661 u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3758⟩,⟨⟨Z485,Z5439,Z485,Z485⟩,⟨(R u93 Z1494 93),Z6356,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2554 113),(R (R Z4158 u39 39) u103 103)⟩,⟨⟨Z714,(R (R Z5625 u39 39) u103 103),Z714,Z714⟩,⟨Z1737,Z6572,Z1737,Z1737⟩,Z2852,Z4608⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5053,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R (R Z5826 u39 39) u103 103),Z1108,Z1108⟩,⟨(R Z2159 u44 44),Z7114,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3464⟩,⟨⟨Z300,Z5235,Z300,Z300⟩,⟨Z1307,Z6082,Z1307,Z1307⟩,⟨(R u45 Z2385 45),(R Z7735 u116 116),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3816⟩,⟨⟨Z512,Z5490,Z512,Z512⟩,⟨(R u93 Z1528 93),Z6412,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2617 113),(R (R Z4224 u39 39) u103 103)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z5668,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1821,(R (R Z6668 u116 116) u123 123),Z1821,Z1821⟩,Z2952,Z4667⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5107 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1145,Z5958,Z1145,Z1145⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z7285 u123 123),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3540⟩,⟨⟨(R u8 Z359 8),Z5266,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1369,Z6156,Z1369,Z1369⟩,⟨(R u128 (R u108 Z2473 108) 128),(R (R Z7784 u116 116) u122 122),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3873⟩,⟨⟨Z550,Z5540,Z550,Z550⟩,⟨(R u29 Z1567 29),Z6462,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2754,(R (R Z4340 u39 39) u103 103)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5716,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1857,Z6743,Z1857,Z1857⟩,Z3158,Z4926⟩⟩,⟨⟨⟨Z141,Z5147,Z141,Z141⟩,⟨Z1196,Z5996,Z1196,Z1196⟩,⟨(R u45 Z2306 45),Z7523,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3639⟩,⟨⟨Z406,Z5299,Z406,Z406⟩,⟨(R u29 Z1468 29),(R Z6228 u123 123),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2514 113),Z4056⟩,⟨⟨(R u16 Z576 16),Z5582,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u128 Z1641 128),(R Z6516 u92 92),(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R Z2810 u39 39),Z4530⟩,⟨⟨Z926,Z5746,Z926,Z926⟩,⟨Z1962,(R Z6834 u92 92),Z1962,Z1962⟩,(R u128 Z3300 128),Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5022,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1038 84) u116 116),Z5803,(R (R u84 Z1038 84) u116 116),(R (R u84 Z1038 84) u116 116)⟩,⟨(R u8 Z2049 8),Z6963,(R u8 Z2049 8),(R u8 Z2049 8)⟩,Z3352⟩,⟨⟨(R u8 Z263 8),(R (R Z5214 u39 39) u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u84 Z1238 84),Z6054,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u45 Z2335 45),(R Z7683 u123 123),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3763⟩,⟨⟨Z492,(R (R Z5456 u39 39) u103 103),Z492,Z492⟩,⟨(R u93 Z1499 93),Z6366,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2575,Z4172⟩,⟨⟨(R Z721 u80 80),Z5633,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1762,Z6586,Z1762,Z1762⟩,(R Z2864 u64 64),(R (R Z4627 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5065 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,(R (R Z5831 u39 39) u103 103),Z1119,Z1119⟩,⟨Z2203,(R Z7158 u116 116),Z2203,Z2203⟩,Z3491⟩,⟨⟨Z343,Z5245,Z343,Z343⟩,⟨Z1327,(R Z6096 u123 123),Z1327,Z1327⟩,⟨(R u45 Z2398 45),Z7744,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3827⟩,⟨⟨Z525,Z5499,Z525,Z525⟩,⟨(R u93 Z1532 93),Z6430,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2651 u20 20),Z4240⟩,⟨⟨(R u16 Z787 16),(R (R Z5680 u39 39) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1828,(R Z6681 u123 123),Z1828,Z1828⟩,(R Z2968 u60 60),Z4904⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5116,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1154,Z5966,Z1154,Z1154⟩,⟨(R u124 (R u108 Z2282 108) 124),Z7353,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3581⟩,⟨⟨(R u8 Z363 8),Z5280,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1407 u92 92),Z6184,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2492 49),(R (R Z7805 u116 116) u122 122),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3877⟩,⟨⟨Z557,Z5553,Z557,Z557⟩,⟨(R u93 Z1581 93),Z6474,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2774,Z4388⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5723,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1906 109),Z6769,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3211,Z4933⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5165 u39 39) u103 103),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1201,(R Z6008 u116 116),Z1201,Z1201⟩,⟨(R u109 Z2317 109),Z7542,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3649⟩,⟨⟨(R u65 Z440 65),Z5306,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1477 29),(R Z6252 u92 92),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2519 113),Z4084⟩,⟨⟨Z593,Z5594,Z593,Z593⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6534,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2831,Z4547⟩,⟨⟨(R Z957 u20 20),(R (R Z5764 u39 39) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1969,(R Z6842 u116 116),Z1969,Z1969⟩,(R u128 Z3304 128),(R (R Z4983 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20554 ok20554)
