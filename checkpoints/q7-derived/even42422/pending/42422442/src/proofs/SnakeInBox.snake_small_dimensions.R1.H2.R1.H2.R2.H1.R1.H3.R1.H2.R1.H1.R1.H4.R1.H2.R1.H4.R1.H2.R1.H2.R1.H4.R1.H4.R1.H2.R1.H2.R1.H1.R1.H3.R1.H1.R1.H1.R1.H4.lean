import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s25526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156241842240) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 1080981565829988380) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912724066449) (lf 139651667968076) (lf 114912724066449) (lf 114912724066449)) (node (lf 1040507) (lf 828759097049808944) (lf 1040507) (lf 1040507))) (node (node (lf 40134926016521) (lf 1008885487811002384) (lf 40134926016521) (lf 40134926016521)) (node (lf 62125695688721) (lf 117653515894824) (lf 62125695688721) (lf 62125695688721)) (node (lf 15101272265) (lf 7969732104954111623176) (lf 15101272265) (lf 15101272265)) (lf 3260709)) (node (node (lf 44531361898505) (lf 783709901133545496) (lf 44531361898505) (lf 44531361898505)) (node (lf 11585104751532353863706) (lf 13690830892) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 8929278100447367282850) (lf 9076734909961325903884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359063)) (node (node (lf 7896026205551489900678) (lf 918821190502694940) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 57730333810761) (lf 14362001460) (lf 57730333810761) (lf 57730333810761)) (node (lf 132507192058031) (lf 127555160834096) (lf 132507192058031) (lf 132507192058031)) (lf 963853888912908312))) (node (node (node (lf 1597587) (lf 15033720928) (lf 1597587) (lf 1597587)) (node (lf 31339370061861) (lf 10603560990) (lf 31339370061861) (lf 31339370061861)) (node (lf 14564237461) (lf 11006861348) (lf 14564237461) (lf 14564237461)) (node (lf 1729453183866896480) (lf 936849886153408568) (lf 1729453183866896480) (lf 1729453183866896480))) (node (node (lf 900803498022609030) (lf 9664200720) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131953275027600) (lf 1008906378532012072) (lf 131953275027600) (lf 131953275027600)) (node (lf 1728715) (lf 7231952413996934955016) (lf 1728715) (lf 1728715)) (lf 3457327)) (node (node (lf 97316510998665) (lf 7895990173451506008088) (lf 97316510998665) (lf 97316510998665)) (node (lf 11806492703664705568816) (lf 1008901980485484590) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7047274535) (lf 9076734911060837531662) (lf 7047274535) (lf 7047274535)) (lf 3539297)) (node (node (lf 84122774184073) (lf 100059182366748) (lf 84122774184073) (lf 84122774184073)) (node (lf 128107132035269) (lf 7527172402059630149686) (lf 128107132035269) (lf 128107132035269)) (node (lf 70926084153425) (lf 127556637229126) (lf 70926084153425) (lf 70926084153425)) (lf 783715955963707422))) (node (node (node (lf 10000375941) (lf 6420151563962208682000) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 1144001175226843166) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441649815) (lf 7969624018563054534664) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260681) (lf 8560262142076933308496) (lf 3260681) (lf 3260681))) (node (node (lf 112709673787531) (lf 83565836730392) (lf 112709673787531) (lf 112709673787531)) (node (lf 34638441930791) (lf 17046683688) (lf 34638441930791) (lf 34638441930791)) (node (lf 14967038111) (lf 8781623031379431981064) (lf 14967038111) (lf 14967038111)) (lf 3440955)) (node (node (lf 29138736029715) (lf 8855256894083166552088) (lf 29138736029715) (lf 29138736029715)) (node (lf 13490495621) (lf 8265060175009817395246) (lf 13490495621) (lf 13490495621)) (node (lf 62129454227497) (lf 127553416003606) (lf 62129454227497) (lf 62129454227497)) (lf 3252619)) (node (node (lf 1279072873654468628) (lf 112155286732828) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 13758980235) (lf 9372026953419035902006) (lf 13758980235) (lf 13758980235)) (node (lf 16577880275) (lf 1048692) (lf 16577880275) (lf 16577880275)) (lf 548904))) (node (node (node (lf 4765048839) (lf 6420178585559972954128) (lf 4765048839) (lf 4765048839)) (node (lf 131403519221927) (lf 8265060166213724373022) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332287234073) (lf 7969669054559328321544) (lf 53332287234073) (lf 53332287234073)) (lf 3424537)) (node (node (lf 96216999387275) (lf 7526983234382605828120) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339772813353) (lf 131948911951916) (lf 31339772813353) (lf 31339772813353)) (node (lf 843877) (lf 127552744914956) (lf 843877) (lf 843877)) (lf 3293509)) (node (node (lf 84023517546404981246148614) (lf 9371864807339775852568) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 44535120453701) (lf 1080963973643681844) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974507) (lf 114360215797796) (lf 1974507) (lf 1974507)) (lf 819744752043212816)) (node (node (lf 1368227) (lf 123151745286172) (lf 1368227) (lf 1368227)) (node (lf 14027432077) (lf 1080981565829988416) (lf 14027432077) (lf 14027432077)) (node (lf 17114783927) (lf 6789194543922755797030) (lf 17114783927) (lf 17114783927)) (lf 11678277678)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13422362659) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 86864371712030) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132506252353737) (lf 9371954907919625748556) (lf 132506252353737) (lf 132506252353737)) (node (lf 115457138711704186634616894) (lf 8560172052492199690288) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 79791760605864921497911300) (lf 95667175669776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416605713) (lf 819750793317302312) (lf 35737416605713) (lf 35737416605713)) (node (lf 761939) (lf 7231871349203642138632) (lf 761939) (lf 761939)) (lf 3211559)) (node (node (lf 44533509398541) (lf 900803493190008856) (lf 44533509398541) (lf 44533509398541)) (node (lf 8523358271) (lf 1144026463994478636) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 91268994875406) (lf 7852564549) (lf 7852564549)) (lf 3277145)) (node (node (lf 31337759301653) (lf 1080950779503951900) (lf 31337759301653) (lf 31337759301653)) (node (lf 99135754491495030974873608) (lf 1008923970718318644) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1144046262788374758) (lf 11812208688) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 10939072540))) (node (node (node (lf 2483101701) (lf 17046986878) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 783713200876404766) (lf 57728185999397) (lf 57728185999397)) (node (lf 14094467220) (lf 16509788278) (lf 14094467220) (lf 14094467220)) (node (lf 3227907) (lf 7969930296323065118788) (lf 3227907) (lf 3227907))) (node (node (lf 9597722763) (lf 109960827043856) (lf 9597722763) (lf 9597722763)) (node (lf 7717953587) (lf 123151745286184) (lf 7717953587) (lf 7717953587)) (node (lf 6241755165) (lf 8560172030501967134728) (lf 6241755165) (lf 6241755165)) (lf 3391797)) (node (node (lf 792713258540826760) (lf 83567179104280) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 614467) (lf 8264961095818015064110) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 96766955749396) (lf 6912794663) (lf 6912794663)) (lf 3309929)) (node (node (lf 101715094446217) (lf 117653515894812) (lf 101715094446217) (lf 101715094446217)) (node (lf 128106595131529) (lf 7896125297933001785398) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194321) (lf 135253889826896) (lf 16175194321) (lf 16175194321)) (lf 10603749406))) (node (node (node (lf 13221666949) (lf 7526956208386795044880) (lf 13221666949) (lf 13221666949)) (node (lf 1351104630041640972) (lf 8855256897381701435422) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135804653068487) (lf 6051171642093026263048) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195149) (lf 1071975467160813656) (lf 3195149) (lf 3195149))) (node (node (lf 918813498284261508) (lf 83567178907672) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633258007) (lf 1144037459110920232) (lf 65424633258007) (lf 65424633258007)) (node (lf 70925010280529) (lf 1071931486695702536) (lf 70925010280529) (lf 70925010280529)) (lf 3350935)) (node (node (lf 29139004465157) (lf 10201071640) (lf 29139004465157) (lf 29139004465157)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 8560027923010472411158) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3416479)) (node (node (lf 10551960982613777399830) (lf 131948911951900) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12249052440094493458500) (lf 1080973869248479296) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1675403390463279156) (lf 7969741127546529169444) (lf 1675403390463279156) (lf 1675403390463279156)) (lf 3490021411))) (node (node (node (lf 13355786375) (lf 8264852992934283558928) (lf 13355786375) (lf 13355786375)) (node (lf 130853696299174) (lf 131951999451166) (lf 130853696299174) (lf 130853696299174)) (node (lf 15101272279) (lf 91268592222216) (lf 15101272279) (lf 15101272279)) (lf 3473693)) (node (node (lf 96217938911371) (lf 8855148807692109463576) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772715033) (lf 1008906378532012076) (lf 31339772715033) (lf 31339772715033)) (node (lf 843843) (lf 9396289548) (lf 843843) (lf 843843)) (lf 3227975)) (node (node (lf 100615985504407) (lf 139648178307096) (lf 100615985504407) (lf 100615985504407)) (node (lf 48933703852103) (lf 117653516058676) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175112397) (lf 11006902308) (lf 16175112397) (lf 16175112397)) (lf 9664225296)) (node (node (lf 88255274378863047984037892) (lf 963880277192015900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53331750395977) (lf 1144046255204073536) (lf 53331750395977) (lf 53331750395977)) (node (lf 140204310421719) (lf 792724802472640550) (lf 140204310421719) (lf 140204310421719)) (lf 548916)))) (node (node (node (node (lf 1335429) (lf 13690830883) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1008893184392364062) (lf 22542605918217) (lf 22542605918217)) (node (lf 1080987069898653896) (lf 139652339056726) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114775790) (lf 891809491833110576) (lf 17114775790) (lf 17114775790))) (node (node (lf 84122371432583) (lf 1008885487811067920) (lf 84122371432583) (lf 84122371432583)) (node (lf 62126769446953) (lf 4295393320) (lf 62126769446953) (lf 62126769446953)) (node (lf 778315) (lf 6789194527430081380360) (lf 778315) (lf 778315)) (lf 3326247)) (node (node (lf 10035389090457605750792) (lf 1008889885857513496) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4228243487) (lf 17046683692) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 6125057700878335901710) (lf 15638241477) (lf 15638241477)) (lf 3539291)) (node (node (lf 48932092846103) (lf 100059182333980) (lf 48932092846103) (lf 48932092846103)) (node (lf 110514274869385) (lf 1144037459110920244) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144045712696983726) (lf 135252279214136) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 112161125400604))) (node (node (node (lf 4630618117) (lf 1144031961552699459) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128457) (lf 8855220868584682405918) (lf 57727649128457) (lf 57727649128457)) (node (lf 48934106488855) (lf 1071975465952673819) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326211) (lf 972885280242204740) (lf 3326211) (lf 3326211))) (node (node (lf 42334217674763) (lf 117657408552976) (lf 42334217674763) (lf 42334217674763)) (node (lf 31339638464533) (lf 963880277192015912) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510338079) (lf 7969885227341442498568) (lf 6510338079) (lf 6510338079)) (lf 3408183)) (node (node (lf 936845489248256136) (lf 1008889885857579032) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1663171) (lf 963865983540789294) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 9933160468) (lf 15638257831) (lf 15638257831)) (lf 3375473)) (node (node (lf 972861642219094152) (lf 819750793317302300) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 128107668906121) (lf 117659958689846) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507191877809) (lf 135254426697816) (lf 132507191877809) (lf 132507191877809)) (lf 2953117731))) (node (node (node (lf 1543577607) (lf 711647907975233552) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060967) (lf 963857187447767070) (lf 61026184060967) (lf 61026184060967)) (node (lf 8191327264458147414166) (lf 8559928836122088685576) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3408145)) (node (node (lf 1171471) (lf 1080947480969052184) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 963865983540641836) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695248) (lf 6493893502061884063756) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3473729)) (node (node (lf 83572884127876) (lf 1143997876692058136) (lf 83572884127876) (lf 83572884127876)) (node (lf 12027736550504384708614) (lf 8855401021365870575662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145191) (lf 882787998927192086) (lf 16175145191) (lf 16175145191)) (lf 3441023)) (node (node (lf 14899470486) (lf 12214255644) (lf 14899470486) (lf 14899470486)) (node (lf 12249052438445024641036) (lf 1008918473160097856) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 69826975260727) (lf 8560081973902582349860) (lf 69826975260727) (lf 69826975260727)) (lf 112161125400620))) (node (node (node (lf 11208417415) (lf 79168327188496) (lf 11208417415) (lf 11208417415)) (node (lf 1450033) (lf 9371909846634584522782) (lf 1450033) (lf 1450033)) (node (lf 15101272279) (lf 108860778528776) (lf 15101272279) (lf 15101272279)) (lf 3408159)) (node (node (lf 783705509597364358) (lf 83566373699608) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737953443865) (lf 524332) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990885) (lf 7674638245168773726220) (lf 1990885) (lf 1990885)) (lf 3457353)) (node (node (lf 118209782161559) (lf 9371954879332323426328) (lf 118209782161559) (lf 118209782161559)) (node (lf 48933166964745) (lf 13422362676) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 118758396592166) (lf 1957999) (lf 1957999)) (lf 1143993478645571600)) (node (node (lf 125355399856260) (lf 1008918473160097820) (lf 125355399856260) (lf 125355399856260)) (node (lf 53331750395921) (lf 117661166649416) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577798361) (lf 891803994274971686) (lf 16577798361) (lf 16577798361)) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 1008918473160097827) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 86864908615710) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 9371954913417183887446) (lf 1728595) (lf 1728595)) (node (lf 70927023743073) (lf 972874285125926960) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 684626317392527492) (lf 8855256889685120040976) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 132503030849681) (lf 131948911951912) (lf 132503030849681) (lf 132503030849681)) (node (lf 1007691) (lf 7969786148149640167432) (lf 1007691) (lf 1007691)) (lf 3457325)) (node (node (lf 114908697059469) (lf 6715398552731947221016) (lf 114908697059469) (lf 114908697059469)) (node (lf 1441187619047669808) (lf 1080987063388209196) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15369543845) (lf 8781442890692871716878) (lf 15369543845) (lf 15369543845)) (lf 3440993)) (node (node (lf 48932092846089) (lf 131948911853596) (lf 48932092846089) (lf 48932092846089)) (node (lf 128107668906183) (lf 963870381587300406) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129856913457) (lf 127556503011396) (lf 62129856913457) (lf 62129856913457)) (lf 123156241842204))) (node (node (node (lf 9463472261) (lf 684626310076760080) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 10603626526) (lf 3154485291) (lf 3154485291)) (node (lf 103366625961301253300994070) (lf 6051162634893771505672) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3514795) (lf 936857582734803014) (lf 3514795) (lf 3514795))) (node (node (lf 24740957888517) (lf 9371954874934276915216) (lf 24740957888517) (lf 24740957888517)) (node (lf 11363446580124630417428) (lf 1080976068271767592) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 15101321431) (lf 8560226073697495678984) (lf 15101321431) (lf 15101321431)) (lf 3211577)) (node (node (lf 14161191059) (lf 7527091320773662916632) (lf 14161191059) (lf 14161191059)) (node (lf 97926681079912863791333380) (lf 109962840309806) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 96767089967126) (lf 16577781959) (lf 16577781959)) (lf 3277173)) (node (node (lf 972878684850651272) (lf 1008901980485435420) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8560262138234951729288) (lf 8265105215404137693238) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789224625) (lf 15570305128) (lf 132506789224625) (lf 132506789224625)) (lf 10939269160))) (node (node (node (lf 2617368583) (lf 9663905808) (lf 2617368583) (lf 2617368583)) (node (lf 91276186993368266130636814) (lf 8855337962174994251806) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1777753) (lf 82472499068936) (lf 1777753) (lf 1777753)) (lf 3277077)) (node (node (lf 25840603750407) (lf 711652307498156056) (lf 25840603750407) (lf 25840603750407)) (node (lf 1107986675685179542) (lf 4295393324) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709958062288) (lf 96766418878476) (lf 123709958062288) (lf 123709958062288)) (lf 3178821)) (node (node (lf 47830836387863) (lf 9371846792941266337816) (lf 47830836387863) (lf 47830836387863)) (node (lf 1035937878814244998) (lf 918834384642424884) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175145161) (lf 91270471270436) (lf 16175145161) (lf 16175145161)) (lf 89619861569552)) (node (node (lf 319523) (lf 109955995140124) (lf 319523) (lf 319523)) (node (lf 13758980293) (lf 15033172032) (lf 13758980293) (lf 13758980293)) (node (lf 16577880279) (lf 972867688056160292) (lf 16577880279) (lf 16577880279)) (lf 131952334995500))) (node (node (node (lf 1122313) (lf 783705503087034384) (lf 1122313) (lf 1122313)) (node (lf 62125695688749) (lf 3490021416) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101272217) (lf 135249057988616) (lf 15101272217) (lf 15101272217)) (lf 3522847)) (node (node (lf 9346855575561) (lf 10200875032) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416630936) (lf 139646432968748) (lf 12416630936) (lf 12416630936)) (node (lf 1892515) (lf 7969885229540465754124) (lf 1892515) (lf 1892515)) (lf 3490125)) (node (node (lf 118209782210711) (lf 86864908501020) (lf 118209782210711) (lf 118209782210711)) (node (lf 44535120437257) (lf 963882476215304244) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324271) (lf 101166881374256) (lf 69826438324271) (lf 69826438324271)) (lf 89620398637080)) (node (node (lf 88858040197222780681601030) (lf 15033171996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 62127843385361) (lf 9371909869724328706120) (lf 62127843385361) (lf 62127843385361)) (node (lf 16510681272) (lf 972868787567788070) (lf 16510681272) (lf 16510681272)) (lf 524323))))) (node (node (node (node (node (lf 90119) (lf 131952334995520) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 1144031961552699420) (lf 127005875364007) (lf 127005875364007)) (node (lf 132506252353741) (lf 8265105227498765598796) (lf 132506252353741) (lf 132506252353741)) (node (lf 2089087) (lf 7305793455477668479024) (lf 2089087) (lf 2089087))) (node (node (lf 40134926082057) (lf 1080943082922672144) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416605737) (lf 123151745122344) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272217) (lf 738665114269679624) (lf 15101272217) (lf 15101272217)) (lf 3309861)) (node (node (lf 44533509398543) (lf 83566373732376) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362592311) (lf 963882476215304236) (lf 4362592311) (lf 4362592311)) (node (lf 7852597349) (lf 936825696897597452) (lf 7852597349) (lf 7852597349)) (lf 3424599)) (node (node (lf 7896026205551422750854) (lf 10603446300) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 48933703852041) (lf 15033172020) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203907735727) (lf 130853695766576) (lf 140203907735727) (lf 140203907735727)) (lf 1008895936929988632))) (node (node (node (lf 7158066364012550996100) (lf 15033172035) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 1008893184392396830) (lf 26940786647049) (lf 26940786647049)) (node (lf 14497235140) (lf 11812167728) (lf 14497235140) (lf 14497235140)) (node (lf 3162371) (lf 7969885260326791331908) (lf 3162371) (lf 3162371))) (node (node (lf 900803498022609028) (lf 1008885487811166224) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16107577488) (lf 112155286831144) (lf 16107577488) (lf 16107577488)) (node (lf 14899888330) (lf 7305793433487435923464) (lf 14899888330) (lf 14899888330)) (lf 3178801)) (node (node (lf 114908697043081) (lf 8264925054926368129048) (lf 114908697043081) (lf 114908697043081)) (node (lf 1441222253865271344) (lf 819750793988456494) (lf 1441222253865271344) (lf 1441222253865271344)) (node (lf 7986864231) (lf 972855593428254734) (lf 7986864231) (lf 7986864231)) (lf 3309923)) (node (node (lf 101715094462613) (lf 4295327772) (lf 101715094462613) (lf 101715094462613)) (node (lf 114912455598217) (lf 109963377180726) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454063665) (lf 135253218738246) (lf 62129454063665) (lf 62129454063665)) (lf 89620801388574))) (node (node (node (lf 11074117765) (lf 6715299469142098378768) (lf 11074117765) (lf 11074117765)) (node (lf 11068262641749675245580) (lf 7379517371482252951582) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 135804250415255) (lf 8559919828922833928200) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293449) (lf 972891877311971408) (lf 3293449) (lf 3293449))) (node (node (lf 112709673787525) (lf 783709901133414424) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772698647) (lf 1008923970718318632) (lf 31339772698647) (lf 31339772698647)) (node (lf 17114587295) (lf 9076770936559321677832) (lf 17114587295) (lf 17114587295)) (lf 3473723)) (node (node (lf 29139004465171) (lf 9371765728147973521432) (lf 29139004465171) (lf 29139004465171)) (node (lf 15369609413) (lf 8855355985369596788782) (lf 15369609413) (lf 15369609413)) (node (lf 62129453998121) (lf 130851950936086) (lf 62129453998121) (lf 62129453998121)) (lf 3449251)) (node (node (lf 1279072873654468620) (lf 426012) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1053954476615417994) (lf 918844280247222336) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16510771410) (lf 16509829238) (lf 16510771410) (lf 16510771410)) (lf 123156241842216))) (node (node (node (lf 9597689991) (lf 711647909451644944) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221903) (lf 8855355976573503766558) (lf 131403519221903) (lf 131403519221903)) (node (lf 1549287205854838808) (lf 8559964864919107715080) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3375389)) (node (node (lf 87420906365063) (lf 86871619387416) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772813337) (lf 139646432870444) (lf 31339772813337) (lf 31339772813337)) (node (lf 942181) (lf 130851279847436) (lf 942181) (lf 942181)) (lf 3342661)) (node (node (lf 87421443301523) (lf 117657945423896) (lf 87421443301523) (lf 87421443301523)) (node (lf 48933166964805) (lf 1144014369366392884) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175161549) (lf 118758262374436) (lf 16175161549) (lf 16175161549)) (lf 89619861864464)) (node (node (lf 29140078370853) (lf 131948912050204) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758931085) (lf 1144031961552699456) (lf 13758931085) (lf 13758931085)) (node (lf 16577781975) (lf 7674638259462424887334) (lf 16577781975) (lf 16577781975)) (lf 1080959579020197934)))) (node (node (node (node (lf 1106053) (lf 13422362691) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 86864908582942) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 123709085524113) (lf 9372026965513663807564) (lf 123709085524113) (lf 123709085524113)) (node (lf 115457138711704186097745982) (lf 882802292578353200) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 79791760605869319544422404) (lf 8855220860888101011472) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 62126769446957) (lf 95661806960680) (lf 62126769446957) (lf 62126769446957)) (node (lf 761931) (lf 7674593206973476683784) (lf 761931) (lf 761931)) (lf 3227943)) (node (node (lf 44533509398537) (lf 918817891967926296) (lf 44533509398537) (lf 44533509398537)) (node (lf 4228309039) (lf 14362001452) (lf 4228309039) (lf 4228309039)) (node (lf 7852564517) (lf 96766553096206) (lf 7852564517) (lf 7852564517)) (lf 3359067)) (node (node (lf 48929945346069) (lf 1144001175226662940) (lf 48929945346069) (lf 48929945346069)) (node (lf 114912455614661) (lf 1080981565829988404) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080995317913796782) (lf 108863999754296) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 10939105308))) (node (node (node (lf 4630585349) (lf 17046683715) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 7527055295275178770462) (lf 57727112224777) (lf 57727112224777)) (node (lf 14497120404) (lf 1048603) (lf 14497120404) (lf 14497120404)) (node (lf 3260675) (lf 8560226106682844512324) (lf 3260675) (lf 3260675))) (node (node (lf 111060205011083) (lf 112159850332176) (lf 111060205011083) (lf 111060205011083)) (node (lf 31339638579237) (lf 131948912050216) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826911) (lf 9076680864566774104072) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 936828446616682632) (lf 918817891967991832) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 680003) (lf 8855256906177794457646) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 101165002326036) (lf 16040927463) (lf 16040927463)) (lf 3342697)) (node (node (lf 119307280490633) (lf 123151745122332) (lf 119307280490633) (lf 119307280490633)) (node (lf 128107668971721) (lf 8265060179407863906358) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175194289) (lf 13959692368) (lf 16175194289) (lf 16175194289)) (lf 963857187447791646))) (node (node (node (lf 13221798021) (lf 83572547584016) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510409228) (lf 9371765731446508404766) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122609976533143) (lf 6124958618387998687240) (lf 122609976533143) (lf 122609976533143)) (lf 3244301)) (node (node (lf 112159850864778) (lf 918817891967795224) (lf 112159850864778) (lf 112159850864778)) (node (lf 65424633159703) (lf 1144046255204073512) (lf 65424633159703) (lf 65424633159703)) (node (lf 106390194929471084095537232) (lf 74775381573640) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3375425)) (node (node (lf 10182836929063844724740) (lf 963853888912883736) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12027664485213765386246) (lf 131953073193006) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13282128667113555558440) (lf 8560036930209727168534) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359103)) (node (node (lf 10551960982613777399822) (lf 139646432870428) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100344237589254090412032012) (lf 1144024264971190336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 204517015322676) (lf 747687706687225892) (lf 204517015322676) (lf 204517015322676)) (lf 100066497314860))) (node (node (node (lf 10134610055) (lf 8855148803294062952464) (lf 10134610055) (lf 10134610055)) (node (lf 130853696299150) (lf 139648580960286) (lf 130853696299150) (lf 130853696299150)) (node (lf 14564384969) (lf 96766150443016) (lf 14564384969) (lf 14564384969)) (lf 3490077)) (node (node (lf 96217938911367) (lf 9371657641756916432920) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737953542185) (lf 1144014369366392876) (lf 35737953542185) (lf 35737953542185)) (node (lf 942147) (lf 6125057699778824273932) (lf 942147) (lf 942147)) (lf 3260743)) (node (node (lf 118208171548823) (lf 8265105198911463276568) (lf 118208171548823) (lf 118208171548823)) (node (lf 57729796874311) (lf 123151745286196) (lf 57729796874311) (lf 57729796874311)) (node (lf 1974477) (lf 96768163708966) (lf 1974477) (lf 1974477)) (lf 1008895936393117712)) (node (node (lf 88255274414891845003001860) (lf 1144024264971190300) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62127843418185) (lf 112163608428616) (lf 62127843418185) (lf 62127843418185)) (node (lf 140204310323415) (lf 7231952430489609371686) (lf 140204310323415) (lf 140204310323415)) (lf 117653516083252)))) (node (node (node (node (lf 1597573) (lf 13691543628) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 1080950779504033822) (lf 57727112241189) (lf 57727112241189)) (node (lf 1080978823225868432) (lf 131956428636256) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114775774) (lf 9076734929752535203888) (lf 17114775774) (lf 17114775774))) (node (node (lf 84122371432581) (lf 1143993478645448720) (lf 84122371432581) (lf 84122371432581)) (node (lf 62125695639569) (lf 426024) (lf 62125695639569) (lf 62125695639569)) (node (lf 1007711) (lf 7231916385199915925512) (lf 1007711) (lf 1007711)) (lf 3457321)) (node (node (lf 10035389090457605734408) (lf 1080947480969183256) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8523341871) (lf 1008923970718318636) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 8560027918612425900046) (lf 15638241445) (lf 15638241445)) (lf 3318163)) (node (node (lf 31337759285257) (lf 4295295004) (lf 31337759285257) (lf 31337759285257)) (node (lf 119311039013063) (lf 1144046255204073524) (lf 119311039013063) (lf 119311039013063)) (node (lf 1974385) (lf 12349079608) (lf 1974385) (lf 1974385)) (lf 1335324))) (node (node (node (lf 2483200005) (lf 1144037461594194016) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999369) (lf 9371729702649489375262) (lf 57728185999369) (lf 57728185999369)) (node (lf 65426915254295) (lf 118755846742104) (lf 65426915254295) (lf 65426915254295)) (node (lf 3350935) (lf 1071964472044535876) (lf 3350935) (lf 3350935))) (node (node (lf 24740957921293) (lf 123154966773776) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864357) (lf 1144024264971190312) (lf 64325255864357) (lf 64325255864357)) (node (lf 8523604055) (lf 8560181037701221892104) (lf 8523604055) (lf 8523604055)) (lf 3424567)) (node (node (lf 936845489248239752) (lf 1080947480969248792) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1728707) (lf 1008901980485582894) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 792714906867990548) (lf 16577847527) (lf 16577847527)) (lf 3457393)) (node (node (lf 972878684850667668) (lf 95661806960668) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8560262142083443769540) (lf 123157516910646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145169) (lf 14496563288) (lf 16175145169) (lf 16175145169)) (lf 10939105320))) (node (node (node (lf 2617319431) (lf 79167790219280) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060943) (lf 1008893184392560670) (lf 61026184060943) (lf 61026184060943)) (node (lf 9076798002144061571222) (lf 639585922467348488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3457297)) (node (node (lf 17043571204107) (lf 1143997876691763224) (lf 17043571204107) (lf 17043571204107)) (node (lf 101167352037526) (lf 1008901980485435436) (lf 101167352037526) (lf 101167352037526)) (node (lf 12987084341976450662480) (lf 7674485122781442850828) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3506497)) (node (node (lf 1237015) (lf 109961363914776) (lf 1237015) (lf 1237015)) (node (lf 118210990497927) (lf 8855446057362144362542) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789404873) (lf 891795198181949462) (lf 132506789404873) (lf 132506789404873)) (lf 3506559)) (node (node (lf 14899470478) (lf 963870381587218460) (lf 14899470478) (lf 14899470478)) (node (lf 12249052440094493409292) (lf 1080976068271767616) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 69826975031351) (lf 792723702961012772) (lf 69826975031351) (lf 69826975031351)) (lf 1335340))) (node (node (node (lf 13355901063) (lf 900799095143464976) (lf 13355901063) (lf 13355901063)) (node (lf 26941189365801) (lf 9371954882630858309662) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709622509721) (lf 118756383326216) (lf 123709622509721) (lf 123709622509721)) (lf 3440927)) (node (node (lf 783713206245908618) (lf 819738698689347608) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11511025036863824265240) (lf 117653516058668) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1876131) (lf 7969786150348663422988) (lf 1876131) (lf 1876131)) (lf 3375437)) (node (node (lf 118208171532435) (lf 9372026936926361485336) (lf 118208171532435) (lf 118208171532435)) (node (lf 57729259986953) (lf 963880277192015924) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574827) (lf 127554489745446) (lf 69826572574827) (lf 69826572574827)) (lf 711652308504789016)) (node (node (lf 125355399856260) (lf 1080976068271767580) (lf 125355399856260) (lf 125355399856260)) (node (lf 62127843418129) (lf 123158724870216) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577798329) (lf 8560226090190170095654) (lf 16577798329) (lf 16577798329)) (lf 12214362166)))) (node (node (node (node (lf 1204363) (lf 1144026463994478659) (lf 1204363) (lf 1204363)) (node (lf 31338833174537) (lf 819741997224263710) (lf 31338833174537) (lf 31338833174537)) (node (lf 1761491) (lf 9372026971011221946454) (lf 1761491) (lf 1761491)) (node (lf 70927023743041) (lf 1044931879163985968) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 7379382255801213173892) (lf 9371765723749927010320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879694480) (lf 100059853537320) (lf 11879694480) (lf 11879694480)) (node (lf 104576584825608356753915930) (lf 8560081958509419560968) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3506477)) (node (node (lf 97316511015049) (lf 783709902341521432) (lf 97316511015049) (lf 97316511015049)) (node (lf 11806492703664705568816) (lf 1144037459110920236) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1892455) (lf 882783600880680974) (lf 1892455) (lf 1892455)) (lf 3473761)) (node (node (lf 10330573028832560988180) (lf 139646432772124) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 119310502125705) (lf 1008906378532094006) (lf 119310502125705) (lf 119310502125705)) (node (lf 70926084202577) (lf 135253084520516) (lf 70926084202577) (lf 70926084202577)) (lf 131952334995484))) (node (node (node (lf 10000343173) (lf 5829855753602429288464) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131685) (lf 963857187447668766) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038939215151126) (lf 6493884492663606050824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 8560262136579375169606) (lf 3547567) (lf 3547567))) (node (node (lf 42333143932933) (lf 9372026932528314974224) (lf 42333143932933) (lf 42333143932933)) (node (lf 11363716797751741530132) (lf 1144026463994478632) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 17114603743) (lf 9076734907762302648328) (lf 17114603743) (lf 17114603743)) (lf 3277113)) (node (node (lf 14161207443) (lf 100065759117336) (lf 14161207443) (lf 14161207443)) (node (lf 11953940559313576148996) (lf 9371846805035894243374) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 101165136543766) (lf 16577781927) (lf 16577781927)) (lf 3309941)) (node (node (lf 237595) (lf 1080959575597105180) (lf 237595) (lf 237595)) (node (lf 8560262142083443769480) (lf 8855401025763917086774) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1085498367650955440) (lf 135255903092846) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 109962102112296))) (node (node (node (lf 4764852231) (lf 1008885487810871312) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122169894) (lf 9371846796239801221150) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332287348809) (lf 6493929528659879837704) (lf 53332287348809) (lf 53332287348809)) (lf 3326229)) (node (node (lf 81604190059559036492267526) (lf 6715326495137909162008) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135252212498582) (lf 112155286732844) (lf 135252212498582) (lf 135252212498582)) (node (lf 15101313240) (lf 101164465455116) (lf 15101313240) (lf 15101313240)) (lf 3195205)) (node (node (lf 47832447000599) (lf 112160387203096) (lf 47832447000599) (lf 47832447000599)) (node (lf 8486466154191170060422) (lf 12214255668) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 96768029491236) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 89619861700624)) (node (node (lf 352291) (lf 112155286831132) (lf 352291) (lf 352291)) (node (lf 112713566560397) (lf 16107044928) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880247) (lf 9076843009546522525732) (lf 16577880247) (lf 16577880247)) (lf 139648916504620))) (node (node (node (lf 13745036271623) (lf 79168327221264) (lf 13745036271623) (lf 13745036271623)) (node (lf 35737416622121) (lf 4295327784) (lf 35737416622121) (lf 35737416622121)) (node (lf 1777865) (lf 9127854088) (lf 1777865) (lf 1777865)) (lf 3178789)) (node (node (lf 26939175854093) (lf 1008889885857480728) (lf 26939175854093) (lf 26939175854093)) (node (lf 516147) (lf 13422362668) (lf 516147) (lf 516147)) (node (lf 1990891) (lf 891789700623810572) (lf 1990891) (lf 1990891)) (lf 3539277)) (node (node (lf 7895918115861830975622) (lf 819741997224149020) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 57730333745221) (lf 1008918473160097844) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503584177088541573166) (lf 107763951239216) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 89620398735384)) (node (node (lf 88859811084653856798556166) (lf 16107044892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192721) (lf 117661435084876) (lf 62128917192721) (lf 62128917192721)) (node (lf 16510550200) (lf 9076843010646034153510) (lf 16510550200) (lf 16510550200)) (lf 1335360))))) (node (node (node (node (node (lf 155655) (lf 139648916504640) (lf 155655) (lf 155655)) (node (lf 819750800901554310) (lf 1144037459110920220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 123709085556881) (lf 8855401037858544992332) (lf 123709085556881) (lf 123709085556881)) (node (lf 70927023792239) (lf 7674728336952530599984) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 79790579942186610048679940) (lf 1143993478645383184) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055115281) (lf 131948911886376) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564270233) (lf 6494001586253917896712) (lf 14564270233) (lf 14564270233)) (lf 3326245)) (node (node (lf 26939175837705) (lf 819738698689380376) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362592303) (lf 1008918473160097836) (lf 4362592303) (lf 4362592303)) (node (lf 7047258181) (lf 972854493916626956) (lf 7047258181) (lf 7047258181)) (lf 3490135)) (node (node (lf 1253401) (lf 963857187447488540) (lf 1253401) (lf 1253401)) (node (lf 57729796874249) (lf 16107044916) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773485231) (lf 11812110384) (lf 140203773485231) (lf 140203773485231)) (lf 1143997876692082712))) (node (node (node (lf 872488965) (lf 16107462768) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 1080950779504066590) (lf 57727649128485) (lf 57727649128485)) (node (lf 118761350267028) (lf 1007732) (lf 118761350267028) (lf 118761350267028)) (node (lf 3195139) (lf 8560181070686570725444) (lf 3195139) (lf 3195139))) (node (node (lf 1138699) (lf 1080943082922835984) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 524328) (lf 3691421747) (lf 3691421747)) (node (lf 6510321741) (lf 7674728314962298044424) (lf 6510321741) (lf 6510321741)) (lf 3211569)) (node (node (lf 114910844559501) (lf 8855220865286147522584) (lf 114910844559501) (lf 114910844559501)) (node (lf 565315) (lf 7527091332868290822190) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 82473304375316) (lf 7449927751) (lf 7449927751)) (lf 3178857)) (node (node (lf 101715094462601) (lf 112155286667292) (lf 101715094462601) (lf 101715094462601)) (node (lf 128107668906181) (lf 9371846809433940754486) (lf 128107668906181) (lf 128107668906181)) (node (lf 13577380161132323012656) (lf 13288603718) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 918821190502998046))) (node (node (node (lf 13221601413) (lf 684626312492679184) (lf 13221601413) (lf 13221601413)) (node (lf 1351106279510458404) (lf 100066161770526) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 135804116164807) (lf 630578723212591112) (lf 135804116164807) (lf 135804116164807)) (node (lf 3326217) (lf 1071971069114302544) (lf 3326217) (lf 3326217))) (node (node (lf 79174300680324) (lf 83566373601304) (lf 79174300680324) (lf 79174300680324)) (node (lf 65424767508503) (lf 1144031961552699432) (lf 65424767508503) (lf 65424767508503)) (node (lf 1144037465621446814) (lf 972852294893371400) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3506491)) (node (node (lf 29139004497941) (lf 900803493190172696) (lf 29139004497941) (lf 29139004497941)) (node (lf 13758931077) (lf 9371864819434403758126) (lf 13758931077) (lf 13758931077)) (node (lf 13282160193960349040712) (lf 135249997512726) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3187075)) (node (node (lf 10478164980977407000588) (lf 117653515960348) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1679437) (lf 13422362688) (lf 1679437) (lf 1679437)) (node (lf 204517015437412) (lf 6494001601647080685604) (lf 204517015437412) (lf 204517015437412)) (lf 95660598984739))) (node (node (node (lf 10134560903) (lf 711647910256951312) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 117658348077086) (lf 131403384938639) (lf 131403384938639)) (node (lf 12691792317210438467608) (lf 675614719486377992) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3391773)) (node (node (lf 96216999387271) (lf 7895918115857467949080) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737953558569) (lf 12214255660) (lf 35737953558569) (lf 35737953558569)) (node (lf 827459) (lf 9396191244) (lf 827459) (lf 827459)) (lf 3162439)) (node (node (lf 100615582834835) (lf 123155503644696) (lf 100615582834835) (lf 100615582834835)) (node (lf 57729259987013) (lf 112155286831156) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925325) (lf 127554355527716) (lf 1925325) (lf 1925325)) (lf 918823943845543952)) (node (node (lf 29140078338053) (lf 139646432968732) (lf 29140078338053) (lf 29140078338053)) (node (lf 936861435992506508) (lf 1080987063388209216) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577781943) (lf 7969786164642314584102) (lf 16577781943) (lf 16577781943)) (lf 100066497314868)))) (node (node (node (node (lf 1138821) (lf 1008916278633300040) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 86865713889310) (lf 26940786663461) (lf 26940786663461)) (node (lf 132505178546321) (lf 123159664394326) (lf 132505178546321) (lf 132505178546321)) (node (lf 115457101795695841518534718) (lf 7674737344151785357360) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 79791760605869320014209030) (lf 918813493921480720) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 62125695672337) (lf 1008901980485435432) (lf 62125695672337) (lf 62125695672337)) (node (lf 1007709) (lf 7969741112153366380552) (lf 1007709) (lf 1007709)) (lf 3260711)) (node (node (lf 10035244958226898321416) (lf 10200907800) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4228309023) (lf 15033172012) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 135249460641806) (lf 6778560549) (lf 6778560549)) (lf 3391835)) (node (node (lf 31337759301641) (lf 2953117724) (lf 31337759301641) (lf 31337759301641)) (node (lf 119310502125765) (lf 1144031961552699444) (lf 119310502125765) (lf 119310502125765)) (node (lf 1144046262788374702) (lf 114361557975096) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 95668450738204))) (node (node (node (lf 1409392645) (lf 1008923970718318627) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061833) (lf 95668115193886) (lf 31339370061833) (lf 31339370061833)) (node (lf 1761367) (lf 1048699) (lf 1761367) (lf 1761367)) (node (lf 3285391) (lf 936856483223175236) (lf 3285391) (lf 3285391))) (node (node (lf 1155085) (lf 8265060158517142978576) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 139646432968744) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510338135) (lf 882780302345797640) (lf 6510338135) (lf 6510338135)) (lf 3473717)) (node (node (lf 7674638247921714299016) (lf 10200973336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1614019) (lf 9371765740242601426990) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 118757188632596) (lf 16577798375) (lf 16577798375)) (lf 3162479)) (node (node (lf 119309428007049) (lf 131948911886364) (lf 119309428007049) (lf 119309428007049)) (node (lf 119311039013001) (lf 8855355989767643299894) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192074449) (lf 127557845188696) (lf 132507192074449) (lf 132507192074449)) (lf 1008895937332641822))) (node (node (node (lf 7231862348606289805445) (lf 8855121781696298680336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1433647) (lf 918821190502973470) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 6493893499862860808200) (lf 135804116066455) (lf 135804116066455)) (lf 3162383)) (node (node (lf 112159649513604) (lf 10200776728) (lf 112159649513604) (lf 112159649513604)) (node (lf 93696104730989123407855654) (lf 819750793317302316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12986944728738600517712) (lf 1107960283714732040) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408193)) (node (node (lf 10268876947) (lf 1008889885857677336) (lf 10268876947) (lf 10268876947)) (node (lf 12027736542807803314182) (lf 139649654702126) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960348811304) (lf 7674638250666331865110) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3383707)) (node (node (lf 10671538318) (lf 100059853537308) (lf 10671538318) (lf 10671538318)) (node (lf 12248998395249496195084) (lf 13690830912) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023543) (lf 6789194542823244169252) (lf 2023543) (lf 2023543)) (lf 10939269164))) (node (node (node (lf 11208351879) (lf 9371657637358869921808) (lf 11208351879) (lf 11208351879)) (node (lf 1071953480082833550) (lf 8265105202209998159902) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1777879) (lf 101164197019656) (lf 1777879) (lf 1777879)) (lf 3522845)) (node (node (lf 6420178585566483398790) (lf 83565836828696) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737953542169) (lf 109955995140140) (lf 35737953542169) (lf 35737953542169)) (node (lf 106994141370981130044981282) (lf 6493992581253686394892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293511)) (node (node (lf 100615582834823) (lf 8855401009271242670104) (lf 100615582834823) (lf 100615582834823)) (node (lf 44535120453641) (lf 131948912050228) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876173) (lf 101166210285606) (lf 1876173) (lf 1876173)) (lf 1080953530431176720)) (node (node (lf 11074289796) (lf 13690830876) (lf 11074289796) (lf 11074289796)) (node (lf 44535388905489) (lf 8855355999663247949896) (lf 44535388905489) (lf 44535388905489)) (node (lf 140204310192311) (lf 828753599491670054) (lf 140204310192311) (lf 140204310192311)) (lf 123156241842228)))) (node (node (node (node (lf 1138823) (lf 13690830915) (lf 1138823) (lf 1138823)) (node (lf 31339370061863) (lf 1144001175226744862) (lf 31339370061863) (lf 31339370061863)) (node (lf 1080987069898653840) (lf 139653010145376) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 17114710238) (lf 936845488106897456) (lf 17114710238) (lf 17114710238))) (node (node (lf 110511187370117) (lf 100065222246416) (lf 110511187370117) (lf 110511187370117)) (node (lf 62126769446929) (lf 117653515960360) (lf 62126769446929) (lf 62126769446929)) (node (lf 778267) (lf 7305703361494888349704) (lf 778267) (lf 778267)) (lf 3375405)) (node (node (lf 79724190736521) (lf 1143997876691894296) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341855) (lf 1080981565829988396) (lf 8523341855) (lf 8523341855)) (node (lf 1876165) (lf 8560036925811680657422) (lf 1876165) (lf 1876165)) (lf 3375457)) (node (node (lf 48929945329673) (lf 327708) (lf 48929945329673) (lf 48929945329673)) (node (lf 128107132035271) (lf 918834384642506806) (lf 128107132035271) (lf 128107132035271)) (node (lf 70926084202601) (lf 108864805060676) (lf 70926084202601) (lf 70926084202601)) (lf 548892))) (node (node (node (lf 4630683653) (lf 1144046257687216240) (lf 4630683653) (lf 4630683653)) (node (lf 89462576903014139050622984) (lf 86865713987614) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 65426780905495) (lf 5239505895649074839560) (lf 65426780905495) (lf 65426780905495)) (node (lf 3449251) (lf 7969930297422576746566) (lf 3449251) (lf 3449251))) (node (node (lf 42333143965709) (lf 131951059927056) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864341) (lf 13690830888) (lf 64325255864341) (lf 64325255864341)) (node (lf 6376054815) (lf 891787501600555016) (lf 6376054815) (lf 6376054815)) (lf 3506487)) (node (node (lf 1543675923) (lf 1143997876691959832) (lf 1543675923) (lf 1543675923)) (node (lf 1613893) (lf 1080959575597252654) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 972858891963138068) (lf 16040911047) (lf 16040911047)) (lf 3482023)) (node (node (lf 7969822186296669536392) (lf 11677319196) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7969930299079227113608) (lf 131953610063926) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145137) (lf 130857453863016) (lf 16175145137) (lf 16175145137)) (lf 10939170856))) (node (node (node (lf 4764803079) (lf 79168327090192) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810471) (lf 1080950779504230430) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076770979996205891734) (lf 81372987424776) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3490065)) (node (node (lf 25840603766799) (lf 711652306961285144) (lf 25840603766799) (lf 25840603766799)) (node (lf 135252279746726) (lf 1144009971319816236) (lf 135252279746726) (lf 135252279746726)) (node (lf 12987084341976316444752) (lf 90169349013516) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3522881)) (node (node (lf 17044108140563) (lf 7896107267041817853976) (lf 17044108140563) (lf 17044108140563)) (node (lf 1035945575462789314) (lf 9371954891426951331886) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257865) (lf 936831194455736342) (lf 15638257865) (lf 15638257865)) (lf 3539327)) (node (node (lf 122056462221454) (lf 1008906378532012060) (lf 122056462221454) (lf 122056462221454)) (node (lf 114912724082885) (lf 1144026463994478656) (lf 114912724082885) (lf 114912724082885)) (node (lf 13798732086116386390070) (lf 891802894763343908) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 123151745122339))) (node (node (node (lf 13356032135) (lf 9664004112) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 9372026940224896368670) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564384921) (lf 127552476479496) (lf 14564384921) (lf 14564384921)) (lf 3473695)) (node (node (lf 783713206245908614) (lf 83567179005976) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11511056563710617518104) (lf 123151745286188) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1925351) (lf 8560081960708442816524) (lf 1925351) (lf 1925351)) (lf 3391821)) (node (node (lf 100615985488007) (lf 86864371630108) (lf 100615985488007) (lf 100615985488007)) (node (lf 48933703852101) (lf 1144024264971190324) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574823) (lf 135251071254566) (lf 69826572574823) (lf 69826572574823)) (lf 89620398538776)) (node (node (lf 1368103) (lf 1144026463994478620) (lf 1368103) (lf 1368103)) (node (lf 62128917192777) (lf 131954818023496) (lf 62128917192777) (lf 62128917192777)) (node (lf 15638143161) (lf 936839990548758566) (lf 15638143161) (lf 15638143161)) (lf 1008906383028650038)))) (node (node (node (node (lf 1335435) (lf 14362632278) (lf 1335435) (lf 1335435)) (node (lf 57728185999399) (lf 86865713922078) (lf 57728185999399) (lf 57728185999399)) (node (lf 1990867) (lf 9396248588) (lf 1990867) (lf 1990867)) (node (lf 70927023611969) (lf 96765614129200) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 900799099506311300) (lf 900799095143661584) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16107577518) (lf 900819985864507432) (lf 16107577518) (lf 16107577518)) (node (lf 1827027) (lf 9076590792574226530312) (lf 1827027) (lf 1827027)) (lf 3522861)) (node (node (lf 114908697059465) (lf 7527055291976643887128) (lf 114908697059465) (lf 114908697059465)) (node (lf 1441222253865320504) (lf 1144046255204073516) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7449944167) (lf 7969930266636251168782) (lf 7449944167) (lf 7449944167)) (lf 3490145)) (node (node (lf 10330573028832560988168) (lf 95660598984732) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 128106595147913) (lf 1080963973643763766) (lf 128106595147913) (lf 128106595147913)) (node (lf 70926084202545) (lf 13154385988) (lf 70926084202545) (lf 70926084202545)) (lf 139648916504604))) (node (node (node (lf 11074084997) (lf 684626310882066448) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131661) (lf 1008893184392462366) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441748167) (lf 7305541231908302716936) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178761) (lf 972886379753832518) (lf 3178761) (lf 3178761))) (node (node (lf 42334217805837) (lf 711652306021744664) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 15033172008) (lf 1499191) (lf 1499191)) (node (lf 15101321375) (lf 936823497874341896) (lf 15101321375) (lf 15101321375)) (lf 3359035)) (node (node (lf 115458788458643) (lf 7896026202248525037592) (lf 115458788458643) (lf 115458788458643)) (node (lf 13758963909) (lf 112161863598126) (lf 13758963909) (lf 13758963909)) (node (lf 15503777959) (lf 108861718052886) (lf 15503777959) (lf 15503777959)) (lf 3342709)) (node (node (lf 253979) (lf 1144009971319816220) (lf 253979) (lf 253979)) (node (lf 8560262142083443753096) (lf 9371909859828724056118) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990771) (lf 15972958318) (lf 1990771) (lf 1990771)) (lf 109955995164712))) (node (node (node (lf 2617434119) (lf 1143993478645252112) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169870) (lf 112160789856286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332287348761) (lf 7231799291609604079624) (lf 53332287348761) (lf 53332287348761)) (lf 3162391)) (node (node (lf 9961448974183116652550) (lf 711652308303462424) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1515577) (lf 426028) (lf 1515577) (lf 1515577)) (node (lf 15101313232) (lf 114358605185036) (lf 15101313232) (lf 15101313232)) (lf 3227973)) (node (node (lf 30238650327059) (lf 7896125281440327368728) (lf 30238650327059) (lf 30238650327059)) (node (lf 1035945575395639430) (lf 963870381587218484) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958123) (lf 101166076067876) (lf 1958123) (lf 1958123)) (lf 783715955024183312)) (node (node (lf 417827) (lf 524316) (lf 417827) (lf 417827)) (node (lf 14027432133) (lf 17046683712) (lf 14027432133) (lf 14027432133)) (node (lf 17114783975) (lf 1044925282094219300) (lf 17114783975) (lf 17114783975)) (lf 139646432993324))) (node (node (node (lf 22541666164743) (lf 79169132527632) (lf 22541666164743) (lf 22541666164743)) (node (lf 35737416622097) (lf 112155286667304) (lf 35737416622097) (lf 35737416622097)) (node (lf 14564270233) (lf 6493992579054663139336) (lf 14564270233) (lf 14564270233)) (lf 3195173)) (node (node (lf 44531361898509) (lf 1080947480969150488) (lf 44531361898509) (lf 44531361898509)) (node (lf 516139) (lf 1080973869248479276) (lf 516139) (lf 516139)) (node (lf 1925283) (lf 7969930265536739541004) (lf 1925283) (lf 1925283)) (lf 3178833)) (node (node (lf 7896026205551489900690) (lf 86865713807388) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 48933166948361) (lf 1080976068271767604) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503584177088541540398) (lf 108863462883376) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 10939990040)) (node (node (lf 88859811120682653817520134) (lf 17046683676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12396716465226405969936) (lf 123158993305676) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 135255501242552) (lf 1044926381605847078) (lf 135255501242552) (lf 135255501242552)) (lf 548928))))) (node (node (node (node (node (lf 155659) (lf 139646432993344) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 1144046255204073500) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132505178579089) (lf 9371909871923351961676) (lf 132505178579089) (lf 132505178579089)) (node (lf 115457138711704186634747966) (lf 7969876242132420296752) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 79791760533807327459983364) (lf 783705504295010320) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 62125695672361) (lf 139646432804904) (lf 62125695672361) (lf 62125695672361)) (node (lf 778333) (lf 6789149491433807593480) (lf 778333) (lf 778333)) (lf 3162407)) (node (node (lf 44531361882121) (lf 83567179038744) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362592287) (lf 1080976068271767596) (lf 4362592287) (lf 4362592287)) (node (lf 7047258149) (lf 90169483231246) (lf 7047258149) (lf 7047258149)) (lf 3211609)) (node (node (lf 13745439023113) (lf 1008893184392282140) (lf 13745439023113) (lf 13745439023113)) (node (lf 57730333745161) (lf 17046683700) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773452463) (lf 135251742343216) (lf 140203773452463) (lf 140203773452463)) (lf 89620801110044))) (node (node (node (lf 1409359877) (lf 16107044931) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 1144001175226777630) (lf 31338833158153) (lf 31338833158153)) (node (lf 14497235092) (lf 16509747227) (lf 14497235092) (lf 14497235092)) (node (lf 3219847) (lf 891820486949388356) (lf 3219847) (lf 3219847))) (node (node (lf 1006739467) (lf 1143993478645547024) (lf 1006739467) (lf 1006739467)) (node (lf 3557187603) (lf 117653516058664) (lf 3557187603) (lf 3557187603)) (node (lf 6510321693) (lf 7969876220142187741192) (lf 6510321693) (lf 6510321693)) (lf 3244337)) (node (node (lf 114910844559497) (lf 819738698689445912) (lf 114910844559497) (lf 114910844559497)) (node (lf 581699) (lf 100067235512366) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 90169885884436) (lf 7449927719) (lf 7449927719)) (lf 3211625)) (node (node (lf 119307280507017) (lf 360476) (lf 119307280507017) (lf 119307280507017)) (node (lf 119310502109321) (lf 112162400469046) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194345) (lf 118761215164496) (lf 16175194345) (lf 16175194345)) (lf 10940039198))) (node (node (node (lf 11074183301) (lf 7379382255796850196496) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458380) (lf 8264961087021922041886) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 118211661586583) (lf 78074452492296) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 114357800173648) (lf 3178765) (lf 3178765))) (node (node (lf 918813498284261508) (lf 819738698689249304) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65424633258023) (lf 1080987063388209192) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843297) (lf 9076842994153359736840) (lf 1843297) (lf 1843297)) (lf 3522875)) (node (node (lf 29138736029701) (lf 918817891968090136) (lf 29138736029701) (lf 29138736029701)) (node (lf 8412634141899923931268) (lf 117659421818926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040680) (lf 10067378198) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3219847)) (node (node (lf 1302559) (lf 123151745187868) (lf 1302559) (lf 1302559)) (node (lf 44535388872717) (lf 963880277192015936) (lf 44535388872717) (lf 44535388872717)) (node (lf 204517015437364) (lf 6789149506826970382372) (lf 204517015437364) (lf 204517015437364)) (lf 95668450738220))) (node (node (node (lf 11208302727) (lf 86871082516496) (lf 11208302727) (lf 11208302727)) (node (lf 96768768655502) (lf 123155906297886) (lf 96768768655502) (lf 96768768655502)) (node (lf 1549291054346862616) (lf 90169080578056) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3440925)) (node (node (lf 96217938927759) (lf 8264852997332330070040) (lf 96217938927759) (lf 96217938927759)) (node (lf 35737953558553) (lf 963870381587218476) (lf 35737953558553) (lf 35737953558553)) (node (lf 876647) (lf 135249326424076) (lf 876647) (lf 876647)) (lf 3211591)) (node (node (lf 87421443301511) (lf 131951596797976) (lf 87421443301511) (lf 87421443301511)) (node (lf 40136939708425) (lf 524340) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974501) (lf 135250937036836) (lf 1974501) (lf 1974501)) (lf 10939924496)) (node (node (lf 55528894341157) (lf 13422362652) (lf 55528894341157) (lf 55528894341157)) (node (lf 1712209) (lf 1144037459110920256) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 8560081975002093977638) (lf 16577650871) (lf 16577650871)) (lf 10939269172)))) (node (node (node (node (lf 1204357) (lf 1144024264971190339) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 10603528222) (lf 31338833174565) (lf 31338833174565)) (node (lf 132506252353681) (lf 131955757547606) (lf 132506252353681) (lf 132506252353681)) (node (lf 140204243271902) (lf 7969885249331675054128) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 79791760605869320014209028) (lf 9664102416) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 35737416572945) (lf 1144009971319816232) (lf 35737416572945) (lf 35737416572945)) (node (lf 761883) (lf 747672313524437000) (lf 761883) (lf 761883)) (lf 3309863)) (node (node (lf 10035389090457605750796) (lf 963853888912719896) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8523341879) (lf 16107044908) (lf 8523341879) (lf 8523341879)) (node (lf 1908965) (lf 9530507278) (lf 1908965) (lf 1908965)) (lf 3490139)) (node (node (lf 48929945346057) (lf 3489988636) (lf 48929945346057) (lf 48929945346057)) (node (lf 128106595147973) (lf 1080987063388209204) (lf 128106595147973) (lf 128106595147973)) (node (lf 1144046262788341934) (lf 118759604551736) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 10939269148))) (node (node (node (lf 2483134469) (lf 1008923975214694486) (lf 2483134469) (lf 2483134469)) (node (lf 57728186064937) (lf 7895990176750040891422) (lf 57728186064937) (lf 57728186064937)) (node (lf 65426915254343) (lf 972867687720615972) (lf 65426915254343) (lf 65426915254343)) (node (lf 3293443) (lf 8560262135479863541828) (lf 3293443) (lf 3293443))) (node (node (lf 24740957888523) (lf 9371864802941729341456) (lf 24740957888523) (lf 24740957888523)) (node (lf 64324987412517) (lf 13422362664) (lf 64324987412517) (lf 64324987412517)) (node (lf 8523620447) (lf 7674737322161552801800) (lf 8523620447) (lf 8523620447)) (lf 3359031)) (node (node (lf 936845489248256140) (lf 963853888912785432) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1630403) (lf 11677466670) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 135249863294996) (lf 15638257863) (lf 15638257863)) (lf 3285391)) (node (node (lf 828746454143238280) (lf 139646432804892) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 128107132035209) (lf 9371864823832450269238) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507192074417) (lf 130856380121176) (lf 132507192074417) (lf 132507192074417)) (lf 1080953531370700830))) (node (node (node (lf 1006706695) (lf 9371630615761105649680) (lf 1006706695) (lf 1006706695)) (node (lf 26941189316623) (lf 10603724830) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061571270) (lf 7674485120582419595272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244303)) (node (node (lf 112159850864772) (lf 963853888912588824) (lf 112159850864772) (lf 112159850864772)) (node (lf 93696104730989123407855638) (lf 11677319212) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695256) (lf 78074720927756) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3440961)) (node (node (lf 10268876933) (lf 1080947480969347096) (lf 10268876933) (lf 10268876933)) (node (lf 98531217821732469624815622) (lf 8265105211006091182126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960214593576) (lf 792716006379618326) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3408255)) (node (node (lf 122056462221454) (lf 918834384642424860) (lf 122056462221454) (lf 122056462221454)) (node (lf 12249052440094493458444) (lf 963882476215304256) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826975260759) (lf 7969786163542802956324) (lf 69826975260759) (lf 69826975260759)) (lf 109962102112300))) (node (node (node (lf 13355835527) (lf 79167790317584) (lf 13355835527) (lf 13355835527)) (node (lf 130853629116558) (lf 8855401012569777553438) (lf 130853629116558) (lf 130853629116558)) (node (lf 14564384921) (lf 107761266884616) (lf 14564384921) (lf 14564384921)) (lf 3359007)) (node (node (lf 711647915559436422) (lf 783709901133512728) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638497305) (lf 112155286831148) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892581) (lf 6494001588452941152268) (lf 1892581) (lf 1892581)) (lf 3342663)) (node (node (lf 118207768879239) (lf 9371909843336049639448) (lf 118207768879239) (lf 118207768879239)) (node (lf 57730333745223) (lf 139646432968756) (lf 57730333745223) (lf 57730333745223)) (node (lf 131957100675276) (lf 114360350015526) (lf 131957100675276) (lf 131957100675276)) (lf 1144003925214478352)) (node (node (lf 15302172834) (lf 963882476215304220) (lf 15302172834) (lf 15302172834)) (node (lf 62128917192781) (lf 9371864833728054919240) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372058511608756486326) (lf 882796795020214310) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 100066497396790)))) (node (node (node (node (lf 1204359) (lf 963882476215304259) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 783713199668428830) (lf 26940786663433) (lf 26940786663433)) (node (lf 1080987069898621072) (lf 139654083887216) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 140204243271902) (lf 8560262124484747264048) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 110511187435657) (lf 8264961079325340647440) (lf 110511187435657) (lf 110511187435657)) (node (lf 91882494582086001678942224) (lf 123151745187880) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 680011) (lf 7674638242969750470664) (lf 680011) (lf 680011)) (lf 3391789)) (node (node (lf 97316511015053) (lf 783709901536215064) (lf 97316511015053) (lf 97316511015053)) (node (lf 70922862534705) (lf 1144031961552699436) (lf 70922862534705) (lf 70922862534705)) (node (lf 1876133) (lf 7674638246268285353998) (lf 1876133) (lf 1876133)) (lf 3408225)) (node (node (lf 48932092846101) (lf 123151745089564) (lf 48932092846101) (lf 48932092846101)) (node (lf 114912455614601) (lf 12214337590) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856913489) (lf 118760409858116) (lf 62129856913489) (lf 62129856913489)) (lf 123151745048604))) (node (node (node (lf 4630814725) (lf 1144046255204073539) (lf 4630814725) (lf 4630814725)) (node (lf 89464347826477860678582308) (lf 918821190502875166) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 103367511432038939215151174) (lf 76974940848136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3482023) (lf 8560226107782356140102) (lf 3482023) (lf 3482023))) (node (node (lf 42334217707533) (lf 139647641436176) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 1008918473160097832) (lf 64324987297813) (lf 64324987297813)) (node (lf 8523603999) (lf 7969930263337716285448) (lf 8523603999) (lf 8523603999)) (lf 3178809)) (node (node (lf 10134659219) (lf 819738699360550936) (lf 10134659219) (lf 10134659219)) (node (lf 11953832472922519257092) (lf 1144009971319963694) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911015) (lf 90170020102166) (lf 16040911015) (lf 16040911015)) (lf 3195253)) (node (node (lf 972878684850667656) (lf 963865983540641820) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8560226109437932765320) (lf 139650191573046) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16174948529) (lf 135255500439656) (lf 16174948529) (lf 16174948529)) (lf 100066497314856))) (node (node (node (lf 1543626759) (lf 79169132396560) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 109961766567966) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061472918) (lf 666607520231620616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178773)) (node (node (lf 25840603750411) (lf 6420178589958019465240) (lf 25840603750411) (lf 25840603750411)) (node (lf 135252279746710) (lf 100059182432300) (lf 135252279746710) (lf 135252279746710)) (node (lf 123709958062288) (lf 91268860657676) (lf 123709958062288) (lf 123709958062288)) (lf 3547567)) (node (node (lf 30238650343447) (lf 8855337958876459368472) (lf 30238650343447) (lf 30238650343447)) (node (lf 963880284776317062) (lf 9372026949020989390894) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241481) (lf 972859991474765846) (lf 15638241481) (lf 15638241481)) (lf 3178881)) (node (node (lf 303139) (lf 1144014369366392860) (lf 303139) (lf 303139)) (node (lf 14027432139) (lf 14362001472) (lf 14027432139) (lf 14027432139)) (node (lf 17114783987) (lf 8560262117887677497380) (lf 17114783987) (lf 17114783987)) (lf 123156241842220))) (node (node (node (lf 7305658333200028598407) (lf 1008885487810969616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189365777) (lf 95660598984744) (lf 26941189365777) (lf 26941189365777)) (node (lf 1843417) (lf 130851011411976) (lf 1843417) (lf 1843417)) (lf 3490079)) (node (node (lf 1187857) (lf 900803493189976088) (lf 1187857) (lf 1187857)) (node (lf 12416639129) (lf 131948912050220) (lf 12416639129) (lf 12416639129)) (node (lf 1990887) (lf 7674737324360576057356) (lf 1990887) (lf 1990887)) (lf 3457357)) (node (node (lf 118208171532423) (lf 783713199668314140) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729796874309) (lf 13690830900) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574767) (lf 11141120038) (lf 69826572574767) (lf 69826572574767)) (lf 89620398571544)) (node (node (lf 30239724216359) (lf 14362001436) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750363153) (lf 139651399532616) (lf 53331750363153) (lf 53331750363153)) (node (lf 16510681304) (lf 8560262118987189125158) (lf 16510681304) (lf 16510681304)) (lf 112161125400640)))) (node (node (node (node (lf 1335443) (lf 14362001475) (lf 1335443) (lf 1335443)) (node (lf 57727112241161) (lf 918821190502809630) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728659) (lf 10067337238) (lf 1728659) (lf 1728659)) (node (lf 70926084087873) (lf 1107982273947287600) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 900803497552822404) (lf 918813493921579024) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131953275027600) (lf 12214255656) (lf 131953275027600) (lf 131953275027600)) (node (lf 1827019) (lf 792708309798223880) (lf 1827019) (lf 1827019)) (lf 3359023)) (node (node (lf 114910844559503) (lf 95667712540696) (lf 114910844559503) (lf 114910844559503)) (node (lf 1441222253865320496) (lf 11677368366) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 7047274567) (lf 8560226076996030562318) (lf 7047274567) (lf 7047274567)) (lf 3514795)) (node (node (lf 10330573028832560971784) (lf 3490021404) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 119311039013061) (lf 1144014369366474806) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129856716849) (lf 118760544075846) (lf 62129856716849) (lf 62129856716849)) (lf 89620801224734))) (node (node (node (lf 13221568645) (lf 684626311150501904) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 1080950779504132126) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610110881991) (lf 7674476113383164837896) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211529) (lf 108860242034758) (lf 3211529) (lf 3211529))) (node (node (lf 81000834017446539126980612) (lf 83565568294936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424767508531) (lf 16107044904) (lf 65424767508531) (lf 65424767508531)) (node (lf 17114587351) (lf 8560262102494514708488) (lf 17114587351) (lf 17114587351)) (lf 3391803)) (node (node (lf 1220629) (lf 8264961083723387158552) (lf 1220629) (lf 1220629)) (node (lf 15369576645) (lf 7896125293534955274286) (lf 15369576645) (lf 15369576645)) (node (lf 1908841) (lf 118757322850326) (lf 1908841) (lf 1908841)) (lf 3211639)) (node (node (lf 1279038238836817932) (lf 4295393308) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15772262603) (lf 9371954895824997842998) (lf 15772262603) (lf 15772262603)) (node (lf 7986913395) (lf 16509747316) (lf 7986913395) (lf 7986913395)) (lf 1335336))) (node (node (node (lf 4764917767) (lf 711647908914774032) (lf 4764917767) (lf 4764917767)) (node (lf 97318524477583) (lf 7896125284738862252062) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106505241) (lf 7674521149379438624776) (lf 48934106505241) (lf 48934106505241)) (lf 3277079)) (node (node (lf 87420906365067) (lf 7379409281792660979736) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737953558581) (lf 123151745187884) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101264080) (lf 118756651761676) (lf 15101264080) (lf 15101264080)) (lf 3260741)) (node (node (lf 47832447049751) (lf 8855355973274968883224) (lf 47832447049751) (lf 47832447049751)) (node (lf 1646665) (lf 1008906378532012084) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 108862657576996) (lf 16040943819) (lf 16040943819)) (lf 89619861766160)) (node (node (lf 1351843) (lf 117653516058652) (lf 1351843) (lf 1351843)) (node (lf 114912724033677) (lf 1008923970718318656) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114783959) (lf 90168544362532) (lf 17114783959) (lf 17114783959)) (lf 95668450885678))) (node (node (node (lf 40133852274697) (lf 9664036880) (lf 40133852274697) (lf 40133852274697)) (node (lf 62126769446959) (lf 360488) (lf 62126769446959) (lf 62126769446959)) (node (lf 1777817) (lf 6789140484234552836104) (lf 1777817) (lf 1777817)) (lf 3227941)) (node (node (lf 26939175854089) (lf 1143997876691861528) (lf 26939175854089) (lf 26939175854089)) (node (lf 417835) (lf 1144024264971190316) (lf 417835) (lf 417835)) (node (lf 1990819) (lf 8560226075896518934540) (lf 1990819) (lf 1990819)) (lf 3211601)) (node (node (lf 7896026202252887867526) (lf 900806791724777500) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 57729259970569) (lf 1144026463994478644) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203907735783) (lf 118759067680816) (lf 140203907735783) (lf 140203907735783)) (lf 10201096216)) (node (node (lf 88859811120685952352403462) (lf 1008923970718318620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123709085556937) (lf 131955086458956) (lf 123709085556937) (lf 123709085556937)) (node (lf 15571026104) (lf 91268055990310) (lf 15571026104) (lf 15571026104)) (lf 117658683621440))))))
set_option maxRecDepth 524288 in
private def p25526 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x152a7b4c00d01e10cee192850506753d9e029854b1ea23d6a7b2c66506313d661938f589cf701cc73d4f63864a0cea7b0c1d903f93d7e28f8ed09ebb03e40444e7783c239da7adc027032a022a7acc431069d3c0e0ec8f029cef0b4473b4f5780de39f27aac5050a3a16642a44f53820a022276dc6451db615227a8cedb0c893d3e09a818b02c13c960d48f249e9b3b2c04244458892111277ac0731de911361978073089a0d6a346c05d0d193d2e2978359865e01a41ac4ea3895e3a8a7a4c22d062e0bd27a3c5af0ab53d1601f847f013d19363a2864c8d0f1a1c14b4f4383563c927a0c4bb09b91af63a686bd06013c560ec82171e293cfe3518f229e7b3ce40434f3b8a1e15742d3856e9e73191436486ef06970c9c1a54f37835600ec04d4f35865e14bc1ce83589e67078473b4f318bce0b62797c1a1013d3c9601d809e8dd3179c22a46a381ba193c37446878d461a1a383c035026a0cec0b086d90cbb1d1432e46db865a011479244678db61d1c38384669e5b04d40b04ef58a5e0cbc1cc8ef49e57097c3844f29849a03c2785cf0b0dd93c9e197850f008a0e3c792c3e3068d111622284a29e4714947684f218bae140278fc5a71d39023e1c7855a811b15742b74001811a00040474f1d8b4e14ac2c54f1b8caa19c2763cec70db53c6601584569e2f076429481fc9d3314c474c420983c2082278ac24f03f53c4e13087089e2306b40504f0f89860742397c7290a951cae39586908d6f0b0c15a86b70e5d3c3673c86e69e171c4c3474f0987c603222c8c6450d921bbc76844fb8a6617bc27d85909e0f152c782ceb90e493c0e12881fa88af0c94284833a88ab115424e84569d0301d47404f0188de3bfe20d845285970b2c397472b8d921cac2a34efd9dc601543948efb8116190e38986429df3069c032809e9def00e408a8ed89d63075c758472f83b21cba3a0c68b0c9f1d043274ef588820d6a397c52100ba07f21aac32f06a91a360ec813503120b0c0fe81610d1a197e397865e9de70ec40504ef180de0d62777c4b909b139de03a8e769a5b05ac26084529a5700e404c8015019106060c08d2b032a363a0c0c193033234b20bec181002e05f26e0c5e10c2134c66e08d69056e34c2776c1df008607b2775c3070962122a692cd251a5a363c0c48d3e9a4b3bac69581911a493bae0cb818b1a753ba609b81509dcf1024772c48109bd1a6639a86988d3b1b5c34e4ee38a3e152a0f9c51903e53b8605480c491b7237446c82df11b53b7e09b817a869b0c9c1a64edd816e27c276dc6c90e550d361a6854e9db302a4064413b8276128a363c75506021b5c3634ed7859e1d44359c7430d650d363928eb906993b5620e85c28e6f1d1c39b4ec180aa3b02769c5291da30c9c1a64ecf864e01841a747398e5e1ce2766c1e10a6e1402765c58d0c793b26044867d8cfa3b1e3a3863e8d4f1d043534ec58a9207ec761c58d0e491a8e3a286a29d830c9c1a68ebf81121b9637287450c793af600b801b01dd170628085c109453aee182831a86730c9419c4eb98e8a1b926c0cd811d7235cc1068d649d73089410c8d589b03356c6c082131ad507a60eb81e89d6f019404d4eb5864a14141bb83389d67192c33f4eb18562141c01981ea9d5f14141bd854a8d6f0bcc34387450d6d033e26186148197032c00680ce8917122c2674ead867a0f92755c4bf0bda184a754c1bd061a055c0e4463589a2122e18f83d38e3a1c7c36943cd879a122c1e940a38c6a19ca050c0a300160282753c0650141189e00d8017098203ba312c0090c4e18921aec07306b93a962eb8613093a170a751c4d10c163a8672b87148cc31d0c330435d865e113429c835c9d3f141c0f4420783c2081a74cc1e11d311a1619786849d3b15742c54e9b83c214f41034e9985a20822384c1e10a62081a35cce8d0d7118b6316870908c51aee39786ba840b07841024e97871e3a2a74ac3dd1d2716dc2094e919d22152a396c7450e593a4674687269d1f146402583468dc31c4c3704e8d8e8e19f2745c52f1d051a16220839306b518ce31986848cb718cc32d4e89816a02dc4d64e878e5e1c221abc32f06ad3a0e19783589d030cbc741463b8cf2134431d87208cdf3a043374e858ae209aa741c53d06b13a063a687149cff05340a780229cfb0cbc1ae4e7b865e14f41ae420b83c214f4105464b8e82192a32cc72f0cb139e63a386da9cef14f410447018e9a1c02382c6550e2d1a5e3a486968e071c7c38246358c6a1c0a73ac6e10e261a0a3a5c6ab0e86199a399c6db0e8e1c9a398c7310b490f5e1eb84a289ef13dc27d85888e631d2c3a687308c6f18dc3994e738426359a733c3031ccd39c631b8653021d199636686558e92199231cc6390ca904ee09d81d08d531d243544e6f86620ccc2514e6d852a0c7a735c13f033539a60fb8d6a9ccf0a941674e6582d207422c7c67b0b1b1d1434340f58b1a13d42c740f381e6005407a4e638eaa0c6c36ac63b0da91a8639a86a08d3f1d3434f4e61826e008a72fc41b084d39763658e5b8e9a19ba72cc7530cef1c7c33b4e578e9a1d2a72ac31f1ca71d2c3a686ca9ca30c140dd8275063e02cc36981c31c9f18e43354e4d837602cc0e1810f0ca319943a486509c9706ec25381c089ab06f425883070391134e26a848709a50c8617383030641) (q (ReplayFast.packedGroup 6 0x11a426d505b81ce09aa82cc6f70cd1415e01e809e8e071c0c3a95055884e108c829c0491f09414602381eca09f054c2e682d6a09b144c0f7504b8016081a824c07306ad1b9602983710a52022c372834ea08f14347fc50459f4e0e740b8809e9f4f0e747d350438af60acc1795041809e03fc042467d83263fdc33e80009cc301ac730503f8a5207ea764cff9020a3b2209cc13902a11a8628380290c7e18f4746858d0e1a07ac7d882390d411afe01481051d924092350c52100a63ec47b082a50616097435086bea07b12ec309503b80de3df2733c06d1ccd40e639490378a42152a34ac6bd0d2a091a81ac5ad0ab540ce013837d1ec5023e288808ea063088c28582b7010a40be33e81eaa05b011c7f0502b8a1a3f0a814c519009607c2813c0ff1d8140962838ff8a04700ac0454f5d804a013c7ae502188820e343a6501f804a14740838edb8b2e10fe76d8088887b10fc21e84a29f9b3f340f5472f8c861cba80ec19900010d3628e85970699406e2868339078a3b6239ac51107421cd280ac04b1fc11cd602287349e07149c781457d80ea3a5a2bdc2b32029139e2bd84e70af940660398e8aa02f143419c50078a5e401a806c527004a03e480650158a1607aa7d0c50d1f41404e2dc83a10ab51ae6297855a85e71ae41794fcd9f9a052a808c52703f52a7616c82c31539403e29380530202403612b808920173b2c0fd5009824a16e41515007872a3bc2802c11f01e1400e01280f92003013c7918fff8dca021a7fec5a306d6152275bc1a71d6d3fee031811501523ca27fcc02f048207a27fbc0351feb0ac40f54ff380ba0b0c7b04ff188823ea27e9cfd30e4d3fbe03281a5013d3fb601e8fe09fd73a3439385489fd3127426c4fe7806e14347b182b10c671b8c31981ea9fcb068404c4fe380ca02727f0c51303e13f7e2dc855a8dd700fc1d1809c8c5b3d64218862d0dd53f7603281a501313f6e01e81ec9fb31a142838e909faf00fc04e46318c621bbc1a84fd580ce02627e9ce8d03d53f46034839d01393f3e1e284129f9b19643404fcb807e0ea404e4fc9806e141c2a487271cf20ce41e28ef69f8f098c0784fc58a0e152a7e1c0371ec53b0e2908ec29f63148410f81fa9e2f16347948f1700363ec2762c52900c209447624f298a5201842c68f2903f53e2609b8f891dbd399e1328e669f2b3e5475a4f5980be3d6237ec031078e1bf27e0c6990d7d3e7e26786c30e2d1bf61fe86ff0dfa39e475c8f9e9f7f14ec1034fbd87f6303a399c7330a8913de27b85ee9f7719547254ec39f2e168c7614fb99d723b4a783c51f1da214147834fb78986074a7dac5050a953ece3928ee29d5f39e43938eae9f630af40bf4eb580623ad27d7c15b069d3eb612781fa8c5318a406e4fab807e14441a34f9185863e42327c067013918a632786289ac7109425083e48a9f019c74f454d8a9e13842a64d5f9abe358c2188d369f5301a41ab4fa780d21d227d2c4c303a93e8e1e080aa9f430f1c19c4f9f867213847684f9d8b4e156a683cd0701fa33527cac7331f293b0e7618f949f373e5428280351f331c9c73c8f629f2f0164127852103f53e5628285489f233b4c7858f169f1b08f4156862a9d6b0f1c75a4f8b85ce2d7a78ac05b1e293b167628ed29f0b14541a34f458532156a78aced30a52093c7624efd897a074a770c49d084d3b16377869103f53a7e1308e678a6e081a3a6c53d06b51d26297835a8e0f062c383474786e63bf23a2c5211d891d0e1d28f448e6b0cb47c8472380da3e3238fc0391f151c760318f848e2714ac7a3471180a63c52387c1171dc11c360eb8e9e838306ec0e041cb837a072a0f5c1d703d5070e0dd81c2838b06ec0e241bf837606fa19bc325066d1b5e16f8e66839306f40e441ff83b207fa0fcc1d903f10d3e193834e83f707640fd46078c02181a306c6010c191826300860886a30c9c1a8460b8c02182a19dc37b067519e636b86788cdb1b5c33646c58e3e1b1237cc71f0e391b2638f86f88c631b2431846458d921912317c7130c5d1bb638986ec8def1cd437b46f18e6a1bc2349c7350d25194e39a86528d571d0c35546c38e921b0a315c7490c551bd63a486f48e171d3438546af8e9a1aba324c7470c91188e3a2862289db1c8c276449b8e22126a385c70b09351b16387849a8d871c3424d43018d8a0c02360c6c106011afe36183008c571afc18040098c560022314c6290011188e31180088c5f18bc00446318c620022791c05b1e453e4e2348eee9de706b47794f1780c23c5a778c32f1de107ce0ef81f29da701847694eb189761852342c2291d610f0e039868486630cc41e141ef83be07ba0f8c1df03e10d6e197835a83db077c0f64347865a0d1a226c53908993a660388e989e5701b4795420b80ea082a747c32d1d1d3e461ef83469f1f058c0114f8d823602727c5c12101313e2606f80229ee30dec7b84ea7834a3a9a0fec52103b23dac0fe4f8787223a0a233c46708ad3e1608d80989f0701a473e4f8182363c4219dc03506753b1610c8ec49eff01a47bec5351d051b6e28a86da8cd719ac180871f0d891a4636486909ef706ac01d8f6c9d8b076412885991d893de676185489eef00fc1d38ef89eeb05fc00d80f09ee712fc30b4f71806a3abc7b7c73306751ade10e86b69edb019c04f4f6b9d86) (ReplayFast.packedGroup 6 0x18e626180cf04c6074a103c06d040d0b1e25b915e84b70b1c12d41118c7204427c7c1671f1d45f62e685faa2f7018c04e4e7181a23eda33ace710ce90966357869f03ee0b9412c425585fe095416640eb8622072a074c0eb01d1426684c90738d3219a212cd07305fe09628bcc4c31cc945de332831ea2eb39740e5517397660b9455e4f75a24a17847ba40e981d2008a09dc1d1027605fa8b8c93f177205645234747804e064c11987469ee7177c7b9516f851e0a2454146398c721b4a8b6c26922ca09aa8b5c3070606291a8b4c27d05122b4a8b3c0431fc145861829160a2cb01b410451638cca0c8a8b0c3031651457e06a81caa2bb07440e9806b01e1456e72e83189eeb130c89281d103a6177c0358f74a2b3006c0bf5157882a36aa7c1c3bd1f060eca102c067040943be89290ef019d45562c38500a2a70a3c14a8ac6a29711ec8a551518daa0c728a7c6cb063106760a9819ca29b057c25a81c8a2970cf4215514985e20c8a2f2c5db0bca1402764c2231d9140c601990308dfb0d8437e4ea38c023a8a88cc0332231444e1d791129e1714a47854883842e220a0fcc05303f1435602990d4a1a70dc486946bf844a1afa79fc05b1e7d0d361b5834c9ffb147c7fe4f9586ee3e52761c3771d85403602c900c9e0f0d94783507d862641f20f5c50b03d5439e02a90e6a19b009c866506b896e41aa809c51120253f1e08f8fc69f4300bc7d04f63806a3d8a784c0451e113eb602c8fac8d6f062435b513b896e44ea82cc30f20b1405e01b9016a07f018481f408f8a5e023a8a3c37d1e31451601a8456a04301cc8104f9784323e5a387c0410e1d3eae1d48faa8e9b01d43a65143894a0fbc2684569895215a28a0c4a91eca15a289fc4a9227b0c743328568a2770c5430450598966416289cc5db0bca158a89bc40309ad44d61448318858b12dc72d8e5703920b14304511f8952447a899c61d095e133a898c4ad094e133a897c583019d0b1e72b860b0c0e125416386bca25b0b94191512b896a05640e44e4d851a3932894c4cf224f3a8430451258986184a891c16905a541c6134826b015241c2890c9d9016a2f0a88fc0b5038544762c186109e43177479043d987b2128a88dc0290a0e1d1a88cc2b702953ec60298fb0a22f39e4815511587523d2a3a1c0670e85444e298864f080e156a888c065026e06840bf4f0b9eb23c2c7f9510f8aba14d42c441eb856e07aa886c60515813de67bc81faa217132456146338a1a00dc22b82b70c65442601b850d03d1441e29791058a1e434286cc3a121b13bee7fb81931df61a0a33ec50d0cf93fde2868ff6a20714bc2d983951e39440633d865d02c143fe07f80888673141419c47118a521c4287ec38b21b143ee2ae85350b52162a87cc3dd1d1d43de2f682daa1eb010409550f38b6a14c478e50f18b6a1ae628786b8a1df14cc2c550ed9d8e3d6a875c6d9049a43aa7e6c50b056e3f32875c58d03f507e610b824f031a0b0c8208ecb03f13f7e2898fdea1d302cc3e350e786ce3b42872c12300720272871c5350b5e023a870c26301e5437e1088088a1bb149c2cb837704263e5206dc1d90c9a16340fd81f901b613a40ae8622a1af12dc0e5501f9cba0c7274dc0751d353fae36683188d4b0e14283822b203d0a5e81286a5052d1a1e12886871e053e76287852b1f393d3610a82c315113c76287855a8dcb063c21886e4911700dc286888b208d39d628a803f0746435a445ce750671221e81285071fd5000e1e380028dff0e4481d46498aba3c721fec2170a523b02001c36100620ff437e86ff0006192405f43379cf20cda441c0531e9a3c0a43cc879110621f413c88a4910709d413f888290f321e4445828b110d436e2928ec09d673acc05f4ebf9d7e436a812c22520493ba60248ee8a1b701541a74ecd8aba3b3286cc51521af0f741a350d380aa089c86950d58436434e0cc808aa1a316cc2ad50cf87263df2866c051030e0212865c0a701f602fa864c3391d8e0222352ce8d0d493cb621682bd00a2061c79650c784a603ec14b50c5860e0c722b4c0bd0385158e2b185690a01430e28a8422a1831acc367455f8abe128a85fc1e104cd42f62539064a17705cc0bb8022a17312bc30081bb094e1b0a85bc5670ac2140285ac4c102f20742859c4ad095e2f8a858c4a7214142be0b481cc839f13040b581cea15b13040b581d082eb05d40e650ab894e428438284cea153129c85090a78e0a1342852c1cb214719bc26750a18166070a046c5a90119427e23b84dea13309d484c509d8bbe426e25f8612a13308e412350978b06185284ac48320ed424e0f182b8a12309e411c80bd048d423e2bb908d862a12dc305473187de1cc234ac2390d29422e11d82b89d0b034474245178a2e07ba844c5e10c25421e11c8279048d42162c18dc0a1070c2430447038e0610ea840c40509ad41fe1758291063541f62bb860aa0f712ec26d46738d6619ca83cce570c1504f620f813c9bcf08446f35077881e137a83ac41b08a141ce0fb82cca0e301b4011506f8aee1cc2836c41309bd07c602381f08e631cc430544f78a6613da830c6010ba60a94830506b862a1824834ce590395419e29c8354a0cb05140e050638976417a830c6c70c1941662e9860888d312e423443cba0b20f2a82fc47709b541760738efc88d3))) (q (ReplayFast.packedGroup 6 0x354075525f989a03fc07d8103187d30d60858109186948ee039835a99e312c433186551cb61c5c0e5810309a1311e678923b188e04146674df3845608446f952539c46494a92ec4af0c69494e6539253197d496e2508426a46348c43a95127a24e134283cd0790e29496625783090c69495e10682231915495624283ba9c530dfc7144e239c4638bc1b38e3aa4a70d946584e2386e60dfc7115217865e14e490b835aa4a30154783524f85064502926c7b305121ee2894c4af2251492e6e78de504223262924c0b512e9491e923875d04ea1d6a923c28904fa1f1a922d14d0ffd490e50e856912f949060618022a47f0c1c18f523d8caa15a271ace351c820dcc65b523b81fe03ec61b523980d248de01e809ca14712c485181c8991b02dc0598980990348dc640821304563232640cc81043e372291bcdd7197e08446fb5235841e356a919c277166148c637c84d0a45f01ac03181b4a45b12c4183922b89a219bc0e540c9815200e406442cd86060b32346c5270d1942962588307214904460888322a45309f41448900886f12b421b5159802a4562913cf1b229948968bb8568a2a702f48a9856894e70c241838a72a10f02f484351dd88fe39fc0dc42d9854a4842100c16d04020b628b8c1e3157917e628785f882af055c8b84efb868e10aa737c02b1df5172e2e58aa1152e0b7c554401b8036467484e817e99eb0c0c8ee4cf199b231ac07c8d0a99df003400580ee8b8339bc2e0417b803e00640bd82da852703dc55e82a3052633c42b681ef1ab648945864c3b99de30ec10f8cf4a3e715948f9522583c62e0a911c2a50ce70c34339522183c62b2290fc1e315513f060dd81bd130d398e7319058855706ec1558fc1038948761098cb88c1b0c3c306521b89823bfa563cac703c62c6290cc1e31ab5465659082df1651095672b8601232a095290bc5d90bc6158a90ac5390b81484e1f68112a42308e4315520f875a3cda906c6970c560abc122520b85da458c832415782ae2592904c2df22b547e672e91daa3bb0b7c8ee40ed803a0064076404d868a01322efc5df23f1481e17182cea40b123483246c1828a06ec8e882b9091a1b028e8c14523a241922f6c5ed1e01480e0208150a40304fc15c51c9862a47228a8c30922a13b5e187860d0ba6056c76b51ffa3fe04240858c44a3ff340c0828cbc8b1313e427e8588818f006c00780c69d0b396c72b8e84a3fb0b8c15c460d896618328fdc2ed1bce41928e1c15b238547e62368efea3ef0c0c1848bbe9ce319a43298e70a3d3396c72b90d7211a03448f451f585be477a678c0f719e147ce2b68f20a3e319c432a81bea3df186c5c851ed882a33728f5c4b5183147a62b8826ea3cf11fc0d9474b8e9606fa8f2c0d102f13f0615882ad1f82090a738ce71021d421e84390730ad119ae152866b0ad11b0635586c094db2ecc1868a6ca37346e433351e385be2efa8f0c47f0bfd477e18191348557198c33486bd0d320bfc1558242a3870c3c2e98ed720b108ee11d8300840f42bc0b4820722453ab68e184a11d5945f623f917ca3bb1b5c8608318a3b70c0c18e4e85862a3a128ecc03b02a14536186914ca3af106c69651d588fe17ea8e9c6550381474633386ab057119ce0af84b5059e19cc0e445cb8b962d7c1758b9a8b970b841728b6a802f003c00b80988b8f0e5c22844e38b96138c2e351558b0a455268ecd1d19fa03e465b51cf802a002c06451cd896e0c540e442c5862a0b128e5c0390c9d435e18a90d6a3930c7472e919891f723ec5cd894d05d22aa28e3c303063129b68a68c0c82af056c0ab8a6ca38b15c4068826c88d711ac20d91c3867a10928e0c285155145468a8860aa37f07841345069a11a0c5425b9068a31b12148c6460d8ba618328dec41b08d646a619e84229dbb31a4038826685930c3c25b913b05920722634c26b04ce14dc1044c6798ea31a41098c6699e3032c66c8edd135602d45824c4da352313407c810119e13b760598edca377195485051b98cc2066a827c4b7062a396c72b904ea36f12cc6065169a2d246dc59946c98d920f3a8dbc27d04ee2bd28dad073048d096e189869f04b509561858e570d5e095435e4e5f88da397a8d9c4c103a946c624291af8ab217fa12ec3130aee09720bcc4c102f207528d6ce4f0ea546ae8398242840f081c16b51538cd21a641254de78cca0c726e8d0b513fd0a4e8a98aa905262f9263ecc7d1ba2379c64d4c7d98fa087c1158dc4990b327c6f482111ba531f663e82131909322610a8c889a2f11d422a41d183a201ac0e94cd19ad6342c12b8d82989b313466881071a2d46a66268c3b01fa325a04dc0390135081e29d8206a34f1d3c82c5181896a0c5482c815f23010b1e18882c6a34b4694113821b1ab14696634820f18cd468e35786629bdb37b464782271b9546862e6860ca33f01c474f4e5980ce0822163c577058e3964846519d8bc244928cdc4b320f9466625b8ea8a32f0c0c173831c92d742d44b548fb91f60bc41738aa091f724fc17288faa32b125430451938b9a44ea8c8c57701ea360a303cf65037d095612a8606a31f14cc2f7518d8ab20eea8c5d177223d462618191879eca447a8a8d1510ea946167998454a307194c3688318a30339640e4504fa276413c0e4517f8caa0a248afc6cd063d3a168468e8521ad) (q (ReplayFast.packedGroup 6 0xba617481e3054a47427bcc14503353d460a884289e9b1b3489a4f458b0609aa332c66503813cbe63d82111aed3c9e0a985cd08a93c2e1f884d09db3054c26a4eaf895e1a02751c0e70b15132e75084ca9bef08941068df69c4b09940784e239c460dc41c3837d1c4939261b1836f195139161968333084538fe1bd8cb29c7b102c26f43cb816a0f2a719c309063938c62ac809c8e673ad41bb87329c5b13bc27a856e9c4f14c42888f450e1138860338f249c33013c0808385011137d60288df49c23163475c8faf1ec137e628385489beb00a40c68227011537c625e84da90e321c4059898e91170f1c4454d3d9be234f42198da29be310c42178d4497d70fbc5f54def88fe10aa6f6c3e907ea2ffa6ecc3a90a221c4a6eac507044a3ff26abc3911f51354e5f88bf71746460452b4c8f843e148408585a3191d35460d6809e9a6b01947f24d2384a23ec268dc217020a014c80592889a0b3abc22b4d03872e049c91c46fd80b603f437e4cfb857a10b48884ccb8e4a3ae428f90e6999301540138193011532f609380a0995b2fdc2bb8bf48d2314ac81a41ff8d2207fa64fc051031a3192647c5491ea24a22644c05301f24a32641c1171db10cbe1979214804b0094083808898cb0dfc8114c579e0a17c2629c441209131161cd8ff08b1f14a41068fad0b1e442200ac01506611cae3958f968d17016c7af468780ce48da340c61d210517c628283651dc516f62908f788b4f319c115821f1ab1158e01d90f4889b15dc7514449860e12c431a4407841e3c2a1adc06500763cba136c44920cd08567d690cb0c961a2a025c35f0a1e14b42f8855b042a09b401f804b24ea16cc2d3404b8be24a1c10a826d009200fc2f9804b0016143c296835f0ab6101c2d9856306be169c1a4844d06b606d42f388f111e63884940838319960acc64145a78b4e16f471e836d1c8516f61b883831c71169e6628cbd06d232d22b1c563198a065c62b45638332064c69a44079bda086c1078c8284db0854005852d06be17c41368e830d0238e471383751c7909b6287852d06be434210ac50f0a5a0d7c2ad85f10ac608542d385ad0b724a1c20385f30b7a3114803868724ea11341368c531c6637bc7058d511912094c1618a890bce419a629c37d005637e470c81f91aad3116713837d1c791a1e691837d1a3516f6287852d0ab616b42dc9287196a401c6648c9f18a6094c2268c6520ce3a042f38c8f04da3d322d3c5a7195a33141ba8cbc8b4f169c1c1837d1c59169e71883791c8508562f8852d0a1e4a1c2b1840706be156c1a38215198a38f42be844d1bf2355c0c683dd07c616d42d38e431a0a38647248107004a220a10ac35f0a1e0d1c2f8852d250e158c203855b042a0e0c0cc85bd07ba0f8c2d38e391c2a47fc6818e450afa00944418df48b7b143c29685b50ab5085665a90f10afa323c2268c6500ba143c1a3852d0ab6164c9438c9f042a0f7479385a7188a47fc66481ed0d0e0904641440786be156c2de8347080e0da41b890d91979101e2de8cc506da390c39a9013080e341470c822d020a21d22dec5bd198a0d9c71845bd86c60dc465645638be2158c2de8db306c63672340c6811c620d84721468186920da494245bd8a5a0d7c1ac8da48ac7143c296835f0ab64a1c1a38dd9252a3fb42b18dd500d216d490b928f003a088494945639c7e143c296855b068e354c19692871fda37542b1820f044237c470880671f7d158e159850b19f600bc2bd86810e7217242de87b50ac5354e9438fd10c9e3f2c0508df11c7e33ec03281851aa60b0c7f68dd5005e083c821529586be143c1f18346a5270cb40348fa7013e179c72f8e7f25231edc3dc82df0f694a3e88a8e10a273083c6f44dd5a22a37526eccdd922720da439a8daaa27317c46d94dd986be143c296855b0b6a17c4296850f250e0d7c2ad8347251e3414948832d0b26386494991391bf201842d38e491fda1a1c1208dd8a273078489c8e58a52708847f68dd8a52303dc8bd8d2301f603f470c90131c854a3e1b48e751b553efe14c8fbea51b029c12b80dc9ea7009410b8f52a1bf00a486f528b831e10c4231528980a6085c0444ecf8a523b3a943c5f31b254a1671683631c714a0e15e8e58a2a7078c8a95177a2ee392a940ce3d089a3ccc6ab82c31bf148c62579231210549fe0ad86d6a4fb049c04e4b8f8c3a2e4a563cac7171d49ee2508422a4f312e483a52779fd2108a893c30f1c8f12bc8934e219ac2391c1598e20a4eb1d342f38f32a4e7108c24e84da812b0034005809523b9470e8328f1b22551c6e15291c28c6f0a2c18f45a58b4a18dc38d51f3a3e64492938c3d309a549be2978354a4db11ec2aa83b2a4d7129c42c46c78c0208e4363907ca39707b40f7800b09de082288dc22b2235434e01490d29d87086476151b7895e46da8dfc121239507ae01981ea8b2301842c846a1843e1a8278bc06b1e2d406e01b901aa0e346fc83840db80ae036a830c30f20c13e260358f888e0f0c943834b23861e2c8a83cc4af20f2133a934c441247528365568a9b23022832933c309060a0c0c5964ca7994e0ddc65f51ad8caa070a6f5d1ad1c9511d6242847506b5378e6f381c29943325c1088de2991332246f58217194132261168c88a4cb12bc25884ad14e1498e25784b110d94986183912a81d7) (ReplayFast.packedGroup 6 0x6ec36586cd0d7a19547f4c23f03853cc625d90969c7b195485e4e0189623aa26f0c2750631377e86b91c52119372e2c182689ae707846b94dc99cae182e257860a9b8b180411c857704b520d630e88348f23393c11d476d9b8a1e443ad828b0ed937163b18803051a1f32139c1e103be374c89c8e0083ef07840ef827303ee078c6e240eb896203aa335c2390cd535f60f081df1bbd35e604b855a9ae7039c13342199b9208646eb4d6583c2077c6e54d29992208446f04c6783c2006400f82d502fd169e2d38c671ae608446b2479185120a543ec478b8eda03543f146738ba619ca2b7c5d3240d102e23b84d681df11dc008801f01de0544213840b1fd113fe3c580b70f21102e27f84f30022109c205842b093a0d1c20484d689ff0f74215440b89fa13cc2b740ef8ff635e41838df11a5213fc17b8d7d003211a427c84db1cfa12ac00e8d8f1b1610c40e48e5b0d96102c18c80ef04e242fc92344ff89fe35f6234881c89ff11a46f8907b09f213fc2f7801f0032060c73e8d7b9a7a367c6d884351a7d35e66f887a69adf0b8417587ee9a530b74205846920f634a403d87669a5313e427f85ef23a9102e26f840b080a4ab2684d2450fdd341e0b88f3099cb120471e45df8c563faa179c4bf0bbd08761ff84de83fb0ac4342819705e501ee3e9821d00f635bc66d81fd03be33543da82b319c907f603d821d01ee004400e80c503f91dd66838d0883fb07840ef8cd519ae083c66d407b843a03dc0f081df057a35bc66a8cd700f60a146948213054616d4670407b83c208746b78cd703be335407b801100320af43da81e705ee1ee404c8775051230dc66c807f00f60a8c3dd81fd0ab233826b7c0f71adb004400e80c49ad712c425b8c14843b08743df4d5998b234e60c88c72843b087407b82bd0fa60a1469c8d291a1134e63e980b3016e03dc151856b0f2134a60f08d6b03be356c0f08d81002200641088c6b1fba3bcc04e80991fa23f2c69c8d7f06be06a46be8d7b00ba10c4694850d0e0d34260f081df1aba35b41068d78843b03dc0f080110032077c16e91a50132448c07b80110032077c0f091a5013a02b400e821d01ee004400c81df03c2469404e801d041e08a46b983af1ade03f40778d089a0f07840ef92351ad508766ac821d1aca0ebc6b080ef1a0d481e1529206a4bf17742eb8f6aa4470b7c9114cd385220bac18c4c4d91520fde1fb83f5116930d6626925f186a313c0828cd2a56702dc05a89aea563259c1fd884a9d9b259c1f7895a84d709ac7668266a55f0fec5344ca39c92328a80fd01f03914ab6770905324e54aae25480b51bc545ee25e917aa5530c1413a922497830c241828bc11ea22caa953c4a507e21122952c15908ba428a951c0e703994a862ee85870c214a7e13a8ebaa53b117426745eb8bd617a4280529b88ba44c294cc4a722654a5e05991b5216145fe059917f03854a5630e90f485a3187416846658cca38ca774c4271dd2108a949ce5b09a90b461849128840b0b441024ebf8052042c1b68ebe9a2f179c0b88d16a51f085c7814e2580da3892864c02b06f2014c864401381520104009501d86fa40728b1c28922c6428287fc5e120793f0e02790fe9d8f14349478ec71f8547ce03783568ca336a4686810118f1043608686510385477675286110afe3daa8bdc40509b93b8682f84771dc145560b2816d17d9398630f90a28027004c73050bb802647ca04ac013012942de00991dc9f1f004c7c7507180264552074c01301d13f4e00990709e43004c7904ecd80263b322f2c0130bc93e2600990ba9cff004c73f4f6b802642da741c0131f11140600985008047004c011472f8a42014c283822700523a0c7b0872f01160b8c7e990368e5f141c3974e838a42141c1138f6a86633a0c27a83308d43014c35090dea1db04748bd4f8780d23e1a760c1011d8140ce87690328b4316842a6528f80520144045528d87ba414a944c04120354a1616f91daa3930b9c8e452819f423b1c01250df80a6437a2dec25700b216f2753c11b1d4d49d690886cca4af147c6fc4cad98222d1c2bb8c0e967332b459c409b8246026a920c0fb052d33c618384a703861954678915ea47b0a541fd8634852f089412082969e7f14b478e4ded814e3cfa125c1e304952fb600980c12481158e2b1815097d737b45f58beca46f0f141f48beb17e9485e17582830645485616e904ea3ff0bdc82751f985120c7a8ddc0e7215d442605a91ec9f77129c1e9d13307a638ca793cfbb0e2d1a0672d8e5709aa3c9c34050f585da0c72265c3f5099641f2868c4c12015183e25d860e9cdf089c737506f85020c4c837444d8c321132834c4af20f91136189844c9e5f35d46dd82571a193c2e2578f0a9b9b3cbc6b44dc7a3761c5a363c3130d8d32866b09257194131fe6e38dcd042e31fa81ac0e702f137768ad92609b97374c6ee82191b9533b614281e319d9408e0689068a017039c0e94ff1860e18da2d2c5a509a539b61838e6c9ea3039c7db4ea385be39168fc914c9bff129c6ff4cdfa4c239748624333894e1122196cfb71d46033a010c0b519bd004e722802100260cb41998f509c8b11fc722466f88ba19bc9304fe587a60c727dfd23d0e2d38762068097053204c26ffc4cd0e0a42f26efcddf1c3a08346ff466f8cde13327d7c3112385)))) (q (q (ReplayFast.packedGroup 6 0x15ee746843f8af636fa05fc1fb1f5a3fcc1268d0d1a8a018c7b48eb6800f08541af80f10a52083401f8fab078a10fc07b802f1b520da46d884211b7e34bc01981eb0cf619fc2c6864b1f5a343408a806319ce090405f80071f9a061404f443f81e208541af803f041a39d46d483691b623adc77984211a8a36446df8d2f00660f7e09a81891f9908561ef8c79042a36a421f8e751b3510fe07883df18f208546d483af005e0d2410688f110090f7e0788529005210fc6d483df19ce041468d8733049a19246dd443f81e214a4030820d1d8a042c6dd90df0a5618f42c681fb049a3c7a1efc02901e2083439a8d9b07be18f436c8fc3202e34341e2843e87bf14a4030858d1e0607ec7d68dbb049a34342d680f5023202a40798f2900d63c3a078c0611b6e141c2c783df18f200a4647867d01e236a21efcdb70b1e08546d483df204a3ee433d458f9b6e14a4106835f06e60dac1b28c791b52366c01783df007e027481280630cf634342c68fac87bf36dc67380f106be0dcc1b28c791b3600bc01c83df239e0272078cce70a520184106858f18f200a40f4858d0e223ec4686824d023202a4078806b1a8a38442c8808a83d300a4283863d0cf61c9404481e9051a15222c7c507041a3ecc2c68ffb1f2e343210ac529041a3c54686858f1b6e141c7fe82150e4a3fec673458f841a3c5468680630b1e339c01c8ffb022a1b6480d8fcb1b35163e1068ec51b76222c6cd83a91f3908562d187d8805f14a41068123023a339c6868241005e3eb410a858f0d120f146cd8e8d1f561c346db48f1906634bc443c6331b7d20ce2948061222e1a243738f6119f63b3a417cf4b1fc620166d1820d100a3bcc6d884551a7a2ac2402cd45041a3e446c8480380d220061c8809c8f43042c399d0df1d961e8221fc119019500062cc851d03c2042c1c290db087e15246d180510e5235143218013000234bc0ca8e7b088236c2316cdb10a7e0d7c6cd87331b460ecc09388011aea18b46c882290ffd18b62a78dbb0a3e18b401d8d2f06761b6475c8f591e463514686825f040918b67ea8fdd030a18b46a2473386be0e5c6d487331aea200610987ff9fb6359a399c0690a0a153c6dd85970a3a1ccc2a28ce70e4e1c7c73c833b1a5e06a46c88eed0452359a3fac11b0be3147c2f88f710e4a34bc75c879d1eb235123f7d2811cde339c3f6c0131a5d1f8e0ca818f1a5e004c6a247df8ace15842fb85511daa14023a0c50f0bfd0ad620184de800b00ac00291170c7e022a0bfc2b5032623c2007c00f001605fa289c52b0a263d1a12bc25719121d0481f47d9844a221a3e8d0bf217905c625f81708f870b7c33247b9a4be47723dbc6cb0d9a396c32a84d50316070212cc30b04b113f613884fc8f6748dc5f547af86e239223d6c233193d1c6e0298f528bdb0b8c38d417182e217b23d1c61920d11e86029928e8f3f0bdc683479d807634d23cdc3b11ef51a2e1b5868a8f330e5c7bf413b83a204ea12ac30b04a9096e300825a866f00d419b425984f609623c6c4b320c119f60178ec88c2f089c33e45eb897e185c2b285ea8f1712fc2f586128f13129c4ca4787860e47e23b6cfe5099d05ee0f0817a8ecf09c43e687b319a20a4413d875b0fb21f1c6b987b50f3e1f6c0f0826904ce15c48114639a1ae094c84642cb805e3acc0f4405d80ba3c0c6dd82cb1b6913fe0f08d6509fe37a41098e1a89ff08341128dfc89fb07840ef8c7f041a088c64341838c7213f407681e10ece0cb484e87cd0fce1e3c25384ff0ffe1e8c0de8019003e077c3f781831a120c34152815f0ce2307c69b86551fd218aa3b3c7af0c7313f4077880089fb18e4412432d89fa13e4196463981da13f427c861f0c3603bc419832d03c21eb484e882f0fae1fb414582d50fea13fe2f0817a85ab0c1c904914c8583173491140ed80f61d9a062ce731ae901ee3c9807b01ee004400e80c50f1213fc3b681e1094e03b43fd82d519ae070c32a86cd06460c7c16087f085ab02cc3e940ed81ee004400e80ed05aa03143c480ef09fe1db4402863919b202cc3e8861f0fb10b563c484ff0ff60b5430f882485ab1e4c3fd87890fbe1fec3c480f709fe1db4059879f05030c1c2588333063e03f48ba40ed8f1213fc16a80ed0f1e200c1fd87d1050103b607b82d501da1e2427f87870c3e35b43c5879b199e02cc3ec478785aa1e2407b84ff0eda1e34182878905aa13fc07b876d0f1a1e643c384a722fe1e7a3ccc0f701da0354687478d8f1a1f8c3ce87a085ab03dc27f876d09fa13e400c801d01e2162c7db80f70022007415080c505a91e26077882089ff03bc3cc856b09fe1e223dac1e11b951e260ef80f7002200740628cd5183a078466b807b00321e241088213186e38c467047898f721e243d987b70f6a4a442538303054a3fac8ef479981ee004400e80c503be1e643f687d7016633540f187c2906b0b7c8a047df99e21e9a33ac4af20dd0a063ef87a310060a0433a480585261ebe3d7883510051ebe30f861910091e2e3c587aea1d30c248744d6f85fa45023f2cd6f0fce0b943f250e98c3a4972668d24d051e0a143e647d181661f3227fc7d109fd0b560f08d8319b2334487482d48f3b0fec199467581d6035433a42d58f1a1e6c2bb879c82f705ec17b82d4a17f195438b929a8fa302cc05a87d09fd7) (q (ReplayFast.packedGroup 6 0x17d46c882270785189e03183a503d2095c6d4862721e2368a313c36d155d163e1b68ec084af0e9468685f51b22163c63c873519ce16e428890130d22023c2988dbb1b4635d410d82568b1f0e940ecc47f1979018e0f48d0d0a2234bc6d8806318f2445401f83a91f561c4c6d18dbb064e016c29280770e6a444c0938ce71aea027401680a703b201946a28d3d026a18c203bcd0d222a368c28883a90e2636ec6d483690db6339c07e8ded11523cbc0338e2680c736c40f48d2f004e065403b8d0d0a22018c2dc873507421a440478ce71b76368c1b8900280c7343403c8da90ca20e0c03183e1809e021c31e8eb91da640046ba8f131b7501de6978db1032a009c0f48d0d009e01e403b8d4500e601c46d18d7506e20f843288fff1da50f86288873507421a4467390031b7501de6978db1032a009c0f4807902a606c403c8db107c2359c2518d7500ee0844297838f11ee404c1c18da88947343402780790a6201d48098da31a7a19441b88f3c87c3002c0f641e983d2002c0368d75034a3f846b343db9aa236421e1d0291acd07a60f4820da02a359a0f4cd2f03d235d47958d87041a36a439a90070742339c6d182151b62093c63c803f21d9093e082824e842b00cc10a420d9a5e07a46ba8f2b1b0e00cc1068db1042b1d0c63c82230e8631e429882090bea0af46df8d91008a410a106cd2f03d235d41068f2b1b0e085414b8fd718f10a5e111810b070621ca10acd2f1e56361c019835f07520e3c63c8da30446042c86d8e671b7508367958d8701ee08546d8820d07520e3c63c8da3049f065402a90311b7d083679582151b62361c1068c79222a04546d18ce706d2090457d420d87ce01e4106421587ce0e943a1820d8db604ca0f4c0071b0e07a46d1838f21e107a60038d87006600bc6d483a1023e3a5206dc0db1b2100be0038d8700ba31e4108802f06da03dc86d8dbb04c619220d2c0071b0e017463c8211005201ac0378d451b461b946d884211a5e36fc0c381351f99048e7698da280c73a5c6d140458332064c6d884211a5d00be0038d87005e36dc02e8c79042201141d28063024634bc02981a50c7a00943878ce6834b001c6c3802f1b6e017463c8211008a0e3c6d180631f71048e0038d87005e36dc02e8c79042236c40298f5b020f18fc05fce8d017d01160178db7000e361c02e8c790422018c01480530a2221cc3dd810719ce0114054834700460f6c20f84a30c4e1d246d18f290c7a19ec04587e31b621084064cd2f017f07ac6df406386be0db41c18da31b6240ec3a48ef5084217d46dd842d1a8a34bc3468d9080bb018c08d8fca805f001c6c3802f19ce02a408b8f08805f03440038c27185200bc63c8053070a041c35286a0805f001c6c38063023600fc02e8fd7074e1c746d882131b460dac1f3802f1b22069422a8d3d1b86137c885402f842614842038fd9005d017601f80071b0e046c0318800805f34bc0d08d44800f001c6d1802f18f201746cd91151b6e02fc6d485a30192343437f8dbb04a2048c07b8115052e339a091c05d1b3600bc63c80071b46047601f8802819300bc63c80071b4601746cd91151b6e02fc6d485a30722093c92085ac817f00bc63c80071b4601746cd91151b6e1484283820d0f3236ec2cc80bf0e56343205fc02f18f2001c6d1805d1b3600fc1c890ec80bb00bc63c80bf1a1a03246d4811d00b9032605f8d0d005e31e40038da3041a03246dd903b06be0e744458db719ce14842d18fc8819302fc686802f18f2001c6d1820d0a4e167c064888b19ce00e408a8fc91b6e0e7441740c9800e368c0178c7900d20d7c1bb8e8b1b6d017605f8d0d006e00bc63c80071b46083480387991b6e36ec064870d0cf63a342c6872700ba3d546a2837b188a36c2064c24119ce0f8406440bf805e31e40038da300d202fc6d48ec31e6a36da05fc02f18f202fc673812307c2032a05fc0590a1a00bc63c80071b460834120904701f6029c33d82cb0b1a0f1c7818da90f3236ea017c0071b4607a46cd82151b6e14bc2c7837d06f236c46d483c3200e351468680bf01fe00bc673458f842a36dc0f48d9b0a1a014c0038da3041a19f467380bf1a1a401c6d4810b0f4243246dd83c51e7502fe07f80be842b07a46cd850d0052014c0038da306fe163c3a28c8f049a36ec87d8da883d300a402980071b46083410a8db70a0e14840f48f031f2e36ec686903b06be0e2c6478da883d31a242c68e8d03d240941af85ad8db6339a10ac02900a6001c6d1820d071e08542d68d0d049e3f0c31f863d1d1a16340fd84e10db63fe467345ad800e368c803903b1b521e846dd4215800e368c1c7852f00a6083410a8d0d200e40ec6d48dbb02160e0c7818db10d1e108493486431a5e43346a24215800e368c1c7852f042a36c41c18591a20a36a210ac0071b460e3c297802924d235140fc85f51b2102fe127820d0a1a02fc2c78db71e7608546dd8da906f21cca2c7c053041a14841bf8fb10b1a07a210ac0072206368a078c37d01b717d46d840bf878a0f848648da8805f00dc127820d208e029c06d867a800f03c410a835f000e31e4014836d06ce0dc46d48d9b1b621cd4288842119ce34bc08285f518f236440c98691110636ea003c21506be03c42948061041a001c6cd803706c20d8c6d48db1005e3bcc6c880bf0d12) (ReplayFast.packedGroup 6 0x2fc6db851108420ea47d58db11b7e01746ba85311fda444c71080671cb2359c6d48d91013e0d6c68b82b306d234f45b9405d804e02fc6db84211b6200a463c83a900c6368c0fa80610a520d6c6a28d3d04ae361c02e8dd900ee3cbc65e81a906a2364437782c303fd01ae7718da280c700a463c911500c500be8168d6680530f0c05f8db7005e368c1c7857d1aea00a40d28e8a8053343405f8db7005e368c2be8d75000e361c2978029202636a2014c027017e36dc0178da30afa35d40038d87042200a42108db10706403c8718dba805f00a401380bf1b6e10846d8807906e200bc1118211044e361c6ba8d911e5614c474c8d0d20263514328818f09460f82017c027084236c41b88055069200a40178d451a7a063c79c808a805f00bc6ba8027017e36dc2108db11d3236440f98dbe805f009c05f8db7009200bc86c8da8805f00a401380bf1b6e10846d886e50a5235142c78d0d00d600ba0f9c50b0052434c1598227205d07c66df8503206d07a67768d6682073c8c68640c9a08636fa05fc53f00c717dc2108026808b14640f84027808a36dc0818d91004e08cc1148c791ace00fc0f940278192368c01381e91a8a017c03181031b2202fc6c380451b6e34bc6df87470d6e31e46ba803f0a9e193c6dd8127069a36a2013c0c91b46040c6c88027008a36dc697835f074e0e7c63c8da9046633240f5c6430e5216846e141e980c603246d181031b22009c0228db71a5e1d1c7bb8c78819303241e141d798a63512064c027071a075c0818d91017e361c0228db71a5e00cc283868504523a3439380c918f200fc6df854703d2351435b81891aea410c29e928283d33adc93481270a6a36a42cb8dba8193075c0818d91008a36dc0f48d7501921cba0f4c027071a3a020ebc1031b22009c05f8d87008a36dc697851f0a4214746d18d751b760e3481490210e9a153c1308d671a8a10b463c820b0d0a01440c38135057a4402081c0bf1b0e01146db8103032b147c0fe8da282070f0c0ca8d75004e075c63c80451b6e08ac08141d7807e0e9c0d68f6c820736fc05f8d87032a35d401380451b6e34bc0f5867b0cba075c081835f06e6368c73b8f330e9a3cb46a241d79a5e07ac7468727008a3f146db4195a052359c0228db7042606542838d2f1b7e3a440f54195a052359c01380bf1b0e01146db80c9020731e401f8102819301146db821303ea009c05f8d8700a60dcc1c28da31b5243f4006800b219e032433d858d03f609348028f2e82070d7c0d6809f197a01a46d4836b1b45009e1e180451b6e02fc6c381d71b4607f46d8810318f20e1c69785070456009c7b38d74804f01146db810318f208ac28380bf1b0e075c6d181e91b2207f46978db1032a0e1c0138e7700ea35140d88e9f11ee3a6c0288dbb0716097c6d486511db507f6290851d1aea36ec03a8e9e83d3075c6d180451b6e36c40818c79070e02fc6c38d2f046640a46b3872f1fb207f46ba851d057a36ec130820a83af01146db8d2f1b62040c63c83c3032a446a081cdb11fb6359c0eb8da3008a36dc28f81e90a0e02fc6c38d2f042a364412986ed0e52152c2a282131aea153c6dd85970205094e0228db70a3e00fc05f8d871eb235147f78fdd0746046c6d4868b1a1908561148fd883af36c47ed8d671a5e01146db80bf1b0e00fc0f4839103ae36441148fd90a363e1a0ebc069013a0484673811b1a1a029c04f85070066075c7f78d45026a015c10a8213049f3a046ba42158f7a0bdc3128f330e4e40dc6ba41e9807e02fc6c380451b6e0d7c1b783811b4636a4034927c820f08bc1ed40bf817e0f0a031c04500c636da05fc1071a1a01146db8d2f044a07a410a80bf0e4d085663c80071aea36dc11282151b460dcc6ea8055049e36a435f859919ce36ec05481191c4908560038d751b6e089429e82531cce0852129c35f1de1093e1b9925683d336dc0f48e8d0e4e001c6ba82250a0e39d46d48ffd1b4614f47c341e9a04a339c1f18ef6820f01146db90291ace141c11281e9020e31e41c883a31b4636a43458f051ff9041e0f4835f2052359c0228db7044a34bc01981071f8508566dd851d0b3237e20f4d0291ace001c6ba80451b6e07a41298dbb0a6e093411285070a2a1b6c67380fb014e090416583c520960d1a0f4c21518f2013c36d8ce724821afc0f4859906e6002c6dd8f7d1b45085601f81e90b5908367408da283d3089428380fb014e090416583c51f09040e73a8da880c7140c6df404580c6361c0228da30afa35d4003820c808b018c6c385111a5e01146d487350742339c0818d7507ba3eac1a38e8f18f2002c6b38215049e36c2081c3a1000e43e46b3404583d2343402d80631b0e34bc1f38103074a01142cd8d75000e06be7f68d66808b34bc0318d8703d2343402d8103074a0f9c63c8131004e0db41fe8d75052e17d46c8822d008a33242c788470c7e13840d78e8d0c4d0a5e0f4806307ce04c463c8d871b620a5c10643a586920d7c1d483a518f236c401383fd032a35d4043863f0c7a3a3475c8ed10696138469e86279d3240546c88d6704423fd22cdc03f1f561d0c327812f0c9e019c29881e11cb2027c17b91550365095e00383c280c707a42888063074a095c6d4862718f21d0c3898d751b76370c2cd85b520522afc6b385f5041e3642313c0630c4e))) (q (q (ReplayFast.packedGroup 6 0x160028d67004e366c01580031aea0d7c1b3837d06f2368c6d88da90a5e3bd48038fdf00863512017c0031aea086c02980271b3600ac01a86d90dc63ae432290d5011602246d88185031a03dc0178d451dea368c767842d1e2d010e6c381f91a1900d60138d9b1e3236fa017c0051ace000c6ba821b00a601e46868651005203fc1d585131b0d00160018d750436009c6cd802b000a15ec31f40299aea36ec79790108027009c6cd9017078a000c6ba80071b0e014c015928119ce010479d8c831b76403c6864005800635d402980271b36001410d82dd005601e486a8df5011602246d88d45030a03dc77a8da3002636a432887ef18ce445c21686e71d9d004e0018d75000e361c0138d9b0b720eac21f86830dc23f3c80b4005800635d410d80271b3600ac1b3837d1b4636c477a8d45031a0b0c06440038a62009c6cd80051a5e000c63c80351ace004c6c38f2b1a1a013c0148d911cde089c1b3837d1b4636c403a8dbf08ea05fa014c0351ace00a40018c79000a34bc74c80bf1a8a1b7c6df81350cb24462009c0351ace00bc009800318f2009c6cd80051a5e03fc1118d0d200e368c1b38886806b00bc0018c79006a361c082916719cd00d6017800318f23cac8b38d0d01f2339a017c0130052000c63c80271b36001469780350a6200bc7958d0d009e010c31f86411cf23a3474380bf1b22016c6b38fdf06be0eac1ca8db11b464a2c8008d45233e36ea02dc2271fed010e0138d9b010e02141af837d1fbe36c46b385f5044e3642017c029000631e40138d9b000a34bc01a8d87005e343402780430dc619148208087045a0df406d40439b0e00bc0098029000631e40028d2f0a62009c6cd9105017e0d7c1d58d910372185c116883d1ace3bb4094402f802600a40018c79004e366c0028d2f006a14c48b29007057a368c1b38055010e18fc3208e790d7600a40018c79017e36447a48dc2802700a40018c79004e366c0028d2f006a36a41bc805b005e364430b8d6700c6361c11680711cce3f846dd80130086436c0998da3107a0e640dc40719b52000c02d802f1b2231e40318d87045a00140138d9b06f200a40988873107a12140dc4063800a34bc0138d9b000631e46d4837900b600bc6c886171ace00a401a8f2b22ce3434673804f078e021c19b863e80b736a463c810b0ca23cac6c3402f800631e474c8d4500a2009c6cd8379005200146978035010e18fc73c91451b7d00a60018c79000a34bc0c981871b223a646a24003804e366c0028d2f006a14c47f680671ace1c24126802919ce000c686802f1b5203f402d8d870a9e36ec879835f073a37b46d1405b9a1a339c6d480fd004e366c1e380a70a1a09c412090cb025e0b2c32582210dba36447d08ef306ea36c2001c02919ce3fb46b380670a623cac7338d871b76000c6d4802f875e4412001c241004e366c084859f0006018a014c0271b363fb46b3850d00ce1c242988e59057a00146978039005e00a47958e67022a3f4c7e8864f0132368c1af83b102ca36c46a2805f00b500be1d790e48053343401c80671b5200a401780639e6a368a017cd4500ae009c6cd8fed1ace14342988e59057a019c0028d2f06920d8402d8db107623544017405b9a7a1c1a017cfed1ace00146978d91005e36fa014c039004e366c7f68d670a1a14c472c8067000a34bc74c8d91208a368c1b08f6300523f9a017c0271b360d848a2863300531b641108eb91b0e3c8c2a78dba800b0784002842d00b600a463c879b00763e9c6d88d3d026e06843ce8e830ac500a601780631a8a016c6d4807100523642038c0271b360de40c682271d8d018e002842d0a6201c40318e7d1b45018e8168d671d32364403b80271b36016c6d48379005601e40f080550fde194404491170c7d016e0028531004e366c02d8c790056018c1af83ab072a36c46d18d3d00aa3a640388d91041201dc0cc82bd011618f43208eb90d760bd46e183171b0e3cac7898d0d1e4636ea02dc005085a1e6c1d78fa71b620d6c69e4005800a016c08c8c79075e388208cc0271b363a646a280bf0dbe3a1c2fa8db106fa063c23140bf804e366c2fa805d80ba36c202dc0271b3600148168d67006e3a646a2805b18f238841af839d1b46017c1a586e71cf2029622b8dbe80b700148168d671b5200a60138d9b06f200dc74c8d450bea370c6d884c91b7e063c2334005804e366c6c8802918f2001402d80a51b5219441bc807710e643cc09840a5800a018e298910480b700140148c791b2214c47958d8700ee1644009ce671b76009c6cd802b06f2042c86d820c800b00a463c8d9103c2009c6cd835f00b6368c1cc83951e6636c46d4902d057a01dc0cc8d6700c63cac6c3888b0216339c80e80130c7a351432e8051000a0582031c0271b3631e40cc8da90ca240743208e871b861324232405b805231e402a835f1b22009c6cd807700b63cac733902d1b0e36ec6b385250a1a0d3c75f867d0dce36a46738e7902324a2202dcd91005231e403b835f00c6016a03bc227005d018e0148c7900aa0d7c0138d9b075636c41a586e71cf201768a38dbe80b731e402a80271b3600ac3288f39011100a60f0806700761c24126802906b604dc3ce835f073a008c07b80e11b460294686805b0d460d2a014c53105ae3962013c027009200a463c80631b46) (ReplayFast.packedGroup 6 0x366c0098c79005600148138d0c80b30014001854d1b6d0146044803780a239f42208d44806300140018db7004e366c7aa8dbb0006009c009800108b20ef41dc80291aea14dc03a8e7d0b52426c8874029804e366c00280031b6e141481b801318f2009c6cd802b000636dc2828c8f1b5200040148da3072636c40038d6703be014c00287250e5216343218f9718ca1c6c68687e319cd00a60098c79000636dc0138d9b1996000c6db800503e1004e0018db70026361c00080290a3e368c1cb8da90b4600140138d9b0a9a1c9c73c8eb519ce3bb46b38037014900a60098d87000a009c6cd80031b6e141401480590b32168c6dd8da90f3200c40354059804e366c00280031b6e00a42828f990a9100c60138d9b00063dbc6db4029804e366c018803703d2339a009c0050002000c6db80271b3601646dd80131b520eb409387990051004e7ed8d6700b236ec2a78d750026000c6db85210b56009c6cd8037000a00046df8d050c6636c4697839b1b461a2c4198d0d0236098c8708f0f01e901660138d9b1fb6359c01b80050002000c6db85050a3a01642a487251d72016c6d48f9519ce3f246868f231b460e6c6d8805f9a0a36fa02dc0050002000c6db80271b360eb41cb8db11b461fd40814059800636dc0138d9b000a00042cb8da9075a049c1cb80299b6217c46d140058002000c6db802700b236ec0148c79000a16642cb8d871b520eb43164029800600a46db4005800a35d400080031b6e009c6cd80671fb6359c11282291b0e3644316839b075a06b46d18da90e3e339c7d086fd0db2343475c825f1ebe081402f8d44800b000c0028db680b3000c6db80591aea001610f8213000901660278d87000636dc28b854f1ace08ac63c404f800636dc1188225000b1ffc63c4001800636dc0028c79000200a611585171acd0006027805b1b46009c6cd800518f200ac0018db70a0a1c9c3948e790c860ce41e2806119ce00a46d48e191a1a40ec6dd851d0b2e01046c38c8f000235d2020c0271b36000c6db8c8300823e6c697402980c2339c0018db7004e366c0028c7900561c9c73c8339078a018c6c381250826001463c805b1b46000c6db80271b3600ac3938e7906720f140308ce700c6361c394864300b200f463280710e4a16342d88e81005101c60378ef1015213e41ab83310fc610f46d840638e52190c392858d00b6368c0138d9b000a31e401580031b6e3f0c686903b1de236ec29e8d231ae901860018db7004e366c0028c7900561c9c73c8339078a1ca432187250b1a016c6d18eb51eba36a4686903b1de236ec29e8d7500a6348c0448d8701ee3a4a02dc0271b36001463c800324a236da02ccd91004e366c0028c79000636dc02787291996368c32187ad1a8a314c2fe404f804e366c0018db70a0a3b8c2a58da30087000c6db8521049d00f602980511aea39dc6a24035800606546db402f800636dc0138f071b350016557802f1b4600146ba80031b6e009c6cd803d1ace08941148d871b22153c8df8dbb19ce010c6d881ad1f0232f401a4043800a35d40018db7007a359c1148d911c4234bc1128d870a9e36ec0178da30a3e009c6cd833b0db23ae47ac8f231a8a3a9c686403d805e368c0028d7500ce000c6db8027007a010c6c3822f020e3644710842a80871a1c01e80031b6e009c6cd854f237e1c8c0938dbb19ce00d66868da90b2e1bf2017c24f000b1ffc0018db70426001439381f0800b00146d18069000e361c0138d9b006e000c6db82131cf20ce41e2802f0e4a163401a8e2d008636a475a8ce70072048404e404383ea1e647788d0d00b200a201ac593000e361c0018db7042614840138d9b0a0a16ac2db8dbb1b5243742de8ce71f923432017c00303e236da009c0271b36000c6db82130a0a1bb481c4005804e366c0018db70426315c0018db700c23d7a001c0271b36000c6ba800518f2004c0178d67000e361c01a8d2f008606a40278f25014232f403481211b52368c6738ed31e1a3e82027c0031aea00bc6b380071b0e001463c80351a5e010c0d48013004e366c1d7839d1b52368c76986e71cf2405c7d083c519ce04846954043806a34bc0178d670026001463c80031aea009c6cd8d91041e013c6d88043073a368c20388331a89010e0178d67000635d46c8820f006a34bc009800518f20d6c021404f805e359c0018d751b22083c0028c79006a34bc01d801307623be4021ca9d1a8900d6009802f1ace009c6cd902b0dbe1ce46df82b709c500be0028fed18f1004e0028c79004e366c1af80131b620d8c7a58da28027001463c81af0bea36441af800518f2000c6ba80271b36001c6c380131b460d840ec8da88027009c6cd8037000635d4107800518f201a477a8f431a8a34bc1ef8dbe800b009c6cd80051b2203c4013802f08b210ac009802f000635d40138d9b205a359c0038d870b5e36fc8a386e30c8a437c07b82a28027000c6ba8013042241346b34013805e000c6ba8053004e366c0098d67205a34bc81985091b7d004e0018d751b76001c6c385b5002636a48048ce7201a343408f82a2802700bc0018d7500a6009c6cd850d206634bc0038d870b6a149c0159281201e339c6868117002643ac14f402f81b600160018d7500a6009c6cd802b04360014017868f0c861bb486a808b1b6206346a28ef50245)) (q (ReplayFast.packedGroup 6 0x17340084103864a0ca42cf83c880a7120402988270206186c3fe41038902040a083c1bd06560ca424d8679039104168e681c9060e201a081c4df064a0c9c6d2838b1b3903fe0de832b0652126c33c866d039603f40e140f1896e20aa077c097036903b6195832702b210e2074cb4b01aa29a206dcdf70431033601981d481930c2430082390bbd031672d8e570c7102fe13f80a98c3e0cca052c077013f1c1488f409ba0ca468c903409586520cac361408b828a02266f381be810f108c20e80858aca007203dc06f0e9101de2528f0a80eb04840554071890637c2036c3fb2151004600887de80d700443dc406780221e2a031c0110bd50186008915480bf00445f6405d802242ea02dc0110129016600885c080ab004485b405180220cba027c0111f1d0106008907080670044074403180223c82014c0110bc900960088f888047004473f401f80223daa00ec0110a01004e01180118f7e00a40f081df0ff600440098025003a3212008c7fb0022007c009802502a200ca012c7bf05061d9a009c0130305007613981a900650066178924e8027007401280190026004404f84f3002215ac23f8efa804b01ec01287630026004400f8031012e0542018c0250f9a004c3df81e10032077c792835b0fce078c16987e51ab9009601280ef00820142012c01309e6004401881a9035a009404b856b1df5009601287be806300c400940418f7e0a0c02c40318032004404f801d8ab2013a009c01d01de00c4009877b0f7e004400f81df0fce078c3c78151028a349a009c029003a03bc01887bf03c2077c1418c7d0ab2004c0208783101a020c63540138f7e00a400982f105d61de2020c7bf03be07840148c7d190a17d402084c90b663282020c7bf005207840ef924a806300a43df81e103be1f343eb80590eee31f4178855900261f3c2fa808308c2326200ec0290f7e07840ef8031190a03bc00e87cd0fae18743ed87b500821f1c73487ca803b1efc0f0802903be00c4642807b003a1d8c3b5861d0ede1ed4020875d0ec207dc3af401d8f7e077c0f08029006231f42d98029003a04ca018c07b00aa007484a80590ad600c202cc0290f7e1f343b387d704f618743e387b50fb500c63df81e103be0a0c3f3803103c630e410b8cea80ab1efc3b182830eb50076008801d0ad60332029c40909bd01463df80290ee9013e01481e10f7e077c6c040338f7e00a40f080110032077c6998dd309fe09cc64280330be635f470f82b70a1616fc2e4873d0e76196c370804f013e3fbc0c28d4f026a4462027c35f0752115c7054047897a103c26e402980521f4a01ac4bd09b900a60768029053215ac3fd87e10f2600dc4094029904a1fec01a8029008e060c07788210f7e1df417887a704e20c8c3658e5b03c20c1c258901f19be3aa40a987f121ee207201ac04f008d00a60c180ed09f213cc3df80291af200d2027c32d01d9011e41487fb061216240c180ed03c2013c2bb87e1008e1f4c3d3863723d21b2a027c589030636f2023c1e101ce09ba021c23904b9010675585e1233a05ea01ec2eb249d00de05e90990ad100d60f081df1ad236e41098d7680631f343c780bd0fed00be09f8426805702cc674402983c2077c6e64027897a100c26e402580f61d6416e82f70ec20c0c3ad924f0ad61d92009c1e103be31fc27e8d28800f40a4023842a800b04d402b86228007015c05386288003009c6cd80031b6e00041af836506ee0dfc6d18da918f200140038d871d02340c0624007809e00160018db7004e366c000837f18f21ffc0038d9100020d7c0138d9b000636dc1b28da300860dec6d8837f18f200140d381ab1a8a34bc342867b0b1a3fcc1274005800e3644000835f004e366c0018db706ee36a41b28da300860dfc63c806906f636c404d8ce7000a361c74081271aea3cdc69786850cf616347f981d6800b000c6db80271b3600041bf8c7906ee36a41b28da30f3236ec1af85050b320012003c0031b6e009c6cd800106fe31e41bb8da906ca368c3cc8dbb00d20dec6d8835f0a0a06b465e809b1b0e339c2cc90571ace00167fc8007048219fc6ba86a70a7a431c7788d0c8003000c6db8005005e36a40f58003004e004c000802f077a0edc6d48d9b18f200ac0028db71c323434037802500a635d429e8036804b000c0008027002600bc1db83bd18f200a46c88d9b1b6e1eb46a28441005600146d48e191a1a022c01281850326339c63387ec8053000c0008027002600bc1db8da90052361c6cd8c79005600146db8035007a00c439387291cf2190c19c8eb501120f1467383f300821942018c003004e00a46c380351b3600147da8db6805f004c63c80311b460154002802e806300a46c380031b6e07f400083931b62000c6db8005004e366c0098c790056017a014c0291aea00140098c79004e366c01580310e52190c7e18d0d00da000400180591b520edc1de810b0a7a014202cc01318f2009c6cd8031000636dc3938e790e4a3ae400080590b52016a02cc0291aea00140098c79004e366c01580310e52190c7e18d0d000636dc3938e790e4a3ae4000805900b736ec28e90e71b460e4c02e40598a6e099474e4031805235d400280031b6e009c6cd8f551b7614dc2ae80590b2600c4132858a8063000c6db80311b62000402c85a31b520e4c6d1851f004e) (ReplayFast.packedGroup 6 0x51417683190d9a19540f981be82f712a408140a9981a02a42b5817a83271874608417b832602a44588bd70c3a032c0f9817b032a30440e6d11d0bba175c00f419583f622c20bdc0a903262f5c30e81cd03262f5c30e8c11116205ec0ca81f3041a39c40e189f68327064c2b580a883fb15b400e4193832622c20f3c0310c21064e06581f319d102a660688b10152064c1108be0832702a40f288b107f62f5c14a819283cb082c5f0861917c5069e0f281e703c102a6054820f17ad02a660781a7015222c45eb829513ee07f453289f70432129c14a83fb03e6070c33486550ca61b34087831f01a20c0c7d2816915ce085c5d44219819e44942b68218834f2f5c45889f71616129c0d341ff8cbe0022054cc0d116207fc5eb80a904420fec10d422184162c5460d8a010612129c8bf421b8416064e0c98c11095e42a44fb419393522c5c253925881532f5c45881ff03263ef410d896d119e02a4472421b9f7a083c4fb84a70666482c51d419383263c3c261919d22b2033c892856d22ba08662eb8040832722c406581f3032647b210bc3fb094a02dc10c914309220f3c37d86d50d3a085a10cc7170e421a5c36a8217842a0bf431b4215816e091a107c61f181d083625384a513dd082e30f861d183508268278662840b14ec2f741ff840a07fa0bdc17b041104260848bd684132b4413e8af2840b0a241468be083ff2bcc14a8b1483fb0a0467841fb81e6074466741f988f213620f4c72d09cd07860f081e883ef12c453241d183a229920f9c1f3016e02d44d441f3960602cc4f741f1819633a2013c309060e29c2002c0270009000e01380028013009c00441eb804e188a0f4c02709d90786013862e83bf0c1c1828a2e83b312048d741d780fe484a0e8c0d5168d07368978c10835f0bc41768a94835b12940d5c28921d1006e26181d11e1e425c00d915c834f39445a341a5861245fa0cac3f117f5064e1fd83f118090426144828f150103ee678828101f60424916417b851248ca0acc48320f5046672b919282230c2413f8e5520f9041613f83050c6902560798d0e80df0c5430081bd1cb6395c16486bc800f001c0f640679f7e450a029c53900dd009e0c9882b004e3c3c0299124804f009c3d4405382320c9c0294027812a019c3ca8027094e046407fc4b1099e1c5c051c65502b1019e04a841b08b2028c86184bf00ce157c30a40a38f2a064c04a8119004e397c0bd8807027e0c1c8bb828b0fb902560518459004e12c40c981190f2a129c0dd832b0652044424d80950cf21b54336871709a206544038831020a0c1c930831d1c96116c0a980ff0f0a0b7409f880f01de1dc20cac795004e129c0e0813f0856109c28a849d0c2618542ae80308223046461640a3804e12c408c8795094e044426787170caa028c3f590bd186611fc3c040a38f2a009c2538119022212c426787150e02064c275832b09d2139419380a3086e175439f87370b8a3092077c47d01dd064e3fe8027095e04643ca84a706560ca485c860103763e7c22c86cd0e9e0c24757831d0b9a0b742fd4187894e056208cc1190ff901be73e835d00de3e920c1c5e1211212742e18dc10afe007a0bfc0310c250466013861f0c3a1e542538325065205fc41b856b10361f7405e81190ad105fe013861f00d6209a08cc1190cd105ee41b817588da00442b3856102c3178c2ec801c82b3070409dc13f1cbd04de13a8834826738b474e412f82d60bca094c4011d590096260802503a9049e19e840124f60f9208ac3030ed904461958329037a12c47cf40a386560c9c05140f180660732071c0e302e903b630e831c80a70d746d240279046009c3fe40358046004c1a28424804f009c01a84830222137a01ac0270efe014c01a81111f2604cc3d44035a2f6044407880ed006a1e92076c0f102223e4c02980ed102d014e08884591dde014c08a40a382be45340518438822b202c22f881e822303c42028814804f03c440a8111004e045423881150906207c22c87a901da1dfa08ac111056a0452092c43322750456078881482231da40298827024e0a5409281150c36202c3bf807f025204bc3f982e70222034477e412f897a014c19390b503a20d5c6d2412980a6202c03f812702520c9419386d10de20e242a187c0822b014c0928115105612ec83d908908e21fcc0be8459101604bc3bf813381da207a097c7730f5601fc173815b18b23c4469d4115904e0494415829521fe12f40298325064e3edc78780cf224a074481d811509ba136c221813b22b20f547e38e02822b014c08a4125824a209a094c7a9060e0a5473683190c3620ac25d90890fe60b7c3f4412787f2202a092c48301e241ec415861b102a0c9426f83dd1b39045e1aa835709de002c1a340f181e2209c23b805320ee202c3b481170f29048e26b849d24ee414c21341219a5a11442f18ef0822f0fb408b40f188ee0f14078812081db12d407680a324c104567a080cf224a14cc08a41218f52047e25e905e822b104c82e8e9c81e303c430d811482070bb47b2906481e320543ca907b185a03c40814107852a462a081c4a9060e06f419583290d8a1c2c08387530da6198c3798153218a0c7c0e082dd020604fc0c4908d03661e1208dc15b19e9046637b83d0822f0c94194911f09520f2a029c0530902045683d882a8217))))) (q (q (q (ReplayFast.packedGroup 6 0xd5e1f784d2849318dc1848a14830f0a0c54c4019830e427400c8a4f0c3a29aa00cd09d02ea0924183861d0c3e2c7450380191595092684e84b1094a092457c837713ca2fa405e86690caa0fbc37b8717099a0f3422c83350836108a124c4a50c322bdc4f180bd0ad219a434c8aab16da0bbc0f191d105fe0922196c61d0c3e305a0c3c35702ea0cb423284a50e2e1c8432a86d507be0fbc0c3897505160c84874897b1d56262a196d2430e0a0cb21abc4a5096205d422983572286133c0c889fa86af1c5438b87211cb6195436a84d506ae118a229c4b108a6450c5ed445388a62772232d09d07fa450c534432d94aa0d3c8a1419188ca0cb4862866303224a4a232ce4b065a065c8624463860e43d422bc99f1fe22722229c7210daa1c5c32a87151cb6129419d835709a90dde1bb89e4889f0a1c8a94443a0ca15a450c4441a0ca15a4571443f87de29a221ec3ef13f510e678d8ea8886f15a405e91b488430fa41f888a888170fc4425440987d2254a16cc3130c020b62203c0b724910ff62578a6a87ef23ac2308a5a87e726c42b48acc84a335fc6b882511b5d0f8e2a985ba87c3289c2b4898a87bf28942b4898887b723342b4890c87af02d405b89a687ab4acc42e80bd110906260c48f2682b30564450428d8c3a48c210ac28d042903b618480ec8223186c088408b85da022a196c4a70f6d08ce131832c846308cc6264219843208c2021c2790085098630c826087870c3c1e143d18c3a3eea140c30705010f3e2ed85c287970c1c80f43c7895e1a021e1c15b0add0ede1838e60876312d433743ad894e13321d5c305060e28aa1d4c30506120c1c51943a7860a0c1c51843a586062f021d0c61d073f4274600439b85e22ad21c6c61d032b065445b4337866e0e3484e839b073b187430f817518150e6e84e839b12b627b425391fb16ed0e6e182830916890d26253876c866f427419b838d073618741a48b4c87370fbc0ba89fb16964aa45874399979a0fa45e2438d82ea0e321c9c56915e10e461f78bda871b0cdc1c4cbdb07de2f321bbc56915f10d86148914886bf12941adc4a713d90d5e725818921890d56252895a86a30d0c48640098cb200221a7c4b1149d0d36938831e869709d4489433b8ad2419456c4337866e427419d861d169a0cdc19d861d213a300419b833b213a18741a4c9fd006e2c421a1c30506910cee84e833706762cf44f684a718020d2c580433ba13a0cdc2528343094a0cec4d389fd069709d4874433b894a4aa419d8b10869309d418f4343936a2d3419dc4af09a21c5c32a818686734aa44864337979a2cbc0ba909d094a2f6c2268bdc866324ec16f892c865f2f4c30c8bd4865b2bc413b828d16690cae2bb8bda865343a445b403f8616026a01dc03f00761092032c06500d241d206dc0db1b9e37941098e16864f4064227418183023154636819718e50c9648f80d511c50c5e0f985f685eb228430e88b6856f0e1c1bd8ca484fb0c1c13e82b685a72284165c61f11690b265ed82c38c322f7215bd15b01d50336260816b01990ad61fd8bda848f091c52742b39096020c45442978a7214b41dd428186120c0c5254273852a43a2132c303060a2c9a131c29504fa2d2a130c3fb0ce9097e1f889ec84bb04fc23542578082018a129c4a5139d093e18191fa83d707ac32340fb894e03ea123c0d5165d05be229844f02de3df20b0c46d243611b40b0412182d61304090423387ee0fec5fa4231916a0fbc455422f896248aa116cd01197603e4690422989622972112cd171d021e7a111c309252908661fd83f117fd082e1848313164507ee0ec894305be24d20f9c5550aae00720ecc2e705da2d8a0b0c41b02c2075e1a1842283a30a3c896419587e230020bfc2f91b2505661f88bcc82470fc452e41138b063dca084ce5701531e8c4b34071896218ec075400f801e15ac458810900e205fc45880a9001e032c5eb802702b22fec58589f722820b74241811303b2048a089d11f0cd21bdc32981f307ce10240e8811282b305fc054800f17ae056484f40719162042405484bd02fe003c5eb807108160566458840907ce056460381fb12b905660f98195223e12a433486530226056418481d700fe258a0ebc95502062dca0acc15912dd07461f385b7079a33cc1be8bf0832b27144678a0313d20bb4184918303ad05fe45880a9001e07cc0658f31032a02a406785a91e81056660381d717f1003e0078c0e821f47542b28028820f0bb40a28606801f2f5c4588295001e041c0ac821911620a540138c11063e299436582a31d09041e08380a9097615b42b2817e801f22c4054810717ae12f414a856d00e211dc26f856513ee2c2c1f383d707ba02cc20f842b027e05440df86690caa194c34c86cd021e091c06882fd03aa0c6400782dd005217ea0acc8b1195a03d407981d105423462083cc0f01522f5c458815917f6041c1128309004e01c44b74107852a041c17e83091406447c3348699042a2c5a083c295020e088a0accbfb015222c45eb90ff052a08a41058159119e24bc49e8835121d082e87f8295041508a614a82fd0606274c573911f20e60852112cc11020f186c08389f68447280c0bd8b8c8443421c487420b84160c643668655223e27da10dce5b05da453a10cc61b1821082e17382ed16b907ee1848b7913de) (q (ReplayFast.packedGroup 6 0x12948ce833b13922ed40ad86d70d6a1be421e84cc86770cec1f480cf224a14cc79d855d006214541f38bf508f63e0a19dc45d095a13b20f2c31d003200fc00f820e804f00fc00f831d0c3e006460781e5094a10f421f80271709079625283b10a0907560f2861f0c3a281c5c9845d095a0e446ff41af85da0c6200fc06b003d064e13a8102804f0c1c8e1401f86760fa41f38019063a00fc013819308ba18740ca81af17ee27f433386550cc21b3458884eb170e0ddc19a8b4d02a6056c0738299176e007c0ea433b80320c7401f819308ba12b430e84a5099a1c5c32a81ae803f0f3424e801e835f27f42b48b10804f006418e803f0c3a009c53589fd06762c42013c02714062c5c0d7924f15890dde1828de0867715a478d9260866b0bb47bc403f888600fc18e8019096a18641f784a5067644942e6837713be4674256845d139a13340ad87150e2e1c6438086f50cc210ec24b8419079226fc19a82e31cd610a21bbc3ef094a2f5c25684d68677129419d90b306ed12d601f84a50032278c5f08af7095a117425a4507871237fa25ac5690caa1c5c1c484cc888700fc00c84b514aa110c4be44b5894a12c45ed83ef0a0e277c22e84b50999141e1f784b1094a2f5c26bc45d09ae1332221c3ef094a2994256845d08861332282c98908ba12b46ff8a3e89db129426687170caa37fc2b48ae086ef0ddc2664439828a46e219dc45d03c900fe21c833b224a173489784a5003246745eb8b2f13ba2d9c01f8b96896b1c5c32a8393872627721efc29907bd10e600c85050676129421c81cd096910e65288b9909da12c421c403f82b600fa282c33b003212942f0911d17ae12d64ee8a4f16ce3ebc597433b8a0a006485989dd08ba129419d86630cce1984283850916de2e7c0a284b48a131abc5cb83c316cd141e22e84a50676195438b84cd0a060e62282c01917ad140e23d84908a03131c27fc415043236aa27ec4ad25390d8627e828b06c113f65128283142513661f7828b089108ce119887887e728c41458a16863b0c7427e84d9094a00644d384ff233a033c2b889f7095a117426787170e42195436a8343232e0fcc5da843d0516169227fc01909b213f425289f7095a117426787151cb649844c144fd89b20c7400c84a509fa467427f929b0e2e1c8432a86d50ad241948cb8ad689ff2c2c2b486550d9a465c5d844fd83121294532929b08871c5c32a844289f309fc4d643f3a25e46741f944f3860a43d225ac15b096913b64ef906516d107660ec832323b60a2457544eb85da2e1a274c3a921e91106575834316590c7600c84d9063a129460884ad08ba133c39086d5088226bc274832305e2266a274c2831335110618e801918221294256845d099e1c5c32a844089cf0a0c4cc431d89b2006427384e9094a117489987210daa0c2418e84a508ba44cc38b865505e229e42b4898e89d32e04273c309095e129417682230eda1b4c22e86f92286303c11186cb1cae3abc2e684af05da0c24252876d08b2004217fc28303c6091417f82b889cb21f42b4885689c7174c38144e199022b02143c287049513760738edd2545136600c89dd17ae4a6c26c8716803f0f3c00f44d98caa0e4a1bbc7170caa0dda26bc7170caa0cea248c0110907159c2b08028874312b4608439d86224a9200cc019073a256a1cfc2ed09210e7600c89ed0032135c1d08019073e0e7400c84d7094e0c248fd8b0122fe22321cec019090642741ce8483213a00640ba832e8907120c26c4481890246ca26cc4d7003227b452e8189894e12c41838191099e1db40c490a289af00645e644a3a0ca2d92248c2e716b1118e18e84a3064505560aa80b90005102e1439218866f26048328a36842f371c26940198032085c1f783f1066e4274248846311490e461f7839107ab187460b4337842e006419b811309220e361c6815886430c8430f861912a10c864b9861d129d085e263801902ea124420a909d08ca032c66e80b707a9006610b8491081642742488217094a136426b801883a30a24190401989b200642488217107e241448a80770e421b540e888ec89b3085c4a444d7909606ac4b444c3929224344b388cd08eb0a2c23a44a385160e92194c28b2449085e84e821686430c0c31a42178922085c0ba8218842f128c248817506422c4410b8b11094a22ec1458328842f0a2410b8c16864305d42518491094a12bc18484d10e421b5400c8321035618dc07682e711310c8600c84a3094a12bc26887210daa05d4248887f15ca0c840e882951509128e24881750432128a25ac2e30335128e0ba8491098e032c25184b5016e47b225ac4a30922032c0ba84c72212268a251c175092221fc42b88a500ce126e2578bdc803342d400c44918032120e260900b066d120620d846d1dd111d691282fd086d006623a801911c511d684e801912d211d430e8019129111d60ba84b1003211d44a8897322861c8436a8ff1122911d600c817508ea1c8436a83150902243431b894889031c8436a83151226253c18f828311f911e6489856911a111d625884a51d9a1342233c28504950f6e32a83da88cb119457c861f1639119630e861915ed118e30e861f11750f5623183d5017a187442b446390fa1874442436186c22822229c3090c6d0f8e72b8e5b239a377c0a9918487bf10341e6c58107c5) (ReplayFast.packedGroup 6 0x120c30d8a0502f62e421e6c3c50176122424b909d224a1734145811b095210dc17e83cd02063e2a08dc9c713fe046c4ea4497878a02ec244916b092e261c52384b585ce0f3224bc3c50176122484e83c5017606148b5828b092e23ec8ad4497a2563032244d19d1d56299c1458307043612a40818b8284370c1c4e3821b13fd120e23a89f888733aa45d9421b843644aa090c121039d071e5c18497087202ec0e68299008e071c5748b1b0906288c95190ad02a62c4c2e986d70d661d44251860c89072ba40e684831635071e24484390176125c0e381cd23ee0a6401e84dd1421122605d8439092e0a644d581c709ba261a0e3c0bb0872125c0e3860113f212a405e81c30cc6396c0e691f7007a06f4550823b229a04fc72f8ac2838f071c0e68b1b09122812251c57120b5125e05d8443008d1226539803d159110e621c8b4889070b7c13b8175162510e605d843913f22e0c586830504ea08e401e81e50c022b22221c2f70906475221ccb49161a060c8b0827513f2172c8a040bb97fa2f6421c80bb008d10661848e628177304c184861b0832110c05d8489063645cc8dd8a1120fe28f2244c61b0d961b3472b8497091242b48db8c0d1766174c84144898d2e122224bc697237612265118a11130e02f41438a3c8177106412680f7017627e2221c29105162a0a20cc29d0832186c301919107850f8e14192248177186c23a8a830faa02ec1758ade823304641f140bb896e12a41848e331bc60f2c33286cb017604d472d8003039508ee25480bd0386199c3558e4f05be0a9415c823b228110ee5118329130d0f0e56983c3137110e6609843908763d4460a443b8872011c4fc8c15213a0f3c21d8a66887310e44fc443f8bc20bdc8ea443b961a30341e48bb288732c348438b48879f42242f08dc105ee12742c38585079e17e400e4429a3c62e4220cc29104fe2a321edcf3b0bed0f3614591408793489c2b441dd83b6077435e43c387862ccc23a8b528787421c9548be48763233405e890c86970ec41a5894e876309fc13c8906866f22fc17588c484b30964365820d860a09ec172831882670c243318655018a457a023c96502660834023424b84960bac34b8f4c841b256c4a4890d041a0c2446688f9007a24b2197c5690cc60c2490a913e84ef0a94339420d9e6225a2023c9650266011c4ad891f1292243413a8239060a08344b48601119a0794496420d92b60cbc483891b108a02dc13b820c865f0cbc4808841245202dc106c0cb04190cbe00d832f11aa20fc06a80f3019602d4667432f84ea032c05a820d99b216dc7a0404792ca04cc023813300d6256c10688dd11aa23ac45e88d711b20ea411c8275065d0836106891b1202230c48b8307007a23ba106c92d041a2522160c5d3244508361068275066d083618882c111da0bac106831885830c4411c88cd05820794175860111fd0cde13d88ec865f18040f242c18472450415581e311e90aae05e91ab0ad1096e18282df054a49d41bb41e5895202f41559140819309d416f82a5019104ce4b2896712920794160890b123a096c4b081331d61096e11c828b0c3604442bb8343096e12cc36588e112ba1a7c12d804323ca24e2160c90d03ca247c84388cc83cb25244ad81e5098624341c8832f21fe0834160843705fa0cc418c42c1918a20e48fa88c6841b0f6c36641e5a0ba130c30d81e505162354481891521fe4274482890f058240f20f2c61b20ba079446a8903122a43fc84e890505aa243a0f2d05d03ca0cdc45e90ff086e236c6b741e58c360c1c0f28319065e43fc84e820d0ce219542b488c5073f0b7c463420d860e0c641068cd305be23ca0f2c6cb0d9a396c32a856911a643fc0f2439b8952070a1c8c28b052a20fa1adc28b052223b219dce2b1c820df465c433791ba186c4754335a4a6388c651432f8c3625a2177c3bd0a5e0ed205ac2ef016e02d446042ef907202f441f420d924e453449741e5918e453484e88ce833f020c013801f0032067c177845d063a129c106832f0c3e2eb40ad81e516f90cbe253845d172a056c0f28b64863b276c30f89f2841b4224255919d05de117418e861f14c608345be431d8a0e2d92177cbcf0c3e3012106c45d094e470c6ff83070711079683286670cc2045419a8b94833f01ac013411585c610e48324083833e009c00f8019010644942e681e508ba12b41068b5913822d94253839f022908363e889cf13b6056c94290c10dad07965d4820d13de2de41278bce833f009c8ce8083803e27b400f8019094e067c27e87150e2e396c32a90650105067e5e7818914bd020e5b29261066d009e00f8027180100fe22e84af061e174c01f84892251009e00f8027033e020a0eac01f1799067e30e832e8107020c00f835b09fa1c5c39086550daa07541118b768107007c00c8bfa807f41640ad84e2804f007c1ad8027003e00fc30e89f516fe0bb45848abb03c60a0c8e882fb020500fe013801f003200fc4f789f509fa0c2439086d521ea270201fc019003e009c01f845d09fa1c5c32a906516fe0e6c1e8403f980e0c248fd8b78804f007c01f802708ba007c5ea8b6503aa198c35783c3172a199c33089db028a2a8c177819f0106140c5e141d58946276a01fc4a713b5009e00c8bcf003f006418e803f003e075430f802703ca117425691250b9a))) (q (q (ReplayFast.packedGroup 6 0x18603080b100bd05e610f8d1082cb059416b4157850e41cc0e1411b823604f609e82b7067504f61ba8381070632a2098ccb91c6a0dbc657411b994e32da045c40d026100be017808b030a15ac5fe81c717b102ee17b82068163053409e408b811600bc0588af512222b7c57489ab060605d4035856b16262c6c58285d302b602ea058c08b005e02c45b5893116be271c173830302ea01ac2b58b8917222dec2b49141006e198c1388b211cb6395c0f0860d094628f2058c0b117b102ee254809a8163055c045802f03360bb40ba806b0ad647dc2b380bb054a046c0dd8145008609c413a80b101ce099c13581f51daa173416686b10caa48140a040b1837647dc5aa86010161046e4ff8a050ba63b5c08d857104e209d482d89b8817747dc4ea8bb9177e2eac25986010ad2450405d866304e2039c82d8e5704d615c48d08ed482af022c0178157129a2e6c52982e3039e07345f3827702f1073e5298b9b061a0a944a682e313c22ccc11c921f0d81055e045802f0ad6011c176817502ae05f417c8d3a82831aa4845862a816302ec058825b168102ee5948bab047209d40f2408b97b22c34017808b210a05044988a971722271c1788309249e02ea0a0c02f03360bb4017808b05320504073817b8ac2159c0148ed504d50506017808b210a066c14c8a7302f60a0c508899702ea15ac5618ab70952470a045cbd9005e060c0458ad316360c4c0a0408b805e066c11d81cf005e060c0458b91138e0c248a080bb8ad62dea045c1cf005e060c04581af06ee02ea045c02f0ad61b3435486970caa073c04581e305fe09140a28239137105064888adf15a62a0c4d5827b020615ac0a041cf850609d4546417b9f820c640ba86cd0a2e05ec6c28d5b028a0abc0f3419b8ad6011a0bcc17517bd05be16c874e82570f9c095415584f21a520a3c47b024d05062548b0480c711bc20d81d7097e018c12b85e902dd022e55b8569132d00be0178bd880fb08f435e404386060c6404586cc805f304c586802f00fa010c0e78147028102268a5813f011105068fb828b02aa05043668bb305ce022c5c14155940a27544e3861b0bda43444ff414780fa3d440e740898112066c0568459024d022e0dd823e808700bc03e80431ea227e41458b8305da0514045814105fa0bec1848ac903c60ae435686990489022e5c1814505da1b34354808b05f60c2491082b881172e0c60a861b01162af2021c07d005e05545a4830502821b2c34f804301a205e4017815517062d24182828b046a040c243814682ab467403e408b85e20a2c18f86cd0d521a5c0a282fe80fb00bc03e81cf011645ac0aa81410d96396c10d8a66847f051415281e6843735ac21c4155810a2ff2045c1cf005e01f410d8a73049a03dc0a086cb1cb605540458a6684770bb45c1408b81ee09344fc808b0bce061420d846d046f3ba48de82db1d021ba2045d12b047e30645c4882d0396072430d808a82ab29cc40c8c0913e229845bd861b239a435c045c1550115086e145808514c22dec18381af0d96396c8958eab1805073e5c1807d17fa0a2c2b6829d03de45c46ad417b8436261a05dc30916a900be0bd80bb039e299c01790ad12c900be073823712ca402c24e84ab23ee0a2c1e685cb17061b2c3668e57005e30345d985d30c361822017ca05177e06ec15281e708fe00ba11bd0af12c9073e05d817b14ce08dc11d83cd0d961a7c15d81cf16920344021c04318290aee1e686cb051608d40dd8437057630645a78dc5177110de145861b172210a421b42bb879a1b2c72b82bb0876465416f919b177d10ee1458429086e10645d9443796aa096c5df4429853a308a1e6d1f7051618dc18c861b08510aee5c8919b164108d65028235096627fa11dc28b124625c449f861b1b8a1b2c1a14237846e39942558147169108de4b8823711ce12cc4b540bb817608ec137c56d08fe3a942b28031003a184429585f6847705ec05d805d11cd05ee0bd8d6b04760c1c0de80bb05160aec30d831f0d961b3472d8e57039218240a985cd13f22e0c4b2846f08aa0f0c5d982a505be09ba1e1c2db237a3a0215dc23b02f602ec502897117220aec0878bbe85770c1c0de828b054a0b7c18c86cd04df04ec0f3423f896e47aa11dc17b12ca2e0c183828b182a186c18f8c0d0d960b548ff8bb2821f0bdc2b6810e846f248c0888970846b281408889b882df46f40b7417ba13a05ea0f3c6a90caa07040df82b90576123411f920c82f7079c8b9828b060e0c640bd86ca83cf079c16e85e123aa25920f3c30705160c643658e5b0bc242244b284ab05ee07240a982d6810b15b40f38ea50109079e27a858703cd07865af914d171105ee72d8a6c828f044460a4141851618dc0d791ee816306ec0a2823a80fb304c58683c501760a2c1e6807d23ee0504058861b08ea2754173831b08321b2c4ff8dc521a226e20a0d1f70162186c23a843b23922752058d1f7140a12d45df407d82f60f341e280bb0786039c0bc828b00fa186c5028b91095210dc17e810280fb0a2c23a8797140a271c4ff830905da06bc25991510d961b3436885710ae615d472b86970d521a4c30485cf132e0bfc14381e3028e0504058826f03ea08d411b807d0a8207821e1c3c30c3628148438b54878711d41e18a05022212cc6e8417b879a29cc14583c50176) (ReplayFast.packedGroup 6 0x13e01a816f009a12bc0aa82a5061e11fc0dc81bb009e01f409586c705b21d3c30485cd23ae11fc0088be0825742b4598407da1a22f5a027c4a703760c3c25782df215a03246f1913f00fa02b459f84d101ce013c09541b982de06e485689de837305bc0268155054a11fc16f819703724a7c3658e5704aa173400884ea837342b44db4197a1a227da0aac08921a22e02026c16f009a42b458b404d82de07140cb804d02aa05d45f1404d82de01340dc419782de07140dc803506060b7c89f8c0721a205d40cb8b44838b42b450141b9811243445c6416f82de093404481b920b21d5436a81c5250a2bc20e2c1b920b21d3c300816f049a0224152830b185648420dccb1102de093404489fd17ba06ec616825a82ab093404482a5061600d40cb84a703762f545f480bd07de42440aa869b09321b220cbc1bb049a09d4214825a82df038c82c87550daa05bc9428b2f02de0a9482c87510d661d3c32a85d3061e11fc01a900b2546039c027849f02a6059c36b82cf05ba0b840dc8055027e02ac0568aa3132612940e2416fa0b21d5436a874f0caa0c3c15e803501124a8c073816701be2b744e18b67024318dc2b48b7c81c72e1c02680e301762cb2071d1bb176d013601a82bd009a2d1456a84a5166e26f493382df2279013615e80352546039c0b380df009a2c4206fc29918d101364fe8bdd180211d460b4035809a00d2058c9d1174606ec18984ad085a116c276806184ea073a026d0af01c605a406f80610162145c00980230126013201ac47f006a02242b5808702de04841bb8cad168e065c5de8bbb02222e620cbc377054a065c5f18af313be2f840dd86c6832f0ddc16f91511821048620d812082df00d407a808904b205bc0cb84a713a1065e2568bb71746116c2658bb482df0bbc246848f094e065c4f284f102de268a0cbc30b054a0b7c0cb84191d7649d44d742ef895a0bbc27a8af915ee2bb422d84ca89eb13d422d8bc489eb08e45ee832b18621e32177c30b095a0b7c177876d08b62bf40888afe85df0c2c256827508320bbc22d8bf685df073c4fe4259806a2c9c01a808905de129c4de89b304b21062177c035011213d4597408788fe025c19e840105de15b404344f5a4ce0b7c27a845b136a378c27780ad024e2cea27ad267095a1db201ad00b25460eb424e816702c600d215fc1a515b901f6184860103761c5438b87211cae195436a8eaf038638cc18f82bf00f913c64f29059139913be82c8e532509106616f841889db2e5c5eb82d9234d0c6e93389fd09ce13ac3aa86d506360bac16f899089d7086c4da44e7832e0962272d05917ad138e04188cc89bb453472e834289af0c7c31b84e6899b0fd44f342318432452c11844c3a3f218dc43544bf9cb645345cb44b785162ed225acb1522862c0a133d1431601076e2b484750caa29d438b929881bb0a2c25a406f894e03ec183826703b601ba05cc0fb094e0c1c258828b0c6e45dc36586cd1cb6195426a81cb0386015c09a80b9015e052c06e864d0cad12d625783090915125e140831e8913473400190d6890f0a3c1448a7e890b0a3c144898c880f101c6468a1e82bf057c1e5407589620ff2027d2a302ce402c24f91bb01ce024c027807518d1120e1518c6888f3139444f446f9272231c2b4890488ab239422d88de887b262c43690a1144d10ee8a68bb48873067c30f8948886f0f8c47e44358ce2195472589dc875b03841e080c1015507de25681f684af095c1d643cd88f646a21d8d1d30e2d0cd692983351c461ebc71f43a197e20fd46074377895e0e821aec475121d05de7218d55086238e20b9c36d1c75017e6618c61086a32c2012c0e7236605dc0b9802500be3e8a0e3c1c712a10cc61d8895a8653251c145890a864b13c427785ee85ff0c9442542fb92ea262c4c4831303ad0b961fa8da685c7020c4ae42d790b24aa443f42cd8ab2121404b92550bfa0d740da42c5a2ee0ccc18f813f0f661b2c04b8e5b1db206d2038c3fb00e10aee041894a857329a415bc3f514ad0abe157827f04ea2892157ca5504f22872143d2af10cd07ae0f590ca84f70a2c13bc13f22ed099e2588e5b058a13540e58de30cca0574016800284b3267414589ba84af1c1485842459266007c5be408981122d9a11fc8a117b62bc41fd8e4c84770fd45e2423588f2257a10fc8d12156244a0ebc27903ad086e3d189fa838f416449b4089963e02240e38fb701a245e489285cd16b6096454941e18c3e2e3a0e3c1c7011242b405d8b8717022a4c0f08b5a8113022410d819f125646744628305120609d419891408437017404441d7895e15dc398408993860224013892c8113022430f861d0ad62e4a044c1d7170e15ac0444207887a27b20fac4af13f9065e13a84f8831712b44b14089895e04441828b0f12ce09d41a181f522ee073c36784610316065c3308089167107d625384af20f2454430581971bd5079e15082331b1107961fd89fa83c309ec172841883af07940eb88890c3e0c1443d83430d96395c3d1889310aa0ca402e888c83af079458f830503ae270c30f84a703c245fc2568ae3213a003a0f2c88f03ca2c7a0d2c4a70c3a06920f2c1e50c3a2e140358b8683cb270c2538e5115b9078630f84a72479075e1fd861f0ce9073e253848a838f18745c3419b860e37720a0c1410ce1)) (q (ReplayFast.packedGroup 6 0x2c60588160819b002c0aa40b1801603c406e80b104de0c240058a6a8163129c1459177027e021c72f81f7014f0adc31a402d84de262a002c0b1000a0334053802d094e12944f9402d860e12c406784cf06921c5c39086550daa00b2053c35f060e12c406780a7039e11d413f829114ed0336005812b026603340978a25074e4894531412f801604bc50f8a1707de0c141a6412f801604cc0668475075608a42454005816204bc00284a7094a27cc4e080a5040e134a002c12f060e12c426787170e42195436a8005019e4314016c02d02422b82067c0cf02dd001609784b1099e1c8436a87170caa0c1c8518153214a06142638637000a00241f780cf06661db472581c304e20b74158813f015a03bc20881359ac23f6c096412f8016053409980cd025e289453181db0ad219543668717250a44c4524817114dd04ce25384a5130104be005814d025e287c1f784d30e2e1c8432a86d5250a286c09983cf07c104ce184907f141104be066847500162972066c00b029a04bc06640a78962061485283b7099e015c38b87210caa1b547f88009019e3bac72581c304fe05240a180a70f8a07aa058c0b1026604d425389fa826b04cc2538135134d029618387210daa41fc05241358266129c4e1816509a6021c2664133860e12c41e284cf000a05ac067876d005b0bac542847f030d001625884cf0e421b5438b8655060e428c85281851fe20024067907f1dd6392c0e18149014e432c32387b10009002602b84570f92392c0e1802d026a052c0538008816304cc00580b101bf021c52c40b1801602c404382b68163002c26987210daa037c26987170caa04cc00580b1131229647258195838604fc056812988fa04a2099c00b02660fd453441338016134c39086d50266037e253897912ea262406f8453131504ce26987210daa02c40058a3f144a485c50940b1816203760058a208163134c39086d500160a2c87480b1242e09bc50a40b180160374058412592fa287452a8a4d210e28a2064ce5b1cae04948e640af819218042538307096206f41a1827502661b2c8bb81c31cb6395c0ee8149028602bc26a81cb0c1210cc06c81ff1e9d03260de80c900df4a1403786ca830f129c18384b1037a073c1a490a3099e0b740a987150e2e19540e081c3027e0ab4158823d036a1af47ed8c2e82bf0b7c0af4177a42e26520b7c9c9138213644cf416b860e1c8436a831f01db03b40b4c28b030d059e08889fc82cb1c8436a92170149058e90b8a0e82c3002c078815594d2297423a8a20829b28fc50c8a3708ea25e2097c00b1312260406f835682570abc1f940f18016260a076cae1052229e2045c0970115037e00589750e421b54942834312f60f3c4bb40dd8e421b541a18085163d033e18384b1099e1db439082eb0daa0292066c975131603744c440b1947e286406e8a40814b0c1c26b898c813f02b40e1405385ee08040b2801280570d04215400b80560134005403587262f32015c035001611fc01584c7225e105410c812f001e033c8928ea50082014c28a874102ee068c6f7402b80ba002e0058035001e00ac26381751cbe105410c814f029a033415082331c2900ae0058035001e11fc260816b083611447808161077e1112005c0df013e002c07683f11601002e01a80df0196029401580b1014a027c01a80df001603c42b486631cae41642108503112903c601a88aa8163027c01a80df0329029606f809f04be04aa04fc15501e2037c00584ad006a027c253803508fe058c05880a521d20a3c53e4163894e21f4085828c813f129c4428b09013e13420aac0f101be26944d784a5006a214c4d1848521d103c625680f12152129c0dd80df006a055426887170e42195436a84790ad2392c0e180e3115d055685484a7111a02f4853839a81e300d406f800b01e204ac23f84ad00221734221815502c6276c4e684a5224d058e2778253035505564fa89e513ae12940e8412b806a2162078c855138226fc0d689ca81db00d443f40e38c020c248748f8d01d9037e2b5800a81630294577400b801600d4280405b87f6129c1394055894e0c241458033a2ee18d409f8230801b01544e8400b801a00cc25680350016015644a8bb500da2b92006c03313a2002e0b48035098e11fc17b800b001a079a019c0350066079a01cd0a703810036078814d0365002e23f800d0016053c1a2805b00aa105c01c8d62806711fc15e842d00fa02c401980f1029a02ee20f84268067058c8888033084e12740e940b180fa11fc05880f1029a06c2058c07d006a0af40b381630066120a03ec14f068a37ba01ac03500c33d44026404f860a0182026c06b019e15748774035809a037c026804f016201f401a80bb01c502c605890ad15cd038e027804d02aa02c44e9819702ea0c6a03ec0b1176d013e058804d15ca00d4026804f00fa02ec06fc0b1172d02ee05883090176037c9548ba681bf2c941f18a88817711fc058900b2546039c24e816701be109c09f84b722ed01f605889a100fa2732058d1bb017501f623f830900fa022405d89b1139e09d40eb8bb50022173475787550daa02c475d82dd236101f68dd89d0809f013401a80e3049a02ec5d789d7173e4aa4575404d806a05bc026804f00fa42b4579407d895e0554187847f250a42b436586d31cae1be4304810b0969) (ReplayFast.packedGroup 6 0x392c0dd8ff1068608f458f82ad060218042b5826f16ad004e25880d1060e072c33886551c9604fc25390a508b2396c36590c505ba48bc91680e1094e19540e180ad1c9604fc1f38d63068a02ec0094035801a00d40058a21001628e40b186cd0caa15a452e40358ad600d2025d2170016283a01ac00d006a09bc00580b114d100d60058a21010a002c1fe8a39094e00d436686d30caa1be472581c309a204fc0568a6902520ada01ad217049229a2006c00301e2034425883070396396c36589a702ee270a002c4b102220c1c2539177063e05240a186cb0d9a01f48d640038016000c0028035001a001400580030096013c07d88ab05ae01440e6888880a312c4253821909a21c5438b87211cb6195436a84d51c9643140a9813f05ba479a027c0cb10ce101c674404b81e221644f689a705124a9a006c0050016000c006803582b20d3c4ee84a7005b134438b80158caa00d2006c003000a032c005800d002a03ec455887f017a33a200ac4a707fa219c20381c30caa1c5c09184d0801b216412f89fd13da06b44d340058ad609bc0058003000a0d3c4ee8af117b601b445040058016000c002800d01f621fc07d84b1116e015445a400d894e06ec005828714720ff426887170e42195436a843d1c96070c07180dc800b260c4d38307037a21640f281f505121e1c22486cb0d9a1b4c2468e5b1cae077435486f909aa072c4e184d302a627ec4fe805701a61164757908d0b9a148c2198573001e0f1c1e1800d054a0b7c0ae85d1034e480472f4003800600540058005014a2f743008a4f037a0c5457889dd165e2f345b387f9072608e405e86630cd21af472d8e57018a1a6415382a921ae44ec846824301b2035c2918579034d005600a800380d6000a00ac00b000a000c263802d012e103423e801102ea463414b85670ac2131473e801500a100b605780050006002c1d4847f002205d42e6844303ee13ec05c84a7005a013c06084d107ce012c1f48d528097110c23f8011010e16ec025928705be2e82060c7150e42395c36a8eaf250a1102043c27122ee145c09f8d30809f021c027402d894e28e40168a6505a213bc22d8a42817327dc07889c324462742057c003014a0a647a240a58006387405240ab87d22bea052c003000a0a6423f801102f605d4192826b083a4152043cb7108b62e02027cb1f0962013c56e402da4ca29c45138a3314b6116c02740058ad6000e0018bdb010e001400180a50059021e0018bdb000a000c016826f010e129c258823b09a21c5c32a8e4b038604fc05684b10476134438a847f00a6496c05540a595e212c40338bcc81232bdc2b48bd280fb396c0de80638c020c540ee848880a7395c72d847f1cbe01f4213841f002602440298b9709ca45345f1405385ee05b40da402d80062772004c00b149d00160058a4f000700245878005005a000c00489fb00a609bc031405380a6018e5a592a917fd014e22c80a500c6014c066833d080203041e083e480a70294029406396a22e2c0578c1a80a7018c0298b8480c72c7c5a38b57044a01bc5954053815e305a004c003005a061402984a700c6002413780a789622b3c0888b1080c70014016800300a6129c1458ff106661b3432a81c3015a018c1f387b3012e0a740964063894e3fc43668655038602b4183828b22ee0ccc1fa83e708b20614053813f08b23ab4258826f02222fda029c9a709623fc436986f9228627b4258826f02ce26d2001c02d000a000c0298063161e02e45c280df01da0c1c25882df079644fc0a982f31809037e22c8b85049a033c18382df00de44fc60540b981723a8c06f80ed879e2ed206fc0b91d461164067cbb5060e0bdc162828315720cbc56540b9860e2df4076922480a7018c001802d000a09bc04380a5170a116425383ad049a0c1c03e8c1700de014c1128e5f027e392c8bb866304e20462029c3a100a62eea052c08708b62fd2031c9fb000700b40c28063014a129c00180098012129c18384b1098e099c38a87170e42396c32a86d509aa392c0e190c5063e054c09f82b1015a0b7413880ef08221ecc09a400989622b6c1f79143245a1c5438b87211cb6195436a800909a9000e253824d060e12c407b818501720a2c23a8ff122ee1b2c36681490286396c32a84d50396070c4088002814b12c406789a5133e02948a140cf89623fc436986f9228627b2031c02d000a033c031405380a6173414640cf849a0eb4137818508b2029c0678b1115ba2c2c03780cd044a2b92067c45b010e2bea053c4a7060e12c407b80b905163fc419991770d961b341f383f5027e05240a18e5b0caa13540e581c3015a000c756880880c7269c002802d00c6270c05389f6819b025c19e840108d60ed41a98022814f3fc436686a90516021c05384cd0891029e0438e5f044a04fc4e882a505be424c3c440639fe21b2c72d84d51cae116c2198eaf04de021c4f5402d800a002c031812b005a28944c483a7244a45dc531813f019e397c537402d805a0334005814d026625d44c0897707de0bec0828493092a12b412d898502e225ea016c02d0016029a058c3fd145a044453540a784de0ff4253826f010e0ea4053402d801625d44bb83430d96395c3d1802c80c7001400580b1147e26240aa80cf14de129c0318a75010e397c112813f0f862922067c45b01bd)))) (q (q (ReplayFast.packedGroup 6 0x2fba02cc0db04a22a3a006c00700d615ac221847f014a187421680590ab2025c1dd800d1e66169c0458abb150e00dc5474059800e01ac2b58567088611fc00880a50ac218742169055093a128420e8059040a463c2a885bb23c207bc138829905ba499c18c86cd0caa392c09f8def068e024c27084c908b635845ba8aff03c62aca052c61d13f9001e05c806b085a15ac23f8443014a10342ac809724aa001c799808b014e169c4c98aad154629ec5488a8b153606ec300866a814b11fc00885610ace110c2b5806b085a415424e84a1083a0164102918f0aa2001c05280c10b6e09a406d8251151503061cc8da6817315ac05c40bb82b6045200fc8e9003e298a05cc1d51291022e14c8097081a46341ef8f57011502ae001806f1259020e00188cc80df01bc02e804a80df012c001808312a2234c055845908b601bc4ac40ab800644c439086d5122a485c47f40838096000c041845908b602ac037894481570c24033804b000623340558953121a02be13d914a8157012c0018957122623f48a5828304ed020e00189490612019c25680030106233425381cf20f209c42514083895a020c89887150212247a041c8d10222230a037c127067a452c06181390845019e2b5804a80af000c4a440558006247a025c00300a22524033800300a2015449584a5009624cc26c89028097012c0e6805680ab012c033800300ae01440e6806f12be0ca4029805100aa1122037c0570006012c0e6805100aa129403380570006012c0e684b100a2134439086d5218a0bac4768ff111f9012e001801900a2258c001806700de01444ad8051009612c40288339017501be001805700ce01440c1806f163e240c26e892680df000c0338057030612c4028806f02be24e2037c0670962057c02b80510006060c48c89052552231a02bc057000601444b44057800601444a4800300a2256c02b84a500ce000c00c805100de25b426c890e80df000c033805100aa460425284b109a21c5406483d305ba413c49d4057815e019c001801900a2015c462892f2302249c197890280af019c12680030032014402b88cf00de24f4197890e80af0a6403383150006460425280510106015c281893a810708bc06880b880cf000c02888e30006014405580c500ce24a44628933125611d44814067800601440418947010e253c46484ad00ce241a041c0030032014406088cf12da0d7404140c180a2000c06780cd12be0ca40738fa502a6000c0288055095a014c02884d10e2e195406040cd80060334256805101a6450c03387210daa4a148ce890481a7014411a86550d9a4a148ce8940819f000c066805112b612b40018051019e450c4b98913061210da067c7170e42195436a82350ad224541848cd311d90336256805300a2232c46088d105160fbc31a90e90606234c8ce88c6818b02ac0288003018a251c483891b129e421c46440c580060064028804b018a24844b682210105031600180510096014c25680bb06960c1402a86348183467489285cd19ea11ba05dc051123a249403389008097014c00c88cb119e230c46884ad07de012a055c0ab053202ba055c00300a202bc496912f000601444a480e70006014427180ab01762584277817b127102ee0288969121a0c2401e88f881730064028818b00a6134438b87210caa1b54942817b08dd02be0018051015e02e402888cd00a61b3432a8331038502e64a4805106a102c600188e2815f014448f40ab803201444b140a784162cdc1858b9e814b2f1422d8bd6810f006415d408380320b8a03ec4590279015e00f840880ab3b340234053809e0d52013c185004d01460c28082803f0f1400f404f830a067a025c61f020900b630f923c805709740e0402388b60b92009c86100da25da006c1ed20a200aa005c4b10762133a004c23b17b5000e001806b0011000e005800d0026293c00180d117ba435c00ac0150ce1004e2b580098026129c006800b069e00241c4802c801309bc009800d0006034400484a7047d00260068bdb0012004c253800d00060344011823b17ba435c33884350caa0652011c009001a002c1a78013094e000c068822f09a20c541888715166e0384072802300a500260068008806b02148ab401393ba0036025800d006a12c400180d1060e072c72d86cb218a03ec009887b05d621ba025c0350016004c00684a70962000c06883070396396c36590c50ce2195472581c3063e06ec141823d048233bc43882ad0c5607b4610403580162884009800d094e002c01a86cd0caa428443340358016004c006800301a2012c2538863016642848fc828922c6043433482fd0d32090c1138a0a80270034253800301a200d42588307245a072c3388e5b0caa1b2c72590c5027e0b74009804f00a201541f382cd01562c0202ac4b1060e072c3388e5b0d96014438a8267161d014632a85691fe20d0c58f8b43250a110c592404f8962034418381cb1cb61c5436586770ce2129c8528459009e099c5878add09620c1c0e58e5b0d96431417584a7214a11640e68a87021641aa027c307063e431425386550386392c0dd8569047a013c5bb9285055a0c0430081cd08862eba027cff1060e04849428bb5079e033a009c4b101a20c1c0e586711cb61b2c33b8013009e15ac009826f014e2c3a027c4a70caa070c183831f218a) (q (ReplayFast.packedGroup 6 0x195401540a5894e001c1ce84b1000602944a4401d814e001c001800d003a06245ee40a78026029c05cc00700cd029e0118083000e003410d89c30eaa1b5427489dc8107001c04140a58222259a042c00d182101760038003003b00344b44015801a2f72009c013145a005400980b1062600744c184a7000e293c8bf8a20803b001c93588511076218c8fd8864802b00b4009c0070006004c2b58051019633a405a88cb109203ec4a34013802a29a402e84af003a005400382610026285a038c4e91451017600a802d801a29aa00ec00d24c600544358861000e21b483e87550daa0c4c42f84c310c9005600a8b4b002a007425389b4803b017400e84b1062a00540168b2e80bb005401ac00d1699005600e80eb0cee1d4c01a8007058e02c48468b8512ce00541954035806a003460b4035803a001c03884a7004700344fe401d9112007445a800d0aee03d443f8279053e360a00ec8b7001b0074006802300690036003800d00ce00d2006c00d039a00d2006c01d163e001c0798d0f001a28e201ac035000e029402e4035803a022401a8a38809b000c4964035806a01340038189003a270a026c00700060074496403596ce0076003801d00a215ac003801d00a2021401a801d000e129c02691fb03120c14132919d1459013600e8035000e1f4484e8bd6806b001c00e8051010a277400384e7053a362200ec01d000e02c401a8067003500d60268007006a0296042804a806b01340588007098e4ac401a404d800e007402680ab0162029a026c0b11eea0076003804d00ce0072026c01d00ae02c40268113210a003c05280588163001c001401d800e0174001804b00ae0214471801d014f42744b1401d895a001c0af8003119a00740038003119a012c05383e707ea254c49d8dc11d3a0cf429a926c814f129c0038003089202fc1458900814b12b4003815f118e03ec421405d800e017404281e680bb131c02e4057800e015a04ac00713ee129c905828b1615024e1c8884d0512244a048c00700062352045c0070006241c85588c880bb001c27f404d800e013202cc0070161013617f8094801b03544474007800e0034196804d000f01ac0038b870c3a2d9a011d12f0111001e00386190c3e00345ee400780461874003804d801a0b22011c007001a305a003c00d000e008c02080588047001c00680230c3a15ac013896111a600f447f40238172001e0068007009a2bc2003c00d0ad6022c011800702ea110c007837700ba18744ee80b3216219a434c8467154901765ee89fd051242c412b92970caa116c17e86cd226a017416e91b11749022e003838c80c302cc676405d85be471a02cc9070c3a2452026c61d162101062b58026806305d40074023800e0bd4006c06b000e131c02680850196086420a8059001a187c66e8e89063a02cc583400d80d601340038085213a003c02c84c7082a086406592a119ba017421c83cf08fe00c401182a322da175c8908f3b001a010202ece8917a5016600382d2809b013402e805900d6187c074800701e60a841318d0a80bb001c03582cb00b301ac02c804d000e03cc12382a10466342a02cc00711410056176827c80230bac1478318800f004400a80070659013e8de8bca802300541648007a13a001c00a820f0021005600a804f0c3a2e1c0ba80150ad6013c30e8007180e2c5c5018ac5007b0a0c01e81e305fa0aaa027c1750021007e3668655217a27f200ac1cd000e005484e8b80802b001c030856b030642745eb81df13ee2d1c5fd8b0b026e2ec2008cbd7000f0044003861f0585001e003801107aa2f6a008c0110c3e00545b34011802a0044003801f009e3d4421f8a3f010a0242027c0850489007e00a80071391005600a8011003e021421c401f802a00440038085009e259a00ac0111ea2007c30f8085079e293c5cb80152299007e0088f51003e001c1e7847f14d200c42e68bb5229a488c02c4031810a0f6c308401f803e187c4ee401f800e27ea008c01f0c3e18645ee8011003e187c4ee804d165e25245b384a71f5e293a00fc011000e022c30e8093094e00745ab832103c20c140c98464803b00748ce8b85074e129c00f8925238628c200fc4a7003e3ebc4b3401f874e23a40958102803b017400e84a7124a2cac0528b1e803b00744998a3f16c22b84173827503350076216817d1d4a129c256801f0ada1594018801d0c2214d42958d3d0bee11ec05d8faf014d02ee47482b91bfd007e027801f014f25041a582d480bb02241d2805d009e24944a0834b122620d44af40a588ba02ea049c9bb140e2724468830505da139c0d7819b0d962624357919d224a2ed42e6927e8117004400384ad129e2db44f1845d009e129c6ff80bb173a15b42b28009005211ec76a83168023022c003832d002102465be8b6107922b82045c43f0022187c003826f08fe01347168e9d0c2a184424e85cd084e04fc0458e4b0cc6195472d86cd08762924518820d1425022e5da898924462722008c0110c322f7421f800713ba129c026826f08fe04947168e9d0c2a1274213813f038212fc33140598ce2195413780908023001c5ed400d867e3e0a003c0070c3a01ac2b5804f12d2159c2b580070c3a01ac216847f08860044052800d081a16a42d985b720aa478420e82dd040a07bc134926700b2116c57f8ab3249e) (ReplayFast.packedGroup 6 0x5fa015c0b1000e117427788c710860694482401f80320074257800b000e00cc25380b10056003c0438175237a007c2308aed179201b444e402b800e117449b884500560c3c2e9856b056a391a019c0b10047232422e8022803300740058013000e0064253803301ee000c025803f061247ec2b58015008240d40028966802b129c003830923f6012c001842d0156005422a88e9015e024200ac4a7000e0c248fd80c9006a0052002c4a7000e0c248fd800511c501062538007061247ec0018962800b0d6c002403f800e00cc0258019094e0074257800b0ad6015c3e890bd08c2195438b84d1007e46f4004403f978e2bcc5f08147154e02b40ab40358cc6027a019c019094e00740058459000e02c401a830923f6124418484a7095e001c0498032806b02c400c801d095e002c22c8007007e003c01a8086807f117422d801f0a06251200fc007108a241c036894e803300740058013000e0064001804b003e15ac01188cd08c2088c17686cb00a600fc81a91bd12fd00fe0038003119a025450040238046277a00cc00b08b2007c058800f003200d62f3841b046d008e00c88c908c2015200fc00b08ba020a00ec00b001a001c01180030096007c00e84a7006a010485e84610caa00fc36682ed23f64a14140856b08c62baa020c01d094e00340038951128625bc94280a30d990076006801d11a5007e003804b0026007c253803500ba42f423086550d9a00fc0c8920b0ad6010481a80848083001c1b0403f801a2f2c8de8be2806b001c0258003001a117403380ab08b6254448a897311d6256418380ae8047002c0068023003e00fc85e86550d9a00d45ee403f8016008c00f84a7001a001c0588951109e07ec8b189148047002c0068007003e01740c280270fa2118400790b5004646f41fb4023801a009c0038189009d007e00680b111a6009c00ec45d08c2280c8de89ea8017002c253801d095e001c26787170caa070409f90bd0e421b5438a8e570082007c001802320b24a1472f894a8047001c02584af094e133c39086d5000624dc48283090c6e15ac4a0400b803e0104005801d00b2001c025801313a200fc4fb8983004a106c1a2846d08450076003801f0026003401184a7003a42f432a8717099e12ac8058074803b007c00580070006004c00688eb00de43444b7400b803e03dc00e8051096206f4009824d000e129c00584cf0292050c38a871700c646b2028c041003a020c4ee82230d96396c70089d0803b010425880070006003401184a70016133c09f81450e2a250c72d914d003901060038013049a007c07b8041095e01440dd84a7099e1c5438b8655038607040a4814300c642f439086d5009615ac0038003002601c403790351296243c229896c80e3001c46e809108a623a2031ce5b00c501660038003002622f403790d1119d014e72b8eaf0b9a3b540098007009612bc2b283cb02a60b6c10181fc80a3020c003801f0096010425780670a2e277411182ed22a21b2c3698e570df2159475784d30b9a3b544fd84cd132a165c4d3847b03e6078c6eb40418046129c003801f0026003402890bd028a19540058717099e010481a8a6a80a3014400f80230026001c2538003001a25bc81a80ff11d5014600f8023000e000c00680670fa244c44b9891501561c8447586d51fe22542020c00d06ed007e0588041095e001c00f84a7099e1c5c32a90bd038602d402890ab0116242c02d856b043d014625384af000e133c38b86550382070c85e87210daa1be40dd8601107e211418483d1063e0ab411e8300803f02c402080510ad601040588059095e001c4ee8309003e1c8436a822323f22302028c00700a2014c03888c880b349ac03888568083008c02c80b1094e0034003804103f602248b18915049e2baa044c4a7001a001c427824f1135016601180b1094e003400380410112003c85a80a501f60162052c00d000e213c0c4886c8113003400384ad0fa2213c855891480ef0bb41cf4071800e0f4c176833680b323ac51382ed22c50106006800713ca229c57c90ab001a126a01ac007232e003400381d9113500ae0068007038e00ac4a3402d91ba460449b402b9d4201da00ac00700ce012c001845908b600540938956802b0c54003804b0006116422d80c9024e24243658636802700540098089005a00d411186cd0caa42f400686cb1cae01042754015802a00aa01ac015165d00b600a8034803f001c26784d3094e079200ac00d003e009c2b58015003e12bc0098089005a277408889fa80ab46f44ec402d8626001c25390bd23f6198c1958dc8803f00541898007003e02c44a488cd094e45fc486401f802a015c058801f095e04442b58966803f001c025884910722114954883e802b003401680130112001c00a801f09e500b60098089001a001c05888d3094e2544182891522fe09d4427917700de04fc00ece5f12dd004e0068007000600740098b1f11ae25dc85e86550d9a01c2009c02d095e007400380130096015451a81110ad628fa02ac055003a00340038a4f09d21b3471e898280ab007402c402d805a007600e800700aa02940c48b2e814b00744da4055803a00ae0038054803b004c053801d017200ac003818916ce001c0c490bd0cc6395c8478bda8057029400384a70006012c4b18967015211341fa874f12a6))) (q (q (ReplayFast.packedGroup 6 0x20400c405d87da006202dc3f9003101661c1801880af117c00c405586e60062029c371003101461b78018809f0db400c404d86d20062025c3670031010e1b2801880830d8c00c403f870e006201ec381003100e62348008806f0dd400c4009805a001c0068008806b3bfc20d8326806701fc00c4031888e112c1ec4025804a0ef400c402f87d60062014c593004f002401840138776004c00c4023866a006200fc0c72405006600d8018801b00742c9800d0036001200ec593001a3b9c002400d803e00b42b585670ac200a40c1801d0b26032c003800d0002338c6748605015e00fc025805b009a1d5c01b81e8803b008c016856b0b56001c065800d0039008e2d4909e803b001c00e8cd8803f11dc248401b88ee3b84939928d09bd002e04c80a100d20eca002c035001600142b58002800b00c401a801b01ee001401780c1003a007c065800d004633b47ed904d239630ea011c077010601f48c489a6800b008c036800500a1008e13880f70536073400f80c1001a008c0028095017e092a011c07700fa269c05f9186803f02440028092803715ac01a400d81ee00e2005c035001600b4006809f005a015405c802d0116061400d8041016a0c0c0ba800f02b6174c016809b095215ac058400d803e002c01a8023001a015c04980ab05ce0c0c8a0856b0121003601a8023001a029c05680830166041c05f912f0175003601a8023005a00344d3856b05da0614065805905f2336a006c02305da010c0064023815201dc02e80890166008c062401f801600d400f8027007a0a9402780a300ee017489781bb01660514019804c809f0a24006403d81120a24049402781520a24041401d804e007201cc3d7016e01f2018c02d000d002e016800b006a01ac01c800d00620134044805d2332051405991f080630b9c144819b00610036006809280730c340de80b500820214045803900aa18048cc82a5008605140a04033861e03143008791037d004e06480cf019a034c658400580260014038808900ae15a492782850cd20bf41838309060a1a6415580a5010e2c7c10a912f01850016009800500660a2401e9141009e0c1c184830500ce014c897806e80270f1407b80c10196004c05e805d088603dc03182a30a2e018205ec01305d600ba05bc059016202f402a4059816e02cc02c40d581aa314468a82111a25035606a8c4b0426312206ac22b02f1034e067836b197d03466b08df3243a322a067c0c9019a0e041b48cb2819b0e141c18172819304c471a838706e238da03acdaf18ee063c6a14021833234fa006c9a70042003403a8a2508ee41ec58e831508d22c548e184a9160e137c1ee927280eb3b9c23b905f09be127420190548043003425e802108b2136a010c02108ee0032010c11f00ea008401680848043269c07b856b00fa032c01040c5828a1d2c0624017802e4762062c2a5028a47f2027c009005a013a023cdad08623682001c003008d030e0018ac68183000c2e540bf800647da05dc00322c102e60018896816b000c45140b1800622b2057c0030c4102b600189d48157000c5af40a980062e6a053c003148d02960018a3c8147000c529409f800621a204ac00317a1024e0018ade8123000c5bd408b80062242044c00316d5021e0018b90810b000c440408380062ba203ec003160901de0018af480eb000c58c407180062a5a037c003151901b60018a8280cf000c508406380062aa202ec00313c1016e0018a0480b3000c4f840578006271a02ac00310b5014e0018ac880a3000c55b404f800621da026c00317cd012e0018c088083000c45c403f80062c6a01cc0031146225c16f8890806b000c6094033800627e2017c003157900b6001802e80570a0c90c4027800645ba012c11b00fa009419d83791c5d00961c28e288047000c57a921f16d5007e0019168803b000c57a91c1114500660018bf2802b0a24125401380062e0a006c0031619002e0018bb28013000c1494007800622ca002cbd90007003405c800d0026006407380070006001400a800909022e2a004c005002a001c0068ae10032002c0048b6d061212bc0118169039d0056004800b000a007400a800716ce0c24145813b22ed005600a8005003e11745c0401f801600242578007003a129c00284cf0e421b542298b66803b001456e4019800a005451c800b000e00140c48b66802b0014003804c801b0034004800500320afc0028b66801b003400280b1118a009c2b5800b000a0054058801f003200742578007034a01b45b6401f801a24d4013846108ba2dd48de8b8c802b002c0028007002a12bc00c90ab003b2b6402d8ae0803300144474015894e0034003889317260fec10b8ae2801700144e14009801a2e1c002c00b08b2004c003801d0032007c07b800300960024184856b002a00ac25391fb0082397c20d813f0846199402482df004a00144a0402b8016007400c801f00120054003804b0006233423089f7237a279a00ac007009615ac001845d09de00544634023800e11740554009800e007c025800300320074257800b0046129c2b5802b005a397c8de813f001200e2016c4a7000e000c4a58b9915e60ba4553402b800e000c22e80ab0059007e00c801d0016001c00f8309016200ac0078033094e47ec72f8175027e024c8bb40338032007c058800700ee) (ReplayFast.packedGroup 6 0x35ec21183a3067e0d042f98029084e020c017800d0006025400f81511d7a023403a8595116a0a8c623401d80f612747744003800601ec03c8083003a008c04d8048804701e41ee8002803b000403d809f04da49bc2fe4019800217fa002c0a300030064002800100f6007200cc01b006100160028039010e0be2002c01b00320034000800508260f74013401980720004011801b001e003403d8025209200648f99067000e016c43a86db00a5008e01c8fa88033006c20980188003003435c801b0be601ec01c800f1af6008c00d85f300f6026c01e800d00f2104c0408007016200d4007926f000200fc01b400180f601f4019805700024434660403f806623e201ec00d003601ec052801b000e21d2018c0050141004e048926e800f01ec056856b00f600fc01e80310036004c79f8045116a0acc4258043000e2284039829106461b3c3308035001e015c0ce805e808700f42b5807b0036004c022803f0566212c0408cc100ae010a022c03d00fa018403d801b007e00e4038401380f600c4009803f807a01e400d8083014100f602380790062020c03d83dd0091008e0d180ae8027004c1ee80228063014400d803f007a00c491c8026807f00f40188e8100f6006c01c8fa920ce41240078059190201142198063007e32aa01ec03924dd00c6018926f013e0152018c01b07ba01ec02e8e812052034436d8c81006202448f99067009e00f445840318062412202ac055011d017600d811c80ab01ec0544051810601e2023c0af005706840154045990202142198cc71bf608446ed4041808200ac006807b036e06c4028804700d2011401c800f00aa17cc0478d7a80ab169c3a6802880a302d402a8039005601ec0db82f7001a003c02e805100fd017603d85a71e66357c6bd8029045613dc63d859518ed015603d802b0362053c0f6405180f60e5403b404780f602aa020c0b500822a9430d8ac080830104021c039001d0106015804100f606da020c2dd05ee28345078e45153d00be6d98da50862351a015c01b008601ec006800500fe003c01591e1075e3cfa015c0670bf9007602880928013006c0208047005600741cb805d0012003a00ecd8d003a00ba020c0ad0057061400d80a1008d009e03d8054800f006c00380a4803300940328012800f01fc00d82a30082006c050802b07ba001c2ce8018800f006c2b888b50066009c79f80b1000218145658be9051e0bc464c80071921009e0138c9a8083006c0508595003622d41ee80b7004e006600c9107008101666408099007e021201ec05900d600f42198c6280a701b41168d1d017210cc07c8c5e809f034403780d4809b013c0268cf700a630fa026c059009a30f2027ccfd19f2013c620406f81fa0404037402f805e0f9c051407380e621d204ccc6118ba018c63140358132027c01a409b80360282035c03d00b2331a033cfa71af50156035805500ce00fc6cb409398ea36b40298da080f301ec03f405580aa01aa00cc0931c12385c00c8c9a80ab36b400c8d9880a3014401f80551b3d0196048811680b7016c43a40438176027c04d80430122106c032803b084a01e404e40bb813e026c021809100ca1baa05ccd1f007e313a02dc05b157d02de00d82a2801349e400440b5a0c60022058c60f001102be7708008815b087400440aba4e60022054d1370011029e82f8008814b41b400440a39dca002204fc4b90011026e2398008813311c400440978976002204ac4bd0011020e1ff80088087002404a9081012e07e4004840f1cea020c02140958012420404b84df0012103c71683588127024c70380671931024e01f8063192502467c9800880f711dc004407385e2228202ecd8f1a7610c46c5402f80ba00bc45540238772008a025c02100f5010603980910082380a024c04918e6367c0258d96812301cc0208019192901ee62c8d39008d01e60d0807a804301e4023818d004100be017805d1169022e1eb8b01016627b2044c4b30612395484140818a563c7202ec05b00ba2ffa024c0490032014c6ca40738102383a01acf3f006900b60398edf0301006e0168ce50035021e74080868037006c0164087a0ce412416d40859a92318c1088d4a8107143c716855a80a331cc0288c7080d731d40358c72810332640258e068083014c0208c9280ff137c004407d8012000c015800d0546101484f402b800600342b681ef11f201f4496800d00fe00ac489407f8816243203ec94f11ea241c205892880f7483c2e340778be635ea038c00f00ae31ca037cc41007a310a036ccfd187e00fc67f406b80c631ba013c027090e2a92024cc71008231ba01bccb5199a10bc6624027851e2a941428af0800f009c883852f0be601ac64b8c9d006e324c02486db0a5e001a035c52f00b200647098e050db601ac003c06d1f263bc4003406d80f630d409688b080d710b4219923b1a99012621684332476316a013c06d00a60104649806b21b201242d98ee1004d01b60358c950032380c1ee85b31c5a4412035c06b192e014c706406b809a016464a4007986a04b4003405f80ae017a023cc6d1b1e063c69d400b80160092021c0431b4236b40208d98800b00140d48ee08087010c02880631b29010e6cf80431b2d00a60238d40800b0bdc014800480330df400c40698a860062033c37f0031018e1bd801880c3)) (q (ReplayFast.packedGroup 4 0x1c0028001013e003c14a800905ee002c8be80888017025c04a800314d500260038295000a000c04a8097092e1b2c72b8a6b0036000c04f800f012a41645224007812a00340018a68800b000c006809514d202540018097000a186c53540058006025452740038036025c00188b70006025c5ee8b87060e27f458880b3002a2b02001c01b0006228400688b50c360014365923f052221d2002c01b0006000400688b5062a025425580088007006c0028007052a000c18a8001012a12ac91f86cb0013396c0e481530081001e00d8003000e022c0f84007800e2a92002c00d17b600344fd801b013e003c0019181062a0004006800517fe4aac88f82dd04122ed2002c00d021e2ed2001c01b013e0004006800f000627ec5ed8b8505822ed4002911f021e2ffa002c003001a2f6c5c283150caa1b340088abe8007000430d89dd15e202cc03d849d084e108c015800320aa00641ee80130db60132001cb6713ba12741e68bcd089e2a92000c0090006000403d849d000a0e2c21140038036005c004807b013e12740018fa91aae0e5c01d800a80070024001807b013e0254016807b0095005e004807b013e1274937838f0845002603c801d000601ec00f80210012356400d8003003a01ec00f80171a49007e00d8001093a01ec04f800f003a) (ReplayFast.packedGroup 0 0x14e006c001809510ce000c04a8a4f0036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25526 : (runProg 6 (evenMask 217) (s25526,get4 s25526 0) p25526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h62 h80 h84 h103 h106 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u126 (R u124 (R u106 Z2984 106) 124) 126)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u118 := (R (R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126) u128 128)
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s25526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4534 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,(R Z5179 u78 78),Z979,Z979⟩,⟨Z2069,(R (R Z5795 u39 39) u103 103),Z2069,Z2069⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7642 u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z160,(R Z4808 u86 86),Z160,Z160⟩,⟨Z1211,(R (R Z5321 u84 84) u86 86),Z1211,Z1211⟩,⟨(R u124 Z2285 124),Z6799,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3493⟩,⟨⟨Z360,(R Z4952 u86 86),Z360,Z360⟩,⟨(R (R u29 Z1483 29) u30 30),(R (R (R Z5473 u39 39) u86 86) u103 103),(R (R u29 Z1483 29) u30 30),(R (R u29 Z1483 29) u30 30)⟩,⟨(R u113 Z2521 113),Z7014,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3716⟩,⟨⟨Z563,(R Z5064 u78 78),Z563,Z563⟩,⟨Z1835,(R (R (R Z5626 u39 39) u90 90) u103 103),Z1835,Z1835⟩,⟨Z2820,(R (R Z7428 u16 16) u80 80),Z2820,Z2820⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4630 u39 39) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1000,(R (R (R Z5214 u39 39) u86 86) u103 103),Z1000,Z1000⟩,⟨(R u106 Z2177 106),(R (R Z6295 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3285 u60 60) u62 62),(R Z7711 u128 128),(R (R Z3285 u60 60) u62 62),(R (R Z3285 u60 60) u62 62)⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4851 u39 39) u96 96) u103 103),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1251 u86 86) u96 96),(R Z5358 u84 84),(R (R Z1251 u86 86) u96 96),(R (R Z1251 u86 86) u96 96)⟩,⟨(R u109 Z2322 109),Z6829,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3540⟩,⟨⟨Z391,Z4973,Z391,Z391⟩,⟨(R Z1631 u16 16),(R Z5516 u90 90),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2579 49),Z7150,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3764⟩,⟨⟨Z593,(R (R Z5090 u78 78) u86 86),Z593,Z593⟩,⟨Z1856,Z5663,Z1856,Z1856⟩,⟨Z2857,(R (R Z7455 u16 16) u80 80),Z2857,Z2857⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4737,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1107,(R Z5246 u90 90),Z1107,Z1107⟩,⟨Z2224,Z6724,Z2224,Z2224⟩,⟨Z3355,Z7797,Z3355,Z3355⟩⟩,⟨⟨Z277,(R (R Z4906 u78 78) u86 86),Z277,Z277⟩,⟨Z1365,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1365,Z1365⟩,⟨(R u109 Z2421 109),Z6865,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3593⟩,⟨⟨Z462,Z4998,Z462,Z462⟩,⟨(R u106 Z1753 106),Z5554,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2641,(R (R Z7301 u16 16) u80 80),Z2641,Z2641⟩,Z3854⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5118 u78 78) u90 90),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u109 Z1906 109),Z5704,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2933 113),(R (R (R (R Z7487 u16 16) u80 80) u122 122) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R (R Z4283 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4770,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,Z5280,Z1181,Z1181⟩,⟨Z2260,Z6772,Z2260,Z2260⟩,Z3434⟩,⟨⟨Z329,Z4928,Z329,Z329⟩,⟨Z1415,(R (R Z5439 u86 86) u90 90),Z1415,Z1415⟩,⟨(R u49 Z2490 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3639⟩,⟨⟨Z536,Z5028,Z536,Z536⟩,⟨Z1819,(R Z5594 u90 90),Z1819,Z1819⟩,⟨(R u126 (R u118 Z2762 118) 126),(R (R Z7403 u16 16) u80 80),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩,Z4002⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5143 u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u118 Z1966 118),(R Z5739 u96 96),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u124 Z3032 124),Z7567,(R u124 Z3032 124),(R u124 Z3032 124)⟩,(R (R Z4390 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4557 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z986 u84 84),(R (R Z5193 u84 84) u86 86),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2073,Z5810,Z2073,Z2073⟩,⟨Z3234,Z7646,Z3234,Z3234⟩⟩,⟨⟨Z164,(R (R Z4818 u39 39) u103 103),Z164,Z164⟩,⟨Z1215,(R Z5328 u84 84),Z1215,Z1215⟩,⟨(R u45 Z2298 45),Z6808,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3500⟩,⟨⟨Z369,(R Z4956 u86 86),Z369,Z369⟩,⟨(R u29 Z1557 29),(R Z5480 u86 86),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2530 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3729⟩,⟨⟨Z568,(R Z5069 u78 78),Z568,Z568⟩,⟨Z1841,(R Z5638 u90 90),Z1841,Z1841⟩,⟨(R Z2834 u103 103),(R (R (R Z7433 u16 16) u80 80) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩,(R (R Z4126 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4646 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,(R Z5224 u96 96),Z1004,Z1004⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z6343 u16 16) u80 80),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3321,Z7741,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4860 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1261 29),(R (R Z5368 u84 84) u96 96),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2338 45),Z6842,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3564⟩,⟨⟨(R Z400 u80 80),(R (R Z4980 u90 90) u96 96),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5527,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),(R (R Z7190 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3799⟩,⟨⟨Z605,(R (R Z5096 u78 78) u86 86),Z605,Z605⟩,⟨Z1860,Z5674,Z1860,Z1860⟩,⟨(R u118 Z2869 118),(R (R Z7466 u16 16) u80 80),(R u118 Z2869 118),(R u118 Z2869 118)⟩,(R (R Z4223 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4742,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1120 u30 30) u54 54),Z5254,(R (R Z1120 u30 30) u54 54),(R (R Z1120 u30 30) u54 54)⟩,⟨Z2232,Z6734,Z2232,Z2232⟩,⟨Z3373,(R Z7829 u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4910 u78 78) u96 96),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1376,(R Z5411 u84 84),Z1376,Z1376⟩,⟨Z2452,(R Z6880 u128 128),Z2452,Z2452⟩,Z3613⟩,⟨⟨Z476,(R (R (R Z5004 u39 39) u96 96) u103 103),Z476,Z476⟩,⟨Z1765,(R (R Z5561 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2651,Z7314,Z2651,Z2651⟩,Z3875⟩,⟨⟨(R Z747 u16 16),(R (R Z5123 u78 78) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1945 u54 54),(R Z5713 u96 96),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2970 u42 42) u60 60),Z7494,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩,(R (R Z4317 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4779,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1196 u85 85) u95 95),(R (R Z5288 u39 39) u103 103),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,⟨(R u106 Z2269 106),(R (R Z6780 u16 16) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3455⟩,⟨⟨Z340,Z4933,Z340,Z340⟩,⟨Z1421,(R Z5449 u86 86),Z1421,Z1421⟩,⟨(R u49 Z2497 49),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3645⟩,⟨⟨Z544,(R (R Z5035 u39 39) u103 103),Z544,Z544⟩,⟨Z1823,(R (R Z5602 u90 90) u96 96),Z1823,Z1823⟩,⟨(R u118 Z2772 118),(R (R (R Z7410 u16 16) u80 80) u128 128),(R u118 Z2772 118),(R u118 Z2772 118)⟩,(R (R Z4019 u39 39) u103 103)⟩,⟨⟨Z906,(R Z5151 u78 78),Z906,Z906⟩,⟨Z2041,(R Z5749 u96 96),Z2041,Z2041⟩,⟨Z3037,(R Z7577 u128 128),Z3037,Z3037⟩,(R (R (R Z4439 u39 39) u90 90) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4589 u39 39) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,(R Z5203 u84 84),Z992,Z992⟩,⟨(R Z2077 u103 103),(R (R Z5827 u39 39) u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z7659 u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z172,(R Z4833 u90 90),Z172,Z172⟩,⟨Z1219,(R (R (R Z5341 u84 84) u90 90) u96 96),Z1219,Z1219⟩,⟨(R u45 Z2303 45),Z6818,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3506⟩,⟨⟨(R Z378 u16 16),(R Z4961 u86 86),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u29 Z1567 29),(R (R (R Z5487 u39 39) u86 86) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),Z7082,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3741⟩,⟨⟨Z575,(R (R Z5076 u78 78) u84 84),Z575,Z575⟩,⟨Z1848,(R Z5646 u90 90),Z1848,Z1848⟩,⟨(R Z2839 u103 103),(R (R Z7442 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4154 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1008,Z5231,Z1008,Z1008⟩,⟨Z2198,Z6637,Z2198,Z2198⟩,⟨Z3327,(R Z7753 u128 128),Z3327,Z3327⟩⟩,⟨⟨Z257,(R (R Z4877 u39 39) u103 103),Z257,Z257⟩,⟨Z1321,(R Z5376 u84 84),Z1321,Z1321⟩,⟨(R u45 Z2386 45),Z6849,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3574⟩,⟨⟨(R Z404 u80 80),(R Z4986 u90 90),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5536 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3826⟩,⟨⟨(R Z613 u80 80),(R Z5103 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1864,(R (R Z5681 u39 39) u103 103),Z1864,Z1864⟩,⟨Z2876,(R (R Z7472 u16 16) u80 80),Z2876,Z2876⟩,(R (R Z4253 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4751 u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1155,(R Z5262 u96 96),Z1155,Z1155⟩,⟨Z2237,Z6742,Z2237,Z2237⟩,Z3393⟩,⟨⟨Z300,(R Z4917 u78 78),Z300,Z300⟩,⟨Z1394,(R Z5425 u86 86),Z1394,Z1394⟩,⟨(R Z2459 u16 16),Z6889,(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3617⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5011 u96 96),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1791 u39 39),Z5573,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u124 Z2659 124),(R Z7361 u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3883⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z5130 u39 39) u78 78) u103 103),(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,⟨(R Z1949 u54 54),(R Z5720 u96 96),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z3012,Z7506,Z3012,Z3012⟩,(R Z4334 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4786 u84 84) u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1201,Z5302,Z1201,Z1201⟩,⟨(R u124 Z2274 124),(R (R Z6784 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3462⟩,⟨⟨(R Z349 u103 103),(R (R Z4939 u84 84) u90 90),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1430,(R (R (R (R Z5456 u39 39) u86 86) u96 96) u103 103),Z1430,Z1430⟩,⟨(R u113 Z2508 113),Z6974,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3656⟩,⟨⟨Z548,Z5050,Z548,Z548⟩,⟨Z1827,(R (R (R Z5609 u39 39) u90 90) u103 103),Z1827,Z1827⟩,⟨Z2787,(R (R Z7416 u16 16) u80 80),Z2787,Z2787⟩,Z4047⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z5160 u78 78),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z2045,(R (R Z5762 u39 39) u103 103),Z2045,Z2045⟩,⟨(R u124 Z3086 124),(R Z7604 u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩,(R (R Z4482 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4601,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z996,(R (R Z5209 u86 86) u90 90),Z996,Z996⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨Z3272,(R Z7672 u128 128),Z3272,Z3272⟩⟩,⟨⟨(R Z188 u84 84),Z4845,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1237,(R (R Z5348 u84 84) u90 90),Z1237,Z1237⟩,⟨(R u45 Z2309 45),Z6822,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3531⟩,⟨⟨Z383,Z4967,Z383,Z383⟩,⟨(R (R Z1627 u16 16) u30 30),(R Z5499 u86 86),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u113 Z2558 113),Z7114,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3760⟩,⟨⟨Z585,(R (R Z5084 u78 78) u84 84),Z585,Z585⟩,⟨Z1852,(R Z5657 u96 96),Z1852,Z1852⟩,⟨Z2847,(R (R Z7447 u16 16) u80 80),Z2847,Z2847⟩,(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4733 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5239 u39 39) u90 90) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2211,Z6717,Z2211,Z2211⟩,⟨Z3337,(R Z7775 u128 128),Z3337,Z3337⟩⟩,⟨⟨Z264,Z4897,Z264,Z264⟩,⟨(R Z1328 u30 30),(R Z5386 u84 84),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 Z2409 109),Z6857,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3582⟩,⟨⟨(R u65 Z441 65),Z4993,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1735,(R (R Z5543 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2615 113),(R (R Z7295 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3847⟩,⟨⟨(R Z617 u80 80),(R Z5110 u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1868,Z5693,Z1868,Z1868⟩,⟨Z2885,(R (R (R Z7478 u16 16) u80 80) u128 128),Z2885,Z2885⟩,(R (R Z4270 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4760 u39 39) u78 78) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1169,Z5273,Z1169,Z1169⟩,⟨Z2242,(R (R Z6764 u16 16) u80 80),Z2242,Z2242⟩,Z3417⟩,⟨⟨Z317,(R Z4924 u90 90),Z317,Z317⟩,⟨(R Z1410 u89 89),(R (R (R Z5432 u86 86) u90 90) u96 96),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z6934 u16 16) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3632⟩,⟨⟨Z519,Z5020,Z519,Z519⟩,⟨(R Z1814 u103 103),(R Z5589 u90 90),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 Z2671 124),(R (R Z7398 u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5138 u78 78) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u118 Z1956 118),(R (R (R Z5727 u39 39) u96 96) u103 103),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u124 Z3028 124),(R Z7551 u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R Z4354 u86 86)⟩⟩,⟨⟨⟨Z141,(R Z4799 u86 86),Z141,Z141⟩,⟨Z1205,(R (R (R Z5314 u84 84) u86 86) u90 90),Z1205,Z1205⟩,⟨(R u106 Z2281 106),(R (R Z6791 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3467⟩,⟨⟨Z354,(R (R (R Z4944 u39 39) u84 84) u103 103),Z354,Z354⟩,⟨(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R Z5463 u86 86) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96),(R (R (R Z1460 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2514 113),Z7002,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3677⟩,⟨⟨Z557,(R (R Z5060 u78 78) u90 90),Z557,Z557⟩,⟨Z1831,(R Z5619 u90 90),Z1831,Z1831⟩,⟨Z2802,(R (R Z7423 u16 16) u80 80),Z2802,Z2802⟩,(R Z4070 u90 90)⟩,⟨⟨Z957,(R (R (R Z5167 u39 39) u78 78) u103 103),Z957,Z957⟩,⟨Z2049,Z5778,Z2049,Z2049⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),(R Z7617 u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩,(R (R (R Z4521 u39 39) u96 96) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4538 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,(R Z5182 u78 78),Z980,Z980⟩,⟨Z2070,Z5802,Z2070,Z2070⟩,⟨Z3211,Z7643,Z3211,Z3211⟩⟩,⟨⟨Z161,(R Z4809 u86 86),Z161,Z161⟩,⟨Z1212,(R (R Z5322 u84 84) u86 86),Z1212,Z1212⟩,⟨(R u124 Z2287 124),(R Z6805 u128 128),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3495⟩,⟨⟨Z363,(R (R Z4953 u86 86) u90 90),Z363,Z363⟩,⟨(R u29 Z1554 29),(R Z5475 u86 86),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2524 49),(R Z7015 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3719⟩,⟨⟨Z564,(R (R (R Z5065 u39 39) u78 78) u103 103),Z564,Z564⟩,⟨Z1836,(R (R (R Z5627 u39 39) u90 90) u103 103),Z1836,Z1836⟩,⟨Z2822,(R (R Z7430 u16 16) u80 80),Z2822,Z2822⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4631 u39 39) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1001,(R Z5217 u86 86),Z1001,Z1001⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z6303 u16 16) u80 80),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3317,Z7734,Z3317,Z3317⟩⟩,⟨⟨(R Z193 u84 84),(R Z4854 u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R (R Z1253 u84 84) u86 86) u96 96),(R (R Z5364 u84 84) u96 96),(R (R (R Z1253 u84 84) u86 86) u96 96),(R (R (R Z1253 u84 84) u86 86) u96 96)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z6839,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,Z3545⟩,⟨⟨Z392,Z4974,Z392,Z392⟩,⟨(R (R Z1632 u16 16) u30 30),(R Z5521 u96 96),(R (R Z1632 u16 16) u30 30),(R (R Z1632 u16 16) u30 30)⟩,⟨(R u49 Z2586 49),(R Z7157 u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3773⟩,⟨⟨Z594,(R (R (R Z5091 u78 78) u86 86) u96 96),Z594,Z594⟩,⟨Z1857,(R (R Z5664 u39 39) u103 103),Z1857,Z1857⟩,⟨Z2859,(R (R Z7459 u16 16) u80 80),Z2859,Z2859⟩,(R Z4210 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1116 u30 30),Z5248,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2225,Z6725,Z2225,Z2225⟩,⟨Z3357,(R Z7802 u128 128),Z3357,Z3357⟩⟩,⟨⟨Z286,(R Z4907 u78 78),Z286,Z286⟩,⟨Z1368,(R Z5403 u84 84),Z1368,Z1368⟩,⟨(R u109 Z2424 109),Z6867,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3594⟩,⟨⟨Z465,Z5001,Z465,Z465⟩,⟨(R u106 Z1755 106),Z5555,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2647,(R (R Z7303 u16 16) u80 80),Z2647,Z2647⟩,Z3861⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R (R Z5119 u39 39) u78 78) u90 90) u103 103),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1920 u103 103),(R Z5708 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2942 u89 89) u122 122) u125 125),(R (R (R Z7488 u16 16) u80 80) u128 128),(R (R (R Z2942 u89 89) u122 122) u125 125),(R (R (R Z2942 u89 89) u122 122) u125 125)⟩,(R Z4294 u84 84)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4771 u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1184,Z5281,Z1184,Z1184⟩,⟨(R (R Z2266 u42 42) u60 60),Z6773,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3451⟩,⟨⟨Z331,(R (R Z4929 u39 39) u103 103),Z331,Z331⟩,⟨Z1416,(R (R Z5442 u86 86) u90 90),Z1416,Z1416⟩,⟨(R u49 Z2492 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3641⟩,⟨⟨Z539,(R (R Z5030 u39 39) u103 103),Z539,Z539⟩,⟨Z1820,(R Z5597 u90 90),Z1820,Z1820⟩,⟨(R u118 Z2763 118),(R (R Z7404 u16 16) u80 80),(R u118 Z2763 118),(R u118 Z2763 118)⟩,(R Z4006 u96 96)⟩,⟨⟨Z894,(R (R Z5144 u78 78) u96 96),Z894,Z894⟩,⟨(R u118 Z1969 118),(R Z5742 u96 96),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u124 Z3033 124),Z7570,(R u124 Z3033 124),(R u124 Z3033 124)⟩,Z4406⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4559 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z988,(R (R Z5195 u84 84) u90 90),Z988,Z988⟩,⟨Z2074,Z5813,Z2074,Z2074⟩,⟨Z3235,(R Z7651 u128 128),Z3235,Z3235⟩⟩,⟨⟨Z165,Z4822,Z165,Z165⟩,⟨Z1216,(R (R Z5329 u84 84) u96 96),Z1216,Z1216⟩,⟨(R u45 Z2299 45),Z6810,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3501⟩,⟨⟨Z372,(R Z4957 u86 86),Z372,Z372⟩,⟨(R u29 Z1564 29),(R (R (R Z5482 u39 39) u86 86) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2531 49),(R (R Z7070 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3733⟩,⟨⟨Z569,(R Z5072 u78 78),Z569,Z569⟩,⟨Z1845,(R Z5639 u90 90),Z1845,Z1845⟩,⟨(R Z2836 u103 103),(R (R Z7435 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R (R Z4130 u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4647 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,Z5226,Z1005,Z1005⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R Z6345 u16 16) u80 80) u128 128),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3323,Z7742,Z3323,Z3323⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),(R (R Z4868 u39 39) u103 103),(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1309,(R (R Z5369 u84 84) u96 96),Z1309,Z1309⟩,⟨Z2382,Z6846,Z2382,Z2382⟩,Z3566⟩,⟨⟨(R Z401 u80 80),(R Z4982 u90 90),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5528,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3800⟩,⟨⟨Z606,(R (R Z5097 u78 78) u86 86),Z606,Z606⟩,⟨Z1861,Z5675,Z1861,Z1861⟩,⟨(R u118 Z2870 118),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4743 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1121 u30 30) u54 54),Z5257,(R (R Z1121 u30 30) u54 54),(R (R Z1121 u30 30) u54 54)⟩,⟨Z2233,Z6735,Z2233,Z2233⟩,Z3375⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4912 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1380,(R Z5414 u84 84),Z1380,Z1380⟩,⟨Z2456,(R (R Z6882 u122 122) u128 128),Z2456,Z2456⟩,Z3614⟩,⟨⟨(R Z483 u42 42),(R Z5006 u96 96),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1787 u39 39),(R (R Z5562 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2652 u60 60),Z7326,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3880⟩,⟨⟨(R Z748 u16 16),(R (R Z5126 u78 78) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1946,(R Z5716 u96 96),Z1946,Z1946⟩,⟨(R (R (R Z2972 u42 42) u60 60) u62 62),(R Z7500 u128 128),(R (R (R Z2972 u42 42) u60 60) u62 62),(R (R (R Z2972 u42 42) u60 60) u62 62)⟩,(R Z4322 u86 86)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4780,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1198 u85 85) u95 95),(R (R Z5291 u39 39) u103 103),(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,⟨(R u106 Z2270 106),(R (R Z6781 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3456⟩,⟨⟨Z343,Z4936,Z343,Z343⟩,⟨Z1424,(R Z5453 u86 86),Z1424,Z1424⟩,⟨(R u49 Z2502 49),Z6946,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3647⟩,⟨⟨Z545,Z5042,Z545,Z545⟩,⟨Z1824,(R (R Z5603 u90 90) u96 96),Z1824,Z1824⟩,⟨(R u126 (R u118 Z2774 118) 126),(R (R Z7411 u16 16) u80 80),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩,Z4030⟩,⟨⟨Z907,(R Z5156 u78 78),Z907,Z907⟩,⟨Z2042,(R (R Z5753 u39 39) u103 103),Z2042,Z2042⟩,⟨Z3042,Z7578,Z3042,Z3042⟩,(R Z4447 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4590 u39 39) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z993,(R Z5204 u84 84),Z993,Z993⟩,⟨(R Z2079 u103 103),(R (R Z5828 u39 39) u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z7665,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z178,(R Z4837 u90 90),Z178,Z178⟩,⟨Z1220,(R (R (R (R Z5344 u39 39) u84 84) u90 90) u103 103),Z1220,Z1220⟩,⟨(R u45 Z2304 45),Z6819,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3512⟩,⟨⟨(R Z379 u16 16),(R Z4962 u86 86),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1568 29),(R Z5494 u86 86),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),Z7089,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3756⟩,⟨⟨Z579,(R (R (R Z5077 u78 78) u84 84) u96 96),Z579,Z579⟩,⟨Z1849,(R Z5649 u90 90),Z1849,Z1849⟩,⟨Z2840,(R (R (R Z7443 u16 16) u80 80) u128 128),Z2840,Z2840⟩,(R (R (R Z4158 u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4706,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1009,Z5234,Z1009,Z1009⟩,⟨Z2199,(R Z6651 u128 128),Z2199,Z2199⟩,⟨Z3328,(R Z7765 u128 128),Z3328,Z3328⟩⟩,⟨⟨Z261,(R (R Z4878 u39 39) u103 103),Z261,Z261⟩,⟨Z1322,(R Z5381 u84 84),Z1322,Z1322⟩,⟨(R u45 Z2394 45),Z6850,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3575⟩,⟨⟨(R Z405 u80 80),(R Z4987 u90 90),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5537 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),(R Z7237 u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3829⟩,⟨⟨(R Z614 u80 80),(R (R Z5104 u78 78) u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1865,(R (R Z5682 u39 39) u103 103),Z1865,Z1865⟩,⟨(R u118 Z2878 118),(R (R (R Z7473 u16 16) u80 80) u128 128),(R u118 Z2878 118),(R u118 Z2878 118)⟩,(R (R Z4254 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4753 u78 78) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1158,(R Z5263 u96 96),Z1158,Z1158⟩,⟨Z2238,(R Z6747 u128 128),Z2238,Z2238⟩,Z3395⟩,⟨⟨Z302,(R Z4920 u78 78),Z302,Z302⟩,⟨(R (R Z1407 u89 89) u95 95),(R Z5426 u86 86),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,⟨(R Z2460 u16 16),Z6893,(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3618⟩,⟨⟨Z512,(R (R Z5013 u39 39) u103 103),Z512,Z512⟩,⟨Z1800,Z5577,Z1800,Z1800⟩,⟨Z2660,(R Z7369 u128 128),Z2660,Z2660⟩,Z3885⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u95 95),(R Z5132 u78 78),(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,⟨(R Z1950 u54 54),(R Z5721 u96 96),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3018,(R Z7511 u128 128),Z3018,Z3018⟩,(R (R (R Z4338 u39 39) u86 86) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4789 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1202,Z5306,Z1202,Z1202⟩,⟨Z2275,(R (R Z6786 u16 16) u80 80),Z2275,Z2275⟩,Z3463⟩,⟨⟨(R Z350 u103 103),(R Z4940 u84 84),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R Z1437 u60 60),(R (R Z5458 u86 86) u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u113 Z2510 113),Z6975,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3671⟩,⟨⟨Z551,Z5053,Z551,Z551⟩,⟨Z1828,(R Z5611 u90 90),Z1828,Z1828⟩,⟨Z2789,(R (R Z7417 u16 16) u80 80),Z2789,Z2789⟩,Z4055⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z5161 u78 78),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2046,(R (R Z5763 u39 39) u103 103),Z2046,Z2046⟩,⟨(R u124 Z3087 124),Z7606,(R u124 Z3087 124),(R u124 Z3087 124)⟩,(R (R Z4483 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z997,(R Z5210 u86 86),Z997,Z997⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5859,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3273,(R Z7677 u128 128),Z3273,Z3273⟩⟩,⟨⟨Z189,Z4848,Z189,Z189⟩,⟨(R (R (R Z1248 u84 84) u86 86) u96 96),(R (R Z5352 u84 84) u96 96),(R (R (R Z1248 u84 84) u86 86) u96 96),(R (R (R Z1248 u84 84) u86 86) u96 96)⟩,⟨(R u45 Z2312 45),Z6823,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3533⟩,⟨⟨Z385,(R Z4968 u96 96),Z385,Z385⟩,⟨(R Z1628 u30 30),(R Z5502 u86 86),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2575,(R Z7136 u128 128),Z2575,Z2575⟩,Z3761⟩,⟨⟨(R Z588 u16 16),(R (R Z5087 u78 78) u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1853,(R Z5658 u96 96),Z1853,Z1853⟩,⟨Z2848,(R (R Z7451 u16 16) u80 80),Z2848,Z2848⟩,(R Z4174 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4734,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1096,(R Z5241 u90 90),Z1096,Z1096⟩,⟨Z2212,Z6719,Z2212,Z2212⟩,⟨Z3339,Z7776,Z3339,Z3339⟩⟩,⟨⟨Z265,Z4900,Z265,Z265⟩,⟨(R Z1330 u30 30),(R Z5389 u84 84),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2411 109),Z6861,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3585⟩,⟨⟨(R u65 Z447 65),(R (R Z4994 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1736 u42 42),Z5550,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2616 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3848⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5111 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1869,Z5694,Z1869,Z1869⟩,⟨(R Z2891 u128 128),(R (R Z7484 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩,(R Z4274 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4763 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1170,Z5276,Z1170,Z1170⟩,⟨Z2247,Z6767,Z2247,Z2247⟩,Z3420⟩,⟨⟨Z321,Z4925,Z321,Z321⟩,⟨(R (R Z1412 u89 89) u95 95),(R (R Z5434 u86 86) u90 90),(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R Z6935 u16 16) u80 80),(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩,Z3633⟩,⟨⟨Z522,(R (R Z5021 u39 39) u103 103),Z522,Z522⟩,⟨Z1815,(R (R (R Z5590 u39 39) u90 90) u103 103),Z1815,Z1815⟩,⟨(R Z2677 u84 84),(R (R Z7399 u16 16) u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(R Z3990 u86 86)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5139 u78 78) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1957,(R (R (R Z5728 u39 39) u96 96) u103 103),Z1957,Z1957⟩,⟨(R u124 Z3029 124),Z7555,(R u124 Z3029 124),(R u124 Z3029 124)⟩,(R Z4366 u86 86)⟩⟩,⟨⟨⟨Z146,(R (R Z4800 u86 86) u90 90),Z146,Z146⟩,⟨Z1206,(R (R (R Z5316 u84 84) u86 86) u96 96),Z1206,Z1206⟩,⟨(R u124 (R u106 Z2282 106) 124),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3488⟩,⟨⟨Z356,(R Z4947 u84 84),Z356,Z356⟩,⟨(R u29 Z1473 29),(R (R (R Z5465 u39 39) u86 86) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2515 113),(R Z7008 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3679⟩,⟨⟨Z560,(R Z5061 u78 78),Z560,Z560⟩,⟨Z1832,(R Z5620 u90 90),Z1832,Z1832⟩,⟨(R Z2811 u39 39),(R (R Z7424 u16 16) u80 80),(R Z2811 u39 39),(R Z2811 u39 39)⟩,(R Z4078 u96 96)⟩,⟨⟨Z959,(R (R (R Z5168 u39 39) u78 78) u103 103),Z959,Z959⟩,⟨Z2050,(R (R Z5790 u39 39) u103 103),Z2050,Z2050⟩,⟨(R (R u124 (R Z3101 u122 122) 124) u128 128),Z7621,(R (R u124 (R Z3101 u122 122) 124) u128 128),(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩,(R (R (R Z4522 u39 39) u96 96) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4550 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z983 u84 84),(R Z5186 u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z2071,Z5803,Z2071,Z2071⟩,⟨Z3216,Z7644,Z3216,Z3216⟩⟩,⟨⟨Z162,(R Z4812 u86 86),Z162,Z162⟩,⟨Z1213,(R (R Z5323 u84 84) u86 86),Z1213,Z1213⟩,⟨(R u124 Z2288 124),Z6806,(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3496⟩,⟨⟨Z365,(R Z4954 u86 86),Z365,Z365⟩,⟨(R u29 Z1555 29),(R Z5476 u86 86),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2525 49),(R Z7021 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3722⟩,⟨⟨Z565,(R Z5067 u78 78),Z565,Z565⟩,⟨Z1837,(R (R (R Z5628 u39 39) u90 90) u103 103),Z1837,Z1837⟩,⟨Z2828,(R (R (R Z7431 u16 16) u80 80) u122 122),Z2828,Z2828⟩,Z4119⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4634 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,(R Z5218 u86 86),Z1002,Z1002⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R (R Z6339 u16 16) u80 80) u122 122),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z3319,Z7735,Z3319,Z3319⟩⟩,⟨⟨Z194,(R Z4855 u96 96),Z194,Z194⟩,⟨(R u29 Z1255 29),(R (R (R (R Z5365 u39 39) u84 84) u96 96) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2331 45),Z6840,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3546⟩,⟨⟨Z395,Z4975,Z395,Z395⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5523,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3793⟩,⟨⟨Z599,(R (R Z5093 u78 78) u86 86),Z599,Z599⟩,⟨Z1858,Z5671,Z1858,Z1858⟩,⟨(R Z2864 u54 54),(R (R (R Z7460 u16 16) u80 80) u128 128),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z4219⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4740 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1117 u30 30) u54 54),(R (R Z5250 u39 39) u103 103),(R (R Z1117 u30 30) u54 54),(R (R Z1117 u30 30) u54 54)⟩,⟨Z2229,(R Z6730 u128 128),Z2229,Z2229⟩,⟨Z3359,(R Z7814 u128 128),Z3359,Z3359⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4908 u78 78) u90 90),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1370,(R Z5407 u84 84),Z1370,Z1370⟩,⟨(R Z2433 u103 103),(R Z6868 u128 128),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3595⟩,⟨⟨Z471,(R Z5002 u96 96),Z471,Z471⟩,⟨(R u106 Z1756 106),Z5558,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2649 u60 60),(R (R Z7305 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3866⟩,⟨⟨(R Z696 u30 30),(R (R Z5121 u78 78) u90 90),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1924,(R (R (R Z5709 u39 39) u96 96) u103 103),Z1924,Z1924⟩,⟨(R (R (R Z2967 u42 42) u60 60) u62 62),Z7489,(R (R (R Z2967 u42 42) u60 60) u62 62),(R (R (R Z2967 u42 42) u60 60) u62 62)⟩,(R Z4313 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4773 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,(R (R Z5286 u39 39) u103 103),Z1193,Z1193⟩,⟨(R Z2267 u60 60),(R Z6778 u128 128),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3452⟩,⟨⟨Z332,Z4931,Z332,Z332⟩,⟨Z1418,(R (R (R Z5446 u39 39) u86 86) u103 103),Z1418,Z1418⟩,⟨(R u49 Z2493 49),(R (R (R Z6943 u16 16) u80 80) u122 122),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3642⟩,⟨⟨Z541,(R (R Z5031 u39 39) u103 103),Z541,Z541⟩,⟨Z1821,(R (R Z5599 u90 90) u96 96),Z1821,Z1821⟩,⟨(R u126 (R u118 Z2768 118) 126),(R (R Z7405 u16 16) u80 80),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩,Z4014⟩,⟨⟨Z900,(R (R Z5147 u78 78) u96 96),Z900,Z900⟩,⟨(R Z1972 u110 110),(R Z5743 u96 96),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u124 Z3034 124),Z7571,(R u124 Z3034 124),(R u124 Z3034 124)⟩,(R Z4422 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4570,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,(R (R Z5197 u84 84) u96 96),Z990,Z990⟩,⟨Z2075,(R (R Z5823 u39 39) u103 103),Z2075,Z2075⟩,⟨Z3237,Z7652,Z3237,Z3237⟩⟩,⟨⟨Z166,(R Z4829 u90 90),Z166,Z166⟩,⟨Z1217,(R Z5335 u84 84),Z1217,Z1217⟩,⟨(R u45 Z2300 45),Z6811,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3503⟩,⟨⟨(R Z374 u16 16),(R (R (R Z4958 u39 39) u86 86) u103 103),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u29 Z1565 29),(R (R (R Z5483 u39 39) u86 86) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3735⟩,⟨⟨Z573,(R (R (R Z5073 u78 78) u84 84) u86 86),Z573,Z573⟩,⟨Z1846,(R Z5642 u90 90),Z1846,Z1846⟩,⟨(R Z2837 u103 103),(R (R Z7436 u16 16) u80 80),(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R Z4134 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4673,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1006,(R (R Z5227 u39 39) u103 103),Z1006,Z1006⟩,⟨Z2189,(R (R (R Z6347 u16 16) u80 80) u128 128),Z2189,Z2189⟩,⟨Z3324,(R Z7747 u128 128),Z3324,Z3324⟩⟩,⟨⟨Z247,Z4871,Z247,Z247⟩,⟨Z1310,(R (R Z5372 u84 84) u96 96),Z1310,Z1310⟩,⟨(R u45 Z2383 45),(R Z6847 u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3568⟩,⟨⟨Z402,(R (R (R Z4983 u39 39) u90 90) u103 103),Z402,Z402⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5531,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3818⟩,⟨⟨Z611,(R (R Z5098 u78 78) u86 86),Z611,Z611⟩,⟨Z1862,Z5676,Z1862,Z1862⟩,⟨Z2872,(R (R Z7468 u16 16) u80 80),Z2872,Z2872⟩,Z4234⟩⟩,⟨⟨⟨Z87,Z4747,Z87,Z87⟩,⟨Z1148,(R Z5259 u96 96),Z1148,Z1148⟩,⟨Z2235,Z6736,Z2235,Z2235⟩,Z3382⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z4913 u39 39) u78 78) u103 103),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1382,(R Z5419 u86 86),Z1382,Z1382⟩,⟨(R Z2457 u16 16),(R Z6883 u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3615⟩,⟨⟨(R u106 Z489 106),(R Z5007 u96 96),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R Z1788 u39 39),(R (R Z5565 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2653 u60 60),Z7335,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3881⟩,⟨⟨(R (R (R Z771 u77 77) u80 80) u95 95),(R (R Z5127 u78 78) u96 96),(R (R (R Z771 u77 77) u80 80) u95 95),(R (R (R Z771 u77 77) u80 80) u95 95)⟩,⟨(R Z1947 u54 54),(R (R (R Z5717 u39 39) u96 96) u103 103),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2999,Z7501,Z2999,Z2999⟩,(R (R Z4326 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4783,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1199 u95 95),Z5298,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R (R Z6782 u16 16) u80 80),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3458⟩,⟨⟨Z347,(R (R Z4937 u84 84) u86 86),Z347,Z347⟩,⟨Z1425,(R (R Z5454 u86 86) u96 96),Z1425,Z1425⟩,⟨(R u49 Z2505 49),Z6947,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3649⟩,⟨⟨Z546,Z5043,Z546,Z546⟩,⟨Z1825,(R (R Z5604 u90 90) u96 96),Z1825,Z1825⟩,⟨(R u126 (R u118 Z2777 118) 126),(R (R Z7412 u16 16) u80 80),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩,Z4034⟩,⟨⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R (R (R Z5157 u39 39) u78 78) u103 103),(R (R (R Z930 u84 84) u86 86) u90 90),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨Z2043,Z5757,Z2043,Z2043⟩,⟨Z3044,(R Z7587 u128 128),Z3044,Z3044⟩,(R Z4450 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4591 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z994,(R Z5207 u84 84),Z994,Z994⟩,⟨(R Z2080 u103 103),(R (R Z5831 u39 39) u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z7666 u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z182,(R (R Z4841 u39 39) u103 103),Z182,Z182⟩,⟨Z1221,(R (R Z5346 u84 84) u90 90),Z1221,Z1221⟩,⟨(R u45 Z2305 45),Z6820,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3527⟩,⟨⟨Z380,(R Z4965 u86 86),Z380,Z380⟩,⟨(R u29 Z1569 29),(R Z5495 u86 86),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7101,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3758⟩,⟨⟨Z580,(R (R (R (R Z5080 u39 39) u78 78) u84 84) u103 103),Z580,Z580⟩,⟨Z1850,(R Z5654 u96 96),Z1850,Z1850⟩,⟨Z2845,(R (R Z7444 u16 16) u80 80),Z2845,Z2845⟩,(R (R (R Z4159 u39 39) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1010,(R (R Z5236 u90 90) u96 96),Z1010,Z1010⟩,⟨Z2209,Z6713,Z2209,Z2209⟩,⟨Z3333,Z7769,Z3333,Z3333⟩⟩,⟨⟨Z262,(R (R Z4879 u39 39) u103 103),Z262,Z262⟩,⟨Z1323,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1323,Z1323⟩,⟨(R u45 Z2395 45),(R Z6855 u128 128),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3578⟩,⟨⟨(R u1 Z408 1),(R Z4990 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1712,(R Z5538 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R Z7277 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3830⟩,⟨⟨Z615,(R (R (R Z5107 u39 39) u78 78) u103 103),Z615,Z615⟩,⟨Z1866,(R (R Z5683 u39 39) u103 103),Z1866,Z1866⟩,⟨(R u118 Z2879 118),(R (R Z7475 u16 16) u80 80),(R u118 Z2879 118),(R u118 Z2879 118)⟩,(R (R Z4262 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4755 u78 78) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1161,(R Z5264 u96 96),Z1161,Z1161⟩,⟨Z2239,(R (R Z6749 u16 16) u80 80),Z2239,Z2239⟩,Z3397⟩,⟨⟨Z308,(R Z4922 u86 86),Z308,Z308⟩,⟨(R (R Z1408 u89 89) u95 95),(R Z5430 u86 86),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,⟨(R Z2461 u16 16),(R (R Z6932 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3619⟩,⟨⟨Z513,Z5015,Z513,Z513⟩,⟨(R Z1812 u103 103),Z5580,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u124 Z2662 124),(R Z7376 u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3886⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R Z5133 u78 78),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨Z1951,(R Z5724 u96 96),Z1951,Z1951⟩,⟨(R Z3021 u60 60),(R Z7538 u128 128),(R Z3021 u60 60),(R Z3021 u60 60)⟩,(R Z4349 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4791 u39 39) u84 84) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,Z5309,Z1203,Z1203⟩,⟨(R u124 Z2278 124),(R (R Z6787 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3464⟩,⟨⟨(R Z351 u103 103),(R (R Z4941 u84 84) u96 96),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1438 u60 60),(R (R Z5459 u86 86) u96 96),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u113 Z2511 113),Z6976,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3672⟩,⟨⟨Z555,(R (R Z5058 u78 78) u86 86),Z555,Z555⟩,⟨Z1829,(R Z5616 u90 90),Z1829,Z1829⟩,⟨Z2792,(R (R Z7421 u16 16) u80 80),Z2792,Z2792⟩,(R Z4058 u84 84)⟩,⟨⟨Z936,(R Z5164 u78 78),Z936,Z936⟩,⟨Z2047,(R (R Z5764 u39 39) u103 103),Z2047,Z2047⟩,⟨(R u124 Z3098 124),(R Z7611 u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4626 u39 39) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z998,(R (R Z5211 u86 86) u96 96),Z998,Z998⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6043 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3274,(R (R Z7686 u122 122) u128 128),Z3274,Z3274⟩⟩,⟨⟨(R Z190 u84 84),(R Z4849 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R (R Z1249 u84 84) u86 86) u96 96),(R Z5353 u84 84),(R (R (R Z1249 u84 84) u86 86) u96 96),(R (R (R Z1249 u84 84) u86 86) u96 96)⟩,⟨(R u109 Z2318 109),Z6827,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3534⟩,⟨⟨Z386,Z4970,Z386,Z386⟩,⟨(R (R Z1629 u16 16) u30 30),(R Z5505 u86 86),(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,⟨(R u49 Z2576 49),Z7145,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3762⟩,⟨⟨(R Z590 u16 16),(R (R Z5088 u78 78) u86 86),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1854,(R Z5659 u96 96),Z1854,Z1854⟩,⟨Z2849,(R (R (R Z7452 u16 16) u80 80) u128 128),Z2849,Z2849⟩,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4735 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1098,(R Z5242 u90 90),Z1098,Z1098⟩,⟨Z2217,Z6722,Z2217,Z2217⟩,⟨Z3351,(R Z7781 u128 128),Z3351,Z3351⟩⟩,⟨⟨Z267,(R Z4904 u78 78),Z267,Z267⟩,⟨Z1360,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2412 109),(R Z6862 u128 128),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3589⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4996,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u106 Z1749 106),(R (R Z5551 u39 39) u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2617 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3849⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5114 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1870,Z5697,Z1870,Z1870⟩,⟨Z2893,(R (R (R Z7485 u16 16) u80 80) u128 128),Z2893,Z2893⟩,(R Z4275 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4767 u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1172,(R (R Z5277 u39 39) u103 103),Z1172,Z1172⟩,⟨Z2249,Z6769,Z2249,Z2249⟩,Z3422⟩,⟨⟨(R Z323 u39 39),(R Z4926 u96 96),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1413,(R (R (R (R Z5435 u39 39) u86 86) u90 90) u103 103),Z1413,Z1413⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R Z6938 u16 16) u80 80),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,Z3635⟩,⟨⟨Z524,Z5023,Z524,Z524⟩,⟨(R Z1817 u103 103),(R Z5592 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7400 u16 16) u80 80),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3994⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z5140 u39 39) u78 78) u96 96) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u118 Z1962 118),(R (R (R Z5731 u39 39) u96 96) u103 103),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u124 Z3030 124),(R Z7556 u128 128),(R u124 Z3030 124),(R u124 Z3030 124)⟩,(R Z4367 u86 86)⟩⟩,⟨⟨⟨Z149,(R (R Z4802 u86 86) u96 96),Z149,Z149⟩,⟨Z1209,(R (R Z5318 u84 84) u86 86),Z1209,Z1209⟩,⟨(R u106 Z2283 106),Z6794,(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3489⟩,⟨⟨Z357,(R Z4948 u84 84),Z357,Z357⟩,⟨(R u29 Z1474 29),(R Z5469 u86 86),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2517 113),Z7009,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3689⟩,⟨⟨Z561,(R (R Z5062 u78 78) u96 96),Z561,Z561⟩,⟨Z1833,(R Z5621 u90 90),Z1833,Z1833⟩,⟨(R Z2812 u39 39),(R (R Z7425 u16 16) u80 80),(R Z2812 u39 39),(R Z2812 u39 39)⟩,(R (R Z4090 u39 39) u103 103)⟩,⟨⟨Z960,(R (R (R Z5171 u39 39) u78 78) u103 103),Z960,Z960⟩,⟨(R Z2053 u39 39),(R (R Z5791 u39 39) u103 103),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R u124 Z3103 124) u128 128),(R Z7622 u128 128),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩,(R (R (R Z4523 u39 39) u96 96) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4551 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z985 u84 84),(R Z5189 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2072,Z5806,Z2072,Z2072⟩,⟨Z3233,Z7645,Z3233,Z3233⟩⟩,⟨⟨Z163,(R Z4815 u96 96),Z163,Z163⟩,⟨Z1214,(R (R Z5326 u84 84) u86 86),Z1214,Z1214⟩,⟨(R u45 Z2297 45),Z6807,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3498⟩,⟨⟨Z366,(R (R Z4955 u86 86) u96 96),Z366,Z366⟩,⟨(R u29 Z1556 29),(R Z5477 u86 86),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2526 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3726⟩,⟨⟨Z567,(R Z5068 u78 78),Z567,Z567⟩,⟨Z1838,(R (R (R Z5631 u39 39) u90 90) u103 103),Z1838,Z1838⟩,⟨Z2831,(R (R Z7432 u16 16) u80 80),Z2831,Z2831⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4635 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,(R Z5221 u86 86),Z1003,Z1003⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z6341 u16 16) u80 80),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3320,(R Z7740 u128 128),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z195 1),(R Z4858 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1260 29),(R (R Z5367 u84 84) u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2333 45),Z6841,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3547⟩,⟨⟨Z398,(R Z4979 u90 90),Z398,Z398⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5524 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3794⟩,⟨⟨Z600,(R (R (R (R Z5094 u39 39) u78 78) u86 86) u103 103),Z600,Z600⟩,⟨Z1859,(R (R Z5672 u39 39) u103 103),Z1859,Z1859⟩,⟨(R u118 Z2867 118),(R (R Z7461 u16 16) u80 80),(R u118 Z2867 118),(R u118 Z2867 118)⟩,(R (R Z4222 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4741,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1119 u30 30) u54 54),Z5253,(R (R Z1119 u30 30) u54 54),(R (R Z1119 u30 30) u54 54)⟩,⟨Z2230,(R (R Z6733 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3372,(R (R Z7816 u122 122) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R Z295 u78 78),(R Z4909 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1375,(R Z5408 u84 84),Z1375,Z1375⟩,⟨Z2435,Z6872,Z2435,Z2435⟩,Z3596⟩,⟨⟨Z473,(R Z5003 u96 96),Z473,Z473⟩,⟨Z1761,(R (R Z5560 u39 39) u103 103),Z1761,Z1761⟩,⟨(R Z2650 u60 60),(R (R (R Z7306 u16 16) u80 80) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3868⟩,⟨⟨Z724,(R (R Z5122 u78 78) u90 90),Z724,Z724⟩,⟨Z1937,(R Z5711 u96 96),Z1937,Z1937⟩,⟨(R (R (R Z2969 u42 42) u60 60) u62 62),Z7490,(R (R (R Z2969 u42 42) u60 60) u62 62),(R (R (R Z2969 u42 42) u60 60) u62 62)⟩,(R Z4314 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4776 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1195 u85 85) u95 95),(R (R Z5287 u39 39) u103 103),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,⟨(R (R Z2268 u42 42) u60 60),(R (R Z6779 u16 16) u80 80),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,Z3454⟩,⟨⟨Z334,Z4932,Z334,Z334⟩,⟨Z1419,(R Z5448 u86 86),Z1419,Z1419⟩,⟨(R u49 Z2495 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3644⟩,⟨⟨Z543,(R (R Z5032 u39 39) u103 103),Z543,Z543⟩,⟨Z1822,(R (R (R (R Z5600 u39 39) u90 90) u96 96) u103 103),Z1822,Z1822⟩,⟨(R u126 (R u118 Z2771 118) 126),(R (R Z7409 u16 16) u80 80),(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩,(R (R Z4018 u39 39) u103 103)⟩,⟨⟨Z901,(R (R (R Z5149 u39 39) u78 78) u103 103),Z901,Z901⟩,⟨Z2030,(R Z5746 u96 96),Z2030,Z2030⟩,⟨(R u124 Z3035 124),Z7572,(R u124 Z3035 124),(R u124 Z3035 124)⟩,(R (R Z4426 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4587,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,(R (R (R Z5200 u39 39) u84 84) u103 103),Z991,Z991⟩,⟨Z2076,(R (R Z5824 u39 39) u103 103),Z2076,Z2076⟩,⟨(R (R Z3258 u125 125) u128 128),Z7653,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z167,(R (R (R Z4830 u39 39) u90 90) u103 103),Z167,Z167⟩,⟨Z1218,(R Z5339 u84 84),Z1218,Z1218⟩,⟨(R u45 Z2301 45),(R Z6817 u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3505⟩,⟨⟨(R Z377 u16 16),(R Z4960 u86 86),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u29 Z1566 29),(R (R (R Z5484 u39 39) u86 86) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3739⟩,⟨⟨Z574,(R (R (R Z5075 u78 78) u84 84) u90 90),Z574,Z574⟩,⟨Z1847,(R Z5643 u90 90),Z1847,Z1847⟩,⟨(R Z2838 u103 103),(R (R Z7437 u16 16) u80 80),(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R (R Z4146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4674,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1007,Z5229,Z1007,Z1007⟩,⟨Z2197,Z6375,Z2197,Z2197⟩,⟨Z3325,Z7748,Z3325,Z3325⟩⟩,⟨⟨Z255,Z4875,Z255,Z255⟩,⟨Z1316,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1316,Z1316⟩,⟨(R u45 Z2385 45),Z6848,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3572⟩,⟨⟨(R Z403 u80 80),(R Z4985 u90 90),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5534 u39 39) u96 96) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3823⟩,⟨⟨(R Z612 u80 80),(R (R Z5101 u78 78) u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1863,Z5679,Z1863,Z1863⟩,⟨Z2873,(R (R Z7470 u16 16) u80 80),Z2873,Z2873⟩,Z4238⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4750,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1154,(R (R (R Z5260 u39 39) u96 96) u103 103),Z1154,Z1154⟩,⟨Z2236,Z6740,Z2236,Z2236⟩,Z3385⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z4915 u78 78),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1383,(R (R (R Z5423 u39 39) u86 86) u103 103),Z1383,Z1383⟩,⟨(R Z2458 u16 16),(R (R Z6886 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3616⟩,⟨⟨(R u106 Z500 106),(R Z5008 u96 96),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1789,Z5572,Z1789,Z1789⟩,⟨(R Z2654 u60 60),(R Z7342 u128 128),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3882⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5129 u78 78),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R Z1948 u54 54),(R Z5719 u96 96),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z3011,Z7505,Z3011,Z3011⟩,(R Z4330 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4784 u84 84) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1200 u85 85) u95 95),Z5299,(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,⟨(R u106 Z2272 106),(R (R Z6783 u16 16) u80 80),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3460⟩,⟨⟨(R Z348 u103 103),(R Z4938 u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1427,(R (R Z5455 u86 86) u96 96),Z1427,Z1427⟩,⟨(R u113 Z2506 113),Z6959,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3651⟩,⟨⟨Z547,Z5046,Z547,Z547⟩,⟨Z1826,(R (R Z5607 u90 90) u96 96),Z1826,Z1826⟩,⟨(R u118 (R Z2783 u86 86) 118),(R (R Z7415 u16 16) u80 80),(R u118 (R Z2783 u86 86) 118),(R u118 (R Z2783 u86 86) 118)⟩,Z4046⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R Z5159 u78 78),(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,⟨Z2044,Z5760,Z2044,Z2044⟩,⟨Z3051,(R Z7596 u128 128),Z3051,Z3051⟩,(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4599,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,(R Z5208 u86 86),Z995,Z995⟩,⟨(R Z2081 u103 103),(R (R Z5834 u39 39) u103 103),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R (R Z3263 u95 95) u125 125),Z7667,(R (R Z3263 u95 95) u125 125),(R (R Z3263 u95 95) u125 125)⟩⟩,⟨⟨Z185,Z4844,Z185,Z185⟩,⟨Z1224,(R (R Z5347 u84 84) u90 90),Z1224,Z1224⟩,⟨(R u45 Z2306 45),Z6821,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3528⟩,⟨⟨Z382,(R Z4966 u90 90),Z382,Z382⟩,⟨Z1624,(R Z5498 u86 86),Z1624,Z1624⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7110,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3759⟩,⟨⟨Z581,(R (R Z5083 u78 78) u84 84),Z581,Z581⟩,⟨Z1851,(R (R (R Z5655 u39 39) u96 96) u103 103),Z1851,Z1851⟩,⟨Z2846,(R (R Z7446 u16 16) u80 80),Z2846,Z2846⟩,(R Z4169 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1011,(R Z5238 u90 90),Z1011,Z1011⟩,⟨Z2210,(R (R Z6716 u16 16) u80 80),Z2210,Z2210⟩,⟨Z3335,Z7770,Z3335,Z3335⟩⟩,⟨⟨Z263,(R (R Z4882 u39 39) u103 103),Z263,Z263⟩,⟨Z1327,(R Z5385 u84 84),Z1327,Z1327⟩,⟨(R u45 Z2398 45),Z6856,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3581⟩,⟨⟨(R u65 Z434 65),(R Z4991 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1734 u42 42),(R Z5541 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2614 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3843⟩,⟨⟨(R Z616 u80 80),(R Z5109 u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1867,(R (R Z5686 u39 39) u103 103),Z1867,Z1867⟩,⟨(R u118 Z2882 118),(R (R Z7477 u16 16) u80 80),(R u118 Z2882 118),(R u118 Z2882 118)⟩,(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4757 u78 78) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,(R (R Z5269 u39 39) u103 103),Z1167,Z1167⟩,⟨Z2240,(R Z6763 u128 128),Z2240,Z2240⟩,Z3412⟩,⟨⟨Z314,Z4923,Z314,Z314⟩,⟨(R (R Z1409 u89 89) u95 95),(R (R Z5431 u86 86) u90 90),(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,⟨(R (R Z2482 u110 110) u128 128),(R (R Z6933 u16 16) u80 80),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3620⟩,⟨⟨Z518,Z5017,Z518,Z518⟩,⟨(R Z1813 u103 103),Z5583,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 Z2668 124),(R Z7382 u128 128),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3887⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5137 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u118 Z1953 118),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u124 Z3026 124),Z7546,(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R Z4350 u86 86)⟩⟩,⟨⟨⟨Z139,(R Z4794 u84 84),Z139,Z139⟩,⟨Z1204,(R (R Z5313 u84 84) u86 86),Z1204,Z1204⟩,⟨(R u124 (R u106 Z2280 106) 124),(R (R Z6789 u16 16) u80 80),(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,Z3465⟩,⟨⟨Z353,(R Z4942 u84 84),Z353,Z353⟩,⟨(R u124 Z1449 124),(R (R Z5460 u86 86) u96 96),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2512 113),Z7001,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3675⟩,⟨⟨Z556,(R Z5059 u78 78),Z556,Z556⟩,⟨Z1830,(R (R (R Z5617 u39 39) u90 90) u103 103),Z1830,Z1830⟩,⟨Z2796,(R (R (R Z7422 u16 16) u80 80) u128 128),Z2796,Z2796⟩,(R Z4062 u86 86)⟩,⟨⟨Z941,(R (R (R Z5166 u39 39) u78 78) u103 103),Z941,Z941⟩,⟨Z2048,(R (R Z5767 u39 39) u103 103),Z2048,Z2048⟩,⟨(R (R u124 (R Z3099 u122 122) 124) u128 128),Z7612,(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,(R Z4518 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4627 u39 39) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z999,(R Z5213 u86 86),Z999,Z999⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6235 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3284,(R Z7687 u128 128),Z3284,Z3284⟩⟩,⟨⟨(R Z191 u84 84),(R Z4850 u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1250 u84 84) u86 86),(R (R (R Z5355 u39 39) u84 84) u103 103),(R (R Z1250 u84 84) u86 86),(R (R Z1250 u84 84) u86 86)⟩,⟨(R u109 Z2319 109),(R Z6828 u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3536⟩,⟨⟨Z389,(R (R Z4971 u39 39) u103 103),Z389,Z389⟩,⟨(R (R Z1630 u16 16) u30 30),(R (R (R Z5513 u39 39) u90 90) u103 103),(R (R Z1630 u16 16) u30 30),(R (R Z1630 u16 16) u30 30)⟩,⟨(R u49 Z2578 49),Z7146,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3763⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5089 u78 78) u86 86) u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1855,(R Z5662 u96 96),Z1855,Z1855⟩,⟨Z2850,(R (R Z7454 u16 16) u80 80),Z2850,Z2850⟩,(R Z4194 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4736 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1101,(R Z5243 u90 90),Z1101,Z1101⟩,⟨Z2220,Z6723,Z2220,Z2220⟩,⟨Z3352,(R (R Z7795 u122 122) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z270,(R (R Z4905 u78 78) u84 84),Z270,Z270⟩,⟨Z1364,(R (R (R Z5393 u39 39) u84 84) u103 103),Z1364,Z1364⟩,⟨(R u109 Z2420 109),Z6863,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3591⟩,⟨⟨Z459,Z4997,Z459,Z459⟩,⟨(R u106 Z1752 106),Z5553,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2628,(R (R Z7300 u16 16) u80 80),Z2628,Z2628⟩,Z3852⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z5116 u78 78) u90 90) u96 96),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u109 Z1905 109),Z5701,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2895 49),(R (R (R Z7486 u16 16) u80 80) u122 122),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R (R Z4282 u39 39) u84 84) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4769 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1180,Z5279,Z1180,Z1180⟩,⟨Z2251,Z6771,Z2251,Z2251⟩,Z3427⟩,⟨⟨Z328,Z4927,Z328,Z328⟩,⟨Z1414,(R (R Z5438 u86 86) u90 90),Z1414,Z1414⟩,⟨(R (R (R Z2487 u80 80) u110 110) u128 128),(R (R Z6939 u16 16) u80 80),(R (R (R Z2487 u80 80) u110 110) u128 128),(R (R (R Z2487 u80 80) u110 110) u128 128)⟩,Z3637⟩,⟨⟨Z531,Z5025,Z531,Z531⟩,⟨Z1818,(R Z5593 u90 90),Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z3998 u90 90)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5142 u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1963,(R Z5738 u96 96),Z1963,Z1963⟩,⟨(R u124 Z3031 124),(R (R Z7565 u122 122) u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R Z4378 u96 96)⟩⟩,⟨⟨⟨Z159,(R (R (R Z4805 u39 39) u86 86) u103 103),Z159,Z159⟩,⟨Z1210,(R (R (R (R Z5319 u39 39) u84 84) u86 86) u103 103),Z1210,Z1210⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6795,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,Z3491⟩,⟨⟨Z359,(R Z4951 u84 84),Z359,Z359⟩,⟨(R u29 Z1477 29),(R Z5472 u86 86),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2519 113),Z7010,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3690⟩,⟨⟨Z562,(R Z5063 u78 78),Z562,Z562⟩,⟨Z1834,(R Z5624 u90 90),Z1834,Z1834⟩,⟨Z2818,(R (R Z7427 u16 16) u80 80),Z2818,Z2818⟩,(R (R Z4091 u39 39) u103 103)⟩,⟨⟨Z962,(R Z5178 u78 78),Z962,Z962⟩,⟨Z2067,(R (R Z5792 u39 39) u103 103),Z2067,Z2067⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R Z7631 u122 122) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,(R Z4530 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25526 ok25526)
