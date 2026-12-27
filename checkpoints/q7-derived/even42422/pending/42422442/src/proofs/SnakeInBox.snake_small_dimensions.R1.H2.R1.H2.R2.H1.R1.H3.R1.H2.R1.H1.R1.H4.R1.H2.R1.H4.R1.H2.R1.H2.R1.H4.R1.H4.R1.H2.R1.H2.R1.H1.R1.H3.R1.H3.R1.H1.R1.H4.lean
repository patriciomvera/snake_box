import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s32562 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326211) (lf 57349) (lf 57349)) (node (lf 10478164980977407000588) (lf 139648178307096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516157) (lf 116561923440716) (lf 516157) (lf 516157)) (node (lf 17114603743) (lf 1130538759688732742) (lf 17114603743) (lf 17114603743))) (node (node (lf 84122371432583) (lf 3391803) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416491657) (lf 139648446742556) (lf 12416491657) (lf 12416491657)) (node (lf 11806492703664571351088) (lf 1130485979237498892) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1908841) (lf 5534689832924518449166) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 3449251) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221927) (lf 7896026213243641315372) (lf 131403519221927) (lf 131403519221927)) (node (lf 5167996997) (lf 1130534358286712852) (lf 5167996997) (lf 5167996997)) (node (lf 62129856946281) (lf 7305703369191469744150) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822122132367603810436) (lf 7379517363785671557136) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973740197) (lf 139650057355316) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430036119) (lf 1107975678689460260) (lf 14430036119) (lf 14430036119)) (node (lf 17114783959) (lf 8560172045895129923620) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 2483101701) (lf 3326223) (lf 2483101701) (lf 2483101701)) (node (lf 999903581552459926) (lf 9371657643955939688476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466523) (lf 1966192) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 76974940848136) (lf 1892581) (lf 1892581))) (node (node (lf 1006739467) (lf 3211591) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 7527082316872943042590) (lf 11611234443) (lf 11611234443)) (node (lf 117111478853765) (lf 1130533258238197772) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175145161) (lf 9002749776382260445198) (lf 16175145161) (lf 16175145161))) (node (node (lf 26939175837705) (lf 7379382255796850196496) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416622097) (lf 116559775957036) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854107422429315212) (lf 1130531059885998102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8657969257) (lf 129753378816036) (lf 8657969257) (lf 8657969257))) (node (node (lf 84023517546404981246148614) (lf 112159850332176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 7896125297933001785398) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295834777) (lf 1130538757541249062) (lf 14295834777) (lf 14295834777)) (node (lf 2023609) (lf 9445615772429915291704) (lf 2023609) (lf 2023609)))) (node (node (node (lf 13221666949) (lf 3473695) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 98966515908636) (lf 99517413499013) (lf 99517413499013)) (node (lf 12685058221) (lf 698136016694919176) (lf 12685058221) (lf 12685058221)) (node (lf 6778560549) (lf 107761266884616) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787531) (lf 3359067) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390292621) (lf 9371810767442782191646) (lf 97318390292621) (lf 97318390292621)) (node (lf 126457260597382) (lf 1130500273023090702) (lf 126457260597382) (lf 126457260597382)) (node (lf 132507057873069) (lf 9002758786880050085908) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 9371648630159615164432) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783057) (lf 9371810776238875213870) (lf 106114751783057) (lf 106114751783057)) (node (lf 5839167571) (lf 13154607172) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587504) (lf 107764488110136) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6715326495144419672198) (lf 86871619387416) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 8855337980866691924032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 1130538758212337712) (lf 2056413) (lf 2056413)) (lf 115457138711704186634616894))) (node (node (node (lf 13355786375) (lf 3359023) (lf 13355786375) (lf 13355786375)) (node (lf 100617059360903) (lf 7822338307344378200092) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575599) (lf 1130512367248523272) (lf 12953575599) (lf 12953575599)) (node (lf 7986864231) (lf 9445615746041636225032) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046280383705464964) (lf 3342697) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026184060971) (lf 9371909846634584522782) (lf 61026184060971) (lf 61026184060971)) (node (lf 110514274869385) (lf 10403086356) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438291503) (lf 9003083046053221351444) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980840614172431630340) (lf 6715398548333900709904) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11289920813158069854226) (lf 8855256909476329340980) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 117112149942421) (lf 17180917883) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662549) (lf 129757942218856) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715094462613) (lf 7527091320773662916632) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526455) (lf 123158187999296) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 1130533261996294212) (lf 6241820749) (lf 6241820749)) (lf 17249067233)))) (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 846763051944411276) (lf 131951596797976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 417835) (lf 9372026965513663807564) (lf 417835) (lf 417835)) (node (lf 17114587295) (lf 1130534363923857512) (lf 17114587295) (lf 17114587295))) (node (node (lf 13490004103) (lf 3375425) (lf 13490004103) (lf 13490004103)) (node (lf 15637881009) (lf 7822194193255813709854) (lf 15637881009) (lf 15637881009)) (node (lf 1153027620231151800) (lf 1130494775330652172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1621353597059760200) (lf 6051207674188580175886) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 711647915559436422) (lf 3359103) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 131404458746023) (lf 7822284272944942678060) (lf 131404458746023) (lf 131404458746023)) (node (lf 7315496973) (lf 16845553686) (lf 7315496973) (lf 7315496973)) (node (lf 70926084202601) (lf 8560181045397803286550) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7822230220957885309060) (lf 100065222246416) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 9371909858729212428340) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 882796796832153638) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 8707908129171172032550) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 4630618117) (lf 4630618117)) (node (lf 29140078338053) (lf 7084324429206577840156) (lf 29140078338053) (lf 29140078338053)) (node (lf 2056347) (lf 117661971955796) (lf 2056347) (lf 2056347)) (node (lf 1990887) (lf 81372987424776) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3342663) (lf 11476787339) (lf 11476787339)) (node (lf 1053937981860438154) (lf 9371756724247253647390) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 954875284611965060) (lf 1130537656284774412) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16040960235) (lf 8707908115977032499214) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035244958226898321416) (lf 8855121781696298680336) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 62125695672337) (lf 139649520484396) (lf 62125695672337) (lf 62125695672337)) (node (lf 5167980561) (lf 1130538756467507222) (lf 5167980561) (lf 5167980561)) (node (lf 132507192107241) (lf 140748495257636) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87421443301511) (lf 1179664) (lf 87421443301511) (lf 87421443301511)) (node (lf 65424767508503) (lf 131953610063926) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843353) (lf 882802294390292528) (lf 1843353) (lf 1843353)) (node (lf 2007273) (lf 9076689904751377694788) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1543577607) (lf 3227941) (lf 1543577607) (lf 1543577607)) (node (lf 1026919682631049348) (lf 98966515908636) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1564735) (lf 1130485978969063432) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 130851011411976) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321394720901) (lf 3408225) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577765) (lf 112160789856286) (lf 130304007577765) (lf 130304007577765)) (node (lf 4899528773) (lf 1130511268139532302) (lf 4899528773) (lf 4899528773)) (node (lf 132507057627309) (lf 8560172037099036901396) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161207443) (lf 86871082516496) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 8855355985369596788782) (lf 11879686289) (lf 11879686289)) (node (lf 16309215443) (lf 15570526312) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 140749837434936) (lf 1990771) (lf 1990771))) (node (node (lf 7896026205551489900678) (lf 7084324427007554584600) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653868811560468630) (lf 112163071557696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 891813891691561016) (lf 2056415) (lf 2056415)) (lf 140203773386943))) (node (node (node (lf 11208417415) (lf 3211569) (lf 11208417415) (lf 11208417415)) (node (lf 12416508069) (lf 117658213859356) (lf 12416508069) (lf 12416508069)) (node (lf 12819292319) (lf 1071941932593037320) (lf 12819292319) (lf 12819292319)) (node (lf 7986798631) (lf 9445795890026731372552) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3244399) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 7822203208151649861676) (lf 25841409253391) (lf 25841409253391)) (node (lf 15638012101) (lf 747682760227078164) (lf 15638012101) (lf 15638012101)) (node (lf 140203907735783) (lf 101165136543766) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525670547) (lf 95667175669776) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 105565196386356) (lf 12282388627) (lf 12282388627)) (node (lf 16443416725) (lf 1130500274499485732) (lf 16443416725) (lf 16443416725)) (node (lf 16443416757) (lf 135255768875116) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268876937) (lf 105563317338136) (lf 10268876937) (lf 10268876937)) (node (lf 1515703) (lf 112163608428616) (lf 1515703) (lf 1515703)) (node (lf 15101304989) (lf 1130537660042870852) (lf 15101304989) (lf 15101304989)) (lf 141304358772929)))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 1204357) (lf 1204357)) (node (lf 8117414155484147122316) (lf 6420178592157042720796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548459) (lf 1736788) (lf 1548459) (lf 1548459)) (node (lf 140752589668572) (lf 1130538761970434152) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 10268778629) (lf 3506497) (lf 10268778629) (lf 10268778629)) (node (lf 1044936280432230564) (lf 95668115193886) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1613893) (lf 1130504670935449612) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 135249460641806) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 783713206178758790) (lf 3506559) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781442908838841073806) (lf 7822320301741961707564) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 792718756635082774) (lf 130306960629957) (lf 130306960629957)) (node (lf 70926084202545) (lf 9445777883324803252246) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 30238650343447) (lf 8855301925681393827856) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322458773) (lf 7822284278442500816950) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761493) (lf 1044926383417786406) (lf 1761493) (lf 1761493)) (node (lf 140204310192311) (lf 8781695110963702595632) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 9463472261) (lf 3391773) (lf 9463472261) (lf 9463472261)) (node (lf 1315106069726666756) (lf 8855211860285916020764) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 4362575917) (lf 131955757547606) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 6124994647185017716744) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957888523) (lf 3211601) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941055082509) (lf 8855256897381701435422) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 698140415144149006) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 8559964871516177481748) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97316510998665) (lf 6641530507245635469328) (lf 97316510998665) (lf 97316510998665)) (node (lf 11216124835161333661712) (lf 100067235512366) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7584096329) (lf 11141341222) (lf 7584096329) (lf 7584096329)) (node (lf 132507192074417) (lf 101166881374256) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118209782161559) (lf 131951059927056) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855638) (lf 116560447045686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761931) (lf 1044931880975925296) (lf 761931) (lf 761931)) (node (lf 1908921) (lf 9445777909713082318918) (lf 1908921) (lf 1908921)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 2617368583) (lf 2617368583)) (node (lf 1324114368627269638) (lf 9371765730346996776988) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8523358271) (lf 747682759421771784) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 7231916385199915925512) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479126669) (lf 3539297) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 117658348077086) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899528713) (lf 1130531059349127182) (lf 4899528713) (lf 4899528713)) (node (lf 8855504637150434525356) (lf 8707754996888236507156) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 29139004465171) (lf 7084324422609508073488) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460881) (lf 131953073193006) (lf 12953460881) (lf 12953460881)) (node (lf 1744981) (lf 15973179502) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 130855037943876) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301653) (lf 94568200896536) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 1572928) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728667) (lf 1071957876786708536) (lf 1728667) (lf 1728667)) (lf 9445881521099197104318))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 7896161312436369653788) (lf 11879637129) (lf 11879637129)) (node (lf 17114325151) (lf 1130538755527983112) (lf 17114325151) (lf 17114325151)) (node (lf 15638257831) (lf 96766418878476) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603750411) (lf 3195253) (lf 25840603750411) (lf 25840603750411)) (node (lf 91276186993368266130636814) (lf 7527082324569524437036) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044945627757707400) (lf 882790749048438804) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773452463) (lf 134150485868566) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525703317) (lf 9371729694952907980816) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 7527172400960118521908) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 891802896575283236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975260759) (lf 140753863966836) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1269787) (lf 109961363914776) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 1638472) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1044943975603830854) (lf 1826911) (lf 1826911)) (lf 1157564758318907584)))) (node (node (node (node (lf 80273610948740) (lf 3195149) (lf 80273610948740) (lf 80273610948740)) (node (lf 105014031999119) (lf 86871887822876) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564843) (lf 1753174) (lf 1564843) (lf 1564843)) (node (lf 876647) (lf 1108016360619688046) (lf 876647) (lf 876647))) (node (node (lf 13490069641) (lf 3195205) (lf 13490069641) (lf 13490069641)) (node (lf 1044936280432214152) (lf 95668115193886) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 11953940561512800755716) (lf 1130512367516958732) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 132506789388489) (lf 7231862345302922264590) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1140973581) (lf 6346364587667236257808) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 1062970472097464516) (lf 1130511268676403222) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722695729) (lf 101166076067876) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47830836371475) (lf 109960827043856) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002839869819446395028) (lf 109963377180726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761433) (lf 1130534359494672422) (lf 1761433) (lf 1761433)) (node (lf 16577896633) (lf 9445804919216218685488) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 10000375941) (lf 3522845) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 8855220867485170778140) (lf 15369347237) (lf 15369347237)) (node (lf 4094009373) (lf 139654083887216) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 8559964864919107715080) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 7822284265248361283614) (lf 59926403915789) (lf 59926403915789)) (node (lf 1468229559387742214) (lf 738675560569667598) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 110016382146554406048989228) (lf 129752305074196) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96766755192972) (lf 85771570872336) (lf 96766755192972) (lf 96766755192972)) (node (lf 132503030849709) (lf 9371765740242601426990) (lf 132503030849709) (lf 132503030849709)) (node (lf 1513271053890715720) (lf 11812167728) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 141303419347121) (lf 129754184122416) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 100615985488007) (lf 85772107743256) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418967) (lf 131953610063926) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608356753915930) (lf 1130534360165761072) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 9445804952201567518828) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 4765048839) (lf 4765048839)) (node (lf 15503581351) (lf 9371810766343270563868) (lf 15503581351) (lf 15503581351)) (node (lf 4228243487) (lf 1130504670667014152) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 7305739390291907379208) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835717) (lf 3211625) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 116558836432926) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 1107970730014720014) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 9445624759837960749076) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074117) (lf 7822194185559232315408) (lf 46730922074117) (lf 46730922074117)) (node (lf 8855301943827497320592) (lf 117659421818926) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12544308438262509879316) (lf 16510050422) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 129755660517446) (lf 2007157) (lf 2007157))) (node (node (lf 1261038683667218452) (lf 98966247473176) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 106115288719541) (lf 9371900858127027437632) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 891820488761327684) (lf 1810525) (lf 1810525)) (lf 70927023743041))) (node (node (node (lf 9740205138888510980100) (lf 3178809) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733513) (lf 117658213859356) (lf 15637733513) (lf 15637733513)) (node (lf 96718788228421268288241712) (lf 1130481581190922252) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16577781959) (lf 6789140486433576091660) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365067) (lf 3162487) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524510375) (lf 98967589650476) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772262603) (lf 1044920335634071572) (lf 15772262603) (lf 15772262603)) (node (lf 1144046262788374702) (lf 7305649325995941199894) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117108525670533) (lf 7822230214356251344912) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325255864357) (lf 112162266251316) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 1071946881670430756) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783987) (lf 7305739405685070168100) (lf 17114783987) (lf 17114783987))) (node (node (lf 1302683) (lf 112160387203096) (lf 1302683) (lf 1302683)) (node (lf 12953526425) (lf 116561923440716) (lf 12953526425) (lf 12953526425)) (node (lf 8523604055) (lf 1130534361642156102) (lf 8523604055) (lf 8523604055)) (lf 3227907))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 10478164998020038606868) (lf 116558433779736) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 499763) (lf 9371900864724097204300) (lf 499763) (lf 499763)) (node (lf 15101321375) (lf 1153059506604736582) (lf 15101321375) (lf 15101321375))) (node (node (lf 9731907719) (lf 3473723) (lf 9731907719) (lf 9731907719)) (node (lf 15637880997) (lf 6641602572536254922782) (lf 15637880997) (lf 15637880997)) (node (lf 141300197695665) (lf 10403020812) (lf 141300197695665) (lf 141300197695665)) (node (lf 13282160193960349040712) (lf 6051198666989325418510) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911371) (lf 3187075) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221903) (lf 100067101294636) (lf 131403519221903) (lf 131403519221903)) (node (lf 42336231399437) (lf 1130537656821645332) (lf 42336231399437) (lf 42336231399437)) (node (lf 70926084202605) (lf 7305739397988488773654) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822230220957885309074) (lf 7527091316375616405520) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 99517816152213) (lf 7896161325630509187124) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650839) (lf 792724804284579878) (lf 16577650839) (lf 16577650839)) (node (lf 17114783927) (lf 8560181053094384680996) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630585349) (lf 3457297) (lf 4630585349) (lf 4630585349)) (node (lf 999903581552459918) (lf 6420241642551826022428) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056371) (lf 139654083887216) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 78074452492296) (lf 1925349) (lf 1925349))) (node (node (lf 5033287691) (lf 3227975) (lf 5033287691) (lf 5033287691)) (node (lf 15772000427) (lf 98966650126366) (lf 15772000427) (lf 15772000427)) (node (lf 125908377247941) (lf 1071941932861472780) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908937) (lf 9076536752677232869390) (lf 1908937) (lf 1908937))) (node (node (lf 1140957193) (lf 7526956208386795044880) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446959) (lf 9371900847131911159852) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062970472097415308) (lf 1130533258909286422) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 70926084153393) (lf 130852890460196) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 84023517546408279848181766) (lf 116557896908816) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424767508531) (lf 112162400469046) (lf 65424767508531) (lf 65424767508531)) (node (lf 1745049) (lf 1153012774474874918) (lf 1745049) (lf 1745049)) (node (lf 17248985321) (lf 8560181064089500958776) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 13221798021) (lf 3490079) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 7822230220953321111580) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058205) (lf 1130481580922486792) (lf 12685058205) (lf 12685058205)) (node (lf 15906709733) (lf 108860778528776) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049483) (lf 3391835) (lf 95118293049483) (lf 95118293049483)) (node (lf 130304007577771) (lf 109961766567966) (lf 130304007577771) (lf 130304007577771)) (node (lf 1035945575462789254) (lf 828747553117241358) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 130307900154029) (lf 9445480644649884631060) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 6715326490739862650896) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607919) (lf 109962840309806) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 16845930564) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837104) (lf 108863999754296) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7895918115861830975622) (lf 8855148807692109463576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925142) (lf 109964048269376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 1153018272033013808) (lf 1810587) (lf 1810587)) (lf 115457138711704186097745982))) (node (node (node (lf 10134610055) (lf 3408175) (lf 10134610055) (lf 10134610055)) (node (lf 127005875364007) (lf 8855355975473992138780) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575583) (lf 1044920334828765192) (lf 12953575583) (lf 12953575583)) (node (lf 7449927751) (lf 9076689871766028861448) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980976582794) (lf 3195245) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941189316623) (lf 131951999451166) (lf 26941189316623) (lf 26941189316623)) (node (lf 15638012103) (lf 16845537300) (lf 15638012103) (lf 15638012103)) (node (lf 13503521126143666995246) (lf 9445804903823055896596) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 86321931657363) (lf 7084333429808762830864) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282405043) (lf 100067638165556) (lf 12282405043) (lf 12282405043)) (node (lf 14832803989) (lf 17181925504) (lf 14832803989) (lf 14832803989)) (node (lf 16443662517) (lf 130857453863016) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268893333) (lf 100065759117336) (lf 10268893333) (lf 10268893333)) (node (lf 106115288719513) (lf 131954281152576) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820701) (lf 1071964473856475204) (lf 6241820701) (lf 6241820701)) (lf 17249067201)))) (node (node (node (node (lf 1161938600137375748) (lf 3178761) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 990878240020267148) (lf 9372026936926361485336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 94905178124558540946620442) (lf 139651667968076) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843297) (lf 1099005862830047336) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432581) (lf 3408193) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637815433) (lf 8855211861385427648542) (lf 15637815433) (lf 15637815433)) (node (lf 1153027620231151792) (lf 792718755963994124) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1621357445551800392) (lf 8781325797102559870990) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 783705509597364358) (lf 3383707) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403384938639) (lf 105564659515436) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 738675561106538518) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211049) (lf 8781541974282720559126) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 9371765723749927010320) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 131953475846196) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 1130511269750145062) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 8707691961886615994416) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 7379472334386467536924) (lf 55528894341157) (lf 55528894341157)) (node (lf 9224227824150015983770) (lf 131955623329876) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990891) (lf 7305577260705321746440) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3244363) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 7084369466302363254814) (lf 1417261) (lf 1417261)) (node (lf 1026932878649892996) (lf 1107970729880502284) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15906726059) (lf 6493929535256949604372) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 83572547584016) (lf 79724190736521) (lf 79724190736521)) (node (lf 62126769446929) (lf 7084360467899201519662) (lf 62126769446929) (lf 62126769446929)) (node (lf 7584096333) (lf 1153059503383511062) (lf 7584096333) (lf 7584096333)) (node (lf 141303419363565) (lf 96768163708966) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615985504407) (lf 139647641436176) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633258007) (lf 1490998) (lf 65424633258007) (lf 65424633258007)) (node (lf 1646745) (lf 1130511270421233712) (lf 1646745) (lf 1646745)) (node (lf 2007225) (lf 9445624786226239815748) (lf 2007225) (lf 2007225)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 2617319431) (lf 2617319431)) (node (lf 1368103) (lf 9371756723147742019612) (lf 1368103) (lf 1368103)) (node (lf 4362592311) (lf 10402988040) (lf 4362592311) (lf 4362592311)) (node (lf 15906676933) (lf 135249057988616) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743109) (lf 3440993) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915728511117) (lf 7822338308443889827870) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259987013) (lf 891797947900542990) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497500845) (lf 9076680871163843870740) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 9371657637358869921808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 112161863598126) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 16846225512) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 108864805060676) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551422750854) (lf 7527046284777389129752) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 116561118134336) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 1130512370469748792) (lf 1826971) (lf 1826971)) (lf 9445881521099734106334))) (node (node (node (lf 13355901063) (lf 3244337) (lf 13355901063) (lf 13355901063)) (node (lf 11208532105) (lf 131951865233436) (lf 11208532105) (lf 11208532105)) (node (lf 17114325175) (lf 1130534357481406472) (lf 17114325175) (lf 17114325175)) (node (lf 6912794663) (lf 78074720927756) (lf 6912794663) (lf 6912794663))) (node (node (lf 17043571204107) (lf 3285391) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026049810447) (lf 8855220876281263800364) (lf 61026049810447) (lf 61026049810447)) (node (lf 13490495625) (lf 1130494775867523092) (lf 13490495625) (lf 13490495625)) (node (lf 132507192058031) (lf 108861718052886) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 7822203192758487072784) (lf 117110136283283) (lf 117110136283283)) (node (lf 16308953267) (lf 7896071253637961613364) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 828752501791981604) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 135255903092846) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12416393365) (lf 8855301930079440338968) (lf 12416393365) (lf 12416393365)) (node (lf 12416639129) (lf 8855355999663247949896) (lf 12416639129) (lf 12416639129)) (node (lf 14832804045) (lf 1107993270875504708) (lf 14832804045) (lf 14832804045)) (lf 17248952545)))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 1138823) (lf 1138823)) (node (lf 1302559) (lf 6641539521041959993372) (lf 1302559) (lf 1302559)) (node (lf 1548443) (lf 139652204838996) (lf 1548443) (lf 1548443)) (node (lf 843877) (lf 1130534364192292972) (lf 843877) (lf 843877))) (node (node (lf 13490004101) (lf 3522881) (lf 13490004101) (lf 13490004101)) (node (lf 1044931881714614408) (lf 7822203200455068467230) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 46734412161093) (lf 882790748511567884) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908967) (lf 140747018862606) (lf 1908967) (lf 1908967))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 112161729380396) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 1130500273559961622) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210993) (lf 9445804904922567524374) (lf 7584210993) (lf 7584210993))) (node (node (lf 47830836387863) (lf 105562780467216) (lf 47830836387863) (lf 47830836387863)) (node (lf 6936804533563976614036) (lf 8855301946572114755638) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843415) (lf 1130531060959739942) (lf 1843415) (lf 1843415)) (node (lf 9372058511608756486326) (lf 9445777897618454413360) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 10000343173) (lf 3440925) (lf 10000343173) (lf 10000343173)) (node (lf 1315106070263537668) (lf 94568469331996) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 4362575901) (lf 139652339056726) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 6789077433839769534472) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957921293) (lf 3244369) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416805) (lf 100066161770526) (lf 59926672416805) (lf 59926672416805)) (node (lf 47833655336967) (lf 1130485979371716622) (lf 47833655336967) (lf 47833655336967)) (node (lf 1941613) (lf 90169885884436) (lf 1941613) (lf 1941613))) (node (node (lf 792713258540826760) (lf 6715317483540607893520) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879702701) (lf 7822239238048180518958) (lf 11879702701) (lf 11879702701)) (node (lf 6510157841) (lf 16845684774) (lf 6510157841) (lf 6510157841)) (node (lf 141303419363505) (lf 107763951239216) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 100615985488019) (lf 9372026932528314974224) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 8855401025763917086774) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007709) (lf 1130531061630828592) (lf 1007709) (lf 1007709)) (node (lf 1153056760913526968) (lf 8781713156148537688168) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4764852231) (lf 3211559) (lf 4764852231) (lf 4764852231)) (node (lf 1324114369164140550) (lf 105563585773596) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 4228309039) (lf 1130494775062216712) (lf 4228309039) (lf 4228309039)) (node (lf 15369543845) (lf 7305703361494888349704) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552868493) (lf 3309923) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 131951999451166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259986953) (lf 1071941932995690510) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080994218401956012) (lf 8781541973183208931348) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46731190509587) (lf 7379472327789397770256) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174817457) (lf 1425454) (lf 16174817457) (lf 16174817457)) (node (lf 64327135043605) (lf 16846274670) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 135253084520516) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301641) (lf 95667712540696) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953542169) (lf 139650862661696) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056395) (lf 1130534360702631992) (lf 2056395) (lf 2056395)) (lf 9408965512754617893054))) (node (node (node (lf 40133852274697) (lf 3359031) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637815463) (lf 8855392004271011168284) (lf 15637815463) (lf 15637815463)) (node (lf 1581121) (lf 1153006725885853704) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 108861046964236) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750407) (lf 3277173) (lf 25840603750407) (lf 25840603750407)) (node (lf 91277957880799342247591950) (lf 98967589650476) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7181279307) (lf 1130511268542185492) (lf 7181279307) (lf 7181279307)) (node (lf 1144046262788374758) (lf 135249997512726) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516071190661) (lf 6715425569931664982032) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579237) (lf 109963242962996) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 1130512369127571492) (lf 1761367) (lf 1761367)) (node (lf 69826975031351) (lf 140753998184566) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 237595) (lf 112160387203096) (lf 237595) (lf 237595)) (node (lf 12416622745) (lf 139651399532616) (lf 12416622745) (lf 12416622745)) (node (lf 6510338135) (lf 1130531063107223622) (lf 6510338135) (lf 6510338135)) (lf 3162371)))) (node (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (node (lf 122606218043535) (lf 7822131141761518780444) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564827) (lf 139652339056726) (lf 1564827) (lf 1564827)) (node (lf 942183) (lf 1130538762373087342) (lf 942183) (lf 942183))) (node (node (lf 13490135177) (lf 3293509) (lf 13490135177) (lf 13490135177)) (node (lf 1400875) (lf 9371729702649489375262) (lf 1400875) (lf 1400875)) (node (lf 11953940565910847266820) (lf 1044920335097200652) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1908965) (lf 7305649321597894688782) (lf 1908965) (lf 1908965))) (node (node (lf 26939175854089) (lf 6641512492847125954576) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622125) (lf 131952938975276) (lf 35737416622125) (lf 35737416622125)) (node (lf 990904631520952460) (lf 891797948437413910) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8657969261) (lf 107763145932836) (lf 8657969261) (lf 8657969261))) (node (node (lf 47832447049751) (lf 109960827043856) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857884217955877012) (lf 8855337975369133785142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843413) (lf 1098969578946330662) (lf 1843413) (lf 1843413)) (node (lf 2105591) (lf 7305793459875714990136) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11074117765) (lf 3359007) (lf 11074117765) (lf 11074117765)) (node (lf 12148056197) (lf 95667980976156) (lf 12148056197) (lf 12148056197)) (node (lf 12953559221) (lf 96767426125872) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 8707538817509052563464) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017453136398098436) (lf 3424599) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90671650296583557193433100) (lf 7896071241543333707806) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 127008023060679) (lf 747682759824424974) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429734148749316948012) (lf 135249863294996) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 96766755192968) (lf 7822122127965194256400) (lf 96766755192968) (lf 96766755192968)) (node (lf 12953460911) (lf 105564793733166) (lf 12953460911) (lf 12953460911)) (node (lf 1513271052548505616) (lf 16845766704) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 141303419314353) (lf 130853695766576) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 118208171532423) (lf 85772107743256) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015642742935) (lf 9372026953419035902006) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827037) (lf 1098975076504469552) (lf 1827037) (lf 1827037)) (lf 2056427))) (node (node (node (lf 9597689991) (lf 3326247) (lf 9597689991) (lf 9597689991)) (node (lf 12282290311) (lf 7527172387765978988572) (lf 12282290311) (lf 12282290311)) (node (lf 8523341871) (lf 882790748243132424) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 8560117987306438590472) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552966797) (lf 3228009) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 9371900839435329765406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028745) (lf 1130538755930636302) (lf 7047028745) (lf 7047028745)) (node (lf 69826572574827) (lf 8707908119275567382548) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801155093) (lf 8855211853688846254096) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 131953073193006) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 16509788278) (lf 14295916741) (lf 14295916741)) (node (lf 1675403390463148084) (lf 130855172161606) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 1261038683667218440) (lf 7896017195049270280216) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12416639157) (lf 8855401031261475225664) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 1130512371275055172) (lf 6510321749) (lf 6510321749)) (lf 70927023611969))) (node (node (node (lf 9740205143286557491204) (lf 3211577) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589989) (lf 9371909845535072895004) (lf 12416589989) (lf 12416589989)) (node (lf 11806492703664705601592) (lf 698139315498287116) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 6789194529629104635916) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 3252619) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524510351) (lf 9371756731943835041836) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 1130531059751780372) (lf 13758980235) (lf 13758980235)) (node (lf 1144046262788341934) (lf 8560027923010472411158) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117110136348821) (lf 8855247882485865283600) (lf 117110136348821) (lf 117110136348821)) (node (lf 64325255864341) (lf 117659824472116) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134471) (lf 1130534359360454692) (lf 14430134471) (lf 14430134471)) (node (lf 16577880279) (lf 8560118002699601379364) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269907) (lf 9371864807339775852568) (lf 1269907) (lf 1269907)) (node (lf 1581241) (lf 131955086458956) (lf 1581241) (lf 1581241)) (node (lf 6376054815) (lf 1098987171132375110) (lf 6376054815) (lf 6376054815)) (lf 3260675))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 10478164998020038606860) (lf 8855401009271242670104) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1007677) (lf 117661435084876) (lf 1007677) (lf 1007677)) (node (lf 17114587351) (lf 1130533264412213352) (lf 17114587351) (lf 17114587351))) (node (node (lf 110510650499207) (lf 3506491) (lf 110510650499207) (lf 110510650499207)) (node (lf 15637717129) (lf 7084324430306089467934) (lf 15637717129) (lf 15637717129)) (node (lf 869299194305118384) (lf 738675560435449868) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1621357445551800420) (lf 9445399576558056931342) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 96217938911367) (lf 3219847) (lf 96217938911367) (lf 96217938911367)) (node (lf 96218744414351) (lf 9371765739143089799212) (lf 96218744414351) (lf 96218744414351)) (node (lf 7315497029) (lf 1130538756333289492) (lf 7315497029) (lf 7315497029)) (node (lf 7584211053) (lf 7305793441184017317910) (lf 7584211053) (lf 7584211053))) (node (node (lf 7822230218758660702340) (lf 100065222246416) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573477) (lf 116560312827956) (lf 134702322573477) (lf 134702322573477)) (node (lf 118211661586583) (lf 1130500274633703462) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 8707908128071660404772) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409392645) (lf 3277077) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140077751713934) (lf 6641602571436743295004) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1400987) (lf 2080894) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 9445372551661757775880) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3260743) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 8855247890182446678046) (lf 11745452171) (lf 11745452171)) (node (lf 117111747289221) (lf 1130534357749841932) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449976939) (lf 9445525677347623534606) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288473613) (lf 83572547584016) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605713) (lf 117659287601196) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510190665) (lf 1130534358420930582) (lf 6510190665) (lf 6510190665)) (node (lf 7584161841) (lf 134151425392676) (lf 7584161841) (lf 7584161841))) (node (node (lf 87421443301523) (lf 117657408552976) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772698647) (lf 9371864823832450269238) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843401) (lf 1153059504457252902) (lf 1843401) (lf 1843401)) (node (lf 2105589) (lf 9445777902016500924472) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1105927) (lf 3178789) (lf 1105927) (lf 1105927)) (node (lf 125905692565637) (lf 7896017197248293535772) (lf 125905692565637) (lf 125905692565637)) (node (lf 12684992669) (lf 698139315229851656) (lf 12684992669) (lf 12684992669)) (node (lf 15638241477) (lf 127552476479496) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093899) (lf 3318163) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739125925) (lf 109961766567966) (lf 130303739125925) (lf 130303739125925)) (node (lf 126458200121478) (lf 1130504671069667342) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507057823949) (lf 7305703368091958116372) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161191059) (lf 7526983229984559317008) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849681) (lf 109962840309806) (lf 132503030849681) (lf 132503030849681)) (node (lf 16309199059) (lf 13288824902) (lf 16309199059) (lf 16309199059)) (node (lf 1153054011731804336) (lf 129754720993336) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7896026205551489900690) (lf 86871619387416) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076626847213796245654) (lf 112163071557696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 882806692436803640) (lf 1827027) (lf 1827027)) (lf 115457101795695841518534718))) (node (node (node (lf 11208351879) (lf 3457327) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981531652230) (lf 112160655638556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 17114341567) (lf 1130531058946473992) (lf 17114341567) (lf 17114341567)) (node (lf 7449927719) (lf 9445624753240890982408) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980775231620) (lf 3244397) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060967) (lf 9372026940224896368670) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512009) (lf 738675560972320788) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735787) (lf 9445840932620074926100) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516071190675) (lf 7379481334988652527632) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 9371765743541136310324) (lf 12148170899) (lf 12148170899)) (node (lf 16443416773) (lf 747687708499165220) (lf 16443416773) (lf 16443416773)) (node (lf 16443547861) (lf 135255500439656) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094462601) (lf 8855256894083166552088) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 9372026958916594040896) (lf 12953526455) (lf 12953526455)) (node (lf 6241755165) (lf 1130534361507938372) (lf 6241755165) (lf 6241755165)) (lf 141304358904033)))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1106053) (lf 1106053)) (node (lf 990895282651873428) (lf 139648178307096) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1564861) (lf 117661971955796) (lf 1564861) (lf 1564861)) (node (lf 1585337444088922204) (lf 1130537662458789992) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 9731907717) (lf 3440961) (lf 9731907717) (lf 9731907717)) (node (lf 15637880969) (lf 94568603549726) (lf 15637880969) (lf 15637880969)) (node (lf 1153027620231119024) (lf 1130500272888872972) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1621357445551784008) (lf 90169483231246) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 783713206245908618) (lf 3408255) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 7010555477762724118670) (lf 7527172396562072010796) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871749) (lf 747682760361295894) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856913457) (lf 8707908120375079010326) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 17044108140563) (lf 105562780467216) (lf 17044108140563) (lf 17044108140563)) (node (lf 103915996881045) (lf 139650057355316) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255893) (lf 891803996086911014) (lf 15101255893) (lf 15101255893)) (node (lf 140204310323415) (lf 7305793455477668479024) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630683653) (lf 3490073) (lf 4630683653) (lf 4630683653)) (node (lf 1315079681447600132) (lf 7527046286976412385308) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1548349) (lf 9372026969911710318676) (lf 1548349) (lf 1548349)) (node (lf 133056612319460) (lf 8559955857719852957704) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 7453250302387237781643) (lf 3342667) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 100066161770526) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026937276696404100) (lf 1130538755796418572) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040943819) (lf 7231799298206673846292) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316511015053) (lf 6346382602065745772560) (lf 97316511015053) (lf 97316511015053)) (node (lf 11216124826914795126800) (lf 7084369475098456277038) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510190609) (lf 11007123492) (lf 6510190609) (lf 6510190609)) (node (lf 132507192107185) (lf 135251071254566) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118208171548823) (lf 116557896908816) (lf 118208171548823) (lf 118208171548823)) (node (lf 65424633159703) (lf 139650191573046) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008923978503880856) (lf 891809493645049904) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2105577) (lf 9003056050843736145988) (lf 2105577) (lf 2105577)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 4764803079) (lf 4764803079)) (node (lf 1324087980348203014) (lf 100066027552796) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 4362592303) (lf 16845438984) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 140746616209416) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787525) (lf 3490145) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577741) (lf 112160789856286) (lf 130304007577741) (lf 130304007577741)) (node (lf 40136939708425) (lf 1130512367651176462) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994218402152652) (lf 9445615752638705991700) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1220629) (lf 6420241635954756255760) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 116559910174766) (lf 132504104607917) (lf 132504104607917)) (node (lf 16309182611) (lf 15838961772) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 127556503011396) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 117660629778496) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 1130531062167699512) (lf 1728715) (lf 1728715)) (lf 9445881521099734106302))) (node (node (node (lf 13356032135) (lf 3309873) (lf 13356032135) (lf 13356032135)) (node (lf 15637733541) (lf 1277980) (lf 15637733541) (lf 15637733541)) (node (lf 12819226783) (lf 1098963530357309448) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 6051171644292049518604) (lf 16040927463) (lf 16040927463))) (node (node (lf 17043571204103) (lf 3342703) (lf 17043571204103) (lf 17043571204103)) (node (lf 34637770711055) (lf 95669054717996) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595131529) (lf 792718756500865044) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203907735727) (lf 127553416003606) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86321931657349) (lf 8855220860888101011472) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308920467) (lf 105565196386356) (lf 16308920467) (lf 16308920467)) (node (lf 121510330671253) (lf 1130504672546062372) (lf 121510330671253) (lf 121510330671253)) (node (lf 1103514964915290292) (lf 140753461313646) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12416393353) (lf 105563317338136) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 117661166649416) (lf 12953526453) (lf 12953526453)) (node (lf 14832803997) (lf 1130538759554515012) (lf 14832803997) (lf 14832803997)) (lf 17248952513)))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399830) (lf 6715326497336932417564) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056381) (lf 123159664394326) (lf 2056381) (lf 2056381)) (node (lf 876645) (lf 1130537662727225452) (lf 876645) (lf 876645))) (node (node (lf 10268844169) (lf 3547567) (lf 10268844169) (lf 10268844169)) (node (lf 1044936279761125512) (lf 7895990176750040891422) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 46734143692805) (lf 1130511268005314572) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638257865) (lf 6125057700878335901710) (lf 15638257865) (lf 15638257865))) (node (node (lf 9346855575561) (lf 5756068777307456864272) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 7822338316140471222316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 1130504671606538262) (lf 130305886822541) (lf 130305886822541)) (node (lf 70926084186217) (lf 91270471270436) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 47832447000599) (lf 9371810759746200797200) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424759972) (lf 105565330604086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255833) (lf 1130533259983028262) (lf 15101255833) (lf 15101255833)) (node (lf 17249001717) (lf 8781713125362212110384) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 11074084997) (lf 3473693) (lf 11074084997) (lf 11074084997)) (node (lf 12148121765) (lf 9371720694350722990108) (lf 12148121765) (lf 12148121765)) (node (lf 4094074925) (lf 131956428636256) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 7231799291609604079624) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957888517) (lf 3391829) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926672416781) (lf 9371765731446508404766) (lf 59926672416781) (lf 59926672416781)) (node (lf 1468229558448218118) (lf 10403037198) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 62129722466349) (lf 101165002326036) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 79724123619464) (lf 7084252365015470014480) (lf 79724123619464) (lf 79724123619464)) (node (lf 106114751783085) (lf 8855256906177794457646) (lf 106114751783085) (lf 106114751783085)) (node (lf 7583899665) (lf 11811553307) (lf 7583899665) (lf 7583899665)) (node (lf 141303419347177) (lf 108863462883376) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118208171532435) (lf 139647641436176) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107859607) (lf 117659958689846) (lf 101717107859607) (lf 101717107859607)) (node (lf 761883) (lf 1130533260654116912) (lf 761883) (lf 761883)) (node (lf 1040507) (lf 9445795942803289505896) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2617434119) (lf 3227943) (lf 2617434119) (lf 2617434119)) (node (lf 12282355879) (lf 7822284264148849655836) (lf 12282355879) (lf 12282355879)) (node (lf 4228309023) (lf 792718755695558664) (lf 4228309023) (lf 4228309023)) (node (lf 9003074085041038983332) (lf 9445525674049088651272) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049477) (lf 3342691) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 1294366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028805) (lf 1130534357884059662) (lf 7047028805) (lf 7047028805)) (node (lf 1067481769849749676) (lf 9002902902068126203924) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 29139004497941) (lf 7527046280379342618640) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686353) (lf 139649654702126) (lf 16174686353) (lf 16174686353)) (node (lf 12544308438262509879364) (lf 16846323828) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880243) (lf 140750642741316) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 95667712540696) (lf 31337759285257) (lf 31337759285257)) (node (lf 1405154423445291032) (lf 8855392024062220468288) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1663131) (lf 1130537659237564472) (lf 1663131) (lf 1663131)) (lf 2105473))) (node (node (node (lf 9739988966106397196292) (lf 3424567) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 116558702215196) (lf 12416508041) (lf 12416508041)) (node (lf 70922862534705) (lf 1153059502443986952) (lf 70922862534705) (lf 70922862534705)) (node (lf 16040911047) (lf 129751768203276) (lf 16040911047) (lf 16040911047))) (node (node (lf 81604190059559036492267526) (lf 3309941) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169870) (lf 7822230229749414133804) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167996939) (lf 891797948303196180) (lf 5167996939) (lf 5167996939)) (node (lf 9372026984762366017710) (lf 140747555733526) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136316053) (lf 7084360451406527102992) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638579221) (lf 7822320306140008218676) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426780905495) (lf 1044925283906158628) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086116386390070) (lf 6789194542823244169252) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 253979) (lf 7896125281440327368728) (lf 253979) (lf 253979)) (node (lf 1515701) (lf 131954818023496) (lf 1515701) (lf 1515701)) (node (lf 8523620447) (lf 1130533262130511942) (lf 8523620447) (lf 8523620447)) (lf 3195139)))) (node (node (node (node (lf 872488965) (lf 3162383) (lf 872488965) (lf 872488965)) (node (lf 855771350710796430) (lf 8855148809891132719132) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056383) (lf 131956428636256) (lf 2056383) (lf 2056383)) (node (lf 942187) (lf 1130538762775740532) (lf 942187) (lf 942187))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154485291) (lf 6715425577628246376478) (lf 3154485291) (lf 3154485291)) (node (lf 117111747322053) (lf 1130531059214909452) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175145161) (lf 8560027918612425900046) (lf 16175145161) (lf 16175145161))) (node (node (lf 1140973577) (lf 6715299469142098378768) (lf 1140973577) (lf 1140973577)) (node (lf 26941189365777) (lf 1409068) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062962225558880396) (lf 1130512368188047382) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 70926084186161) (lf 108862657576996) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 84022336846697872777953286) (lf 9371846788543219826704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002857885867424645268) (lf 109963377180726) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101239449) (lf 1130537658029604902) (lf 15101239449) (lf 15101239449)) (node (lf 17249001657) (lf 8560172056890246201400) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 13221601413) (lf 3408159) (lf 13221601413) (lf 13221601413)) (node (lf 15369412773) (lf 9371729701549977747484) (lf 15369412773) (lf 15369412773)) (node (lf 12953559213) (lf 698134917183275016) (lf 12953559213) (lf 12953559213)) (node (lf 7852564549) (lf 9076473698983914684424) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321394720907) (lf 3490135) (lf 86321394720907) (lf 86321394720907)) (node (lf 90673421238059478307651620) (lf 8855301933377975222302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 126458200129735) (lf 1130494775464869902) (lf 126458200129735) (lf 126458200129735)) (node (lf 13429734148748914294828) (lf 140747421515796) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 96766755176584) (lf 8855139796094808195088) (lf 96766755176584) (lf 96766755176584)) (node (lf 11879702673) (lf 7822284274044454305838) (lf 11879702673) (lf 11879702673)) (node (lf 1513271053890682896) (lf 12349300792) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 1153054011731837160) (lf 135251742343216) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118209782210711) (lf 6641539518842936737816) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 139650191573046) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 1130537658700693552) (lf 1810643) (lf 1810643)) (lf 70927023792239))) (node (node (node (lf 10134560903) (lf 3375405) (lf 10134560903) (lf 10134560903)) (node (lf 15503646887) (lf 109961632350236) (lf 15503646887) (lf 15503646887)) (node (lf 8523341855) (lf 1130511267736879112) (lf 8523341855) (lf 8523341855)) (node (lf 7047274567) (lf 8707745983091911983112) (lf 7047274567) (lf 7047274567))) (node (node (lf 6346382602072256233604) (lf 3260777) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 8855401012569777553438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512069) (lf 698140415546802196) (lf 13490512069) (lf 13490512069)) (node (lf 69826572574767) (lf 9003056024455457079316) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004465157) (lf 94567664025616) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691421747) (lf 139649654702126) (lf 3691421747) (lf 3691421747)) (node (lf 14295916693) (lf 16846340214) (lf 14295916693) (lf 14295916693)) (node (lf 13724904574675183108148) (lf 135253218738246) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1261038683667202056) (lf 98966247473176) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 101717107974297) (lf 117660629778496) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321741) (lf 1044942876092203076) (lf 6510321741) (lf 6510321741)) (lf 70926084087873))) (node (node (node (lf 9740205143287027277830) (lf 3277113) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879620745) (lf 131951865233436) (lf 11879620745) (lf 11879620745)) (node (lf 11806492703664705601584) (lf 1130484879725854732) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15503777959) (lf 8707691942095406694412) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 3277175) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403519221931) (lf 100067101294636) (lf 131403519221931) (lf 131403519221931)) (node (lf 128656552321162) (lf 1130533258775068692) (lf 128656552321162) (lf 128656552321162)) (node (lf 1144045712696983726) (lf 7305658333195195957270) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283269) (lf 98965710602256) (lf 117110136283269) (lf 117110136283269)) (node (lf 64324987297813) (lf 131953475846196) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134423) (lf 1098968479434702884) (lf 14430134423) (lf 14430134423)) (node (lf 16577880247) (lf 8707691955289546227748) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269899) (lf 131951596797976) (lf 1269899) (lf 1269899)) (node (lf 12953526425) (lf 1671244) (lf 12953526425) (lf 12953526425)) (node (lf 8523603999) (lf 1130537660177088582) (lf 8523603999) (lf 8523603999)) (lf 3293443))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 85837127663780156267462668) (lf 117657945423896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516139) (lf 9371909871923351961676) (lf 516139) (lf 516139)) (node (lf 14967038111) (lf 1071984265065775208) (lf 14967038111) (lf 14967038111))) (node (node (lf 10268778631) (lf 3350935) (lf 10268778631) (lf 10268778631)) (node (lf 12416589961) (lf 94568603549726) (lf 12416589961) (lf 12416589961)) (node (lf 9445602264933595545776) (lf 747682759690207244) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13282160193960349040712) (lf 82472901722126) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 6420178585566483398790) (lf 3416479) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 105564659515436) (lf 131403384971407) (lf 131403384971407)) (node (lf 5167947789) (lf 10403102742) (lf 5167947789) (lf 5167947789)) (node (lf 62129856946225) (lf 8560172038198548529174) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822230220957683957892) (lf 7822239221555506102288) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447589) (lf 117659824472116) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 1130504672680280102) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 9445777891021384646692) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483134469) (lf 3162391) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 6715389547731715719196) (lf 1351717) (lf 1351717)) (node (lf 2056363) (lf 8855401042256591503444) (lf 2056363) (lf 2056363)) (node (lf 1925351) (lf 5534689829625983565832) (lf 1925351) (lf 1925351))) (node (node (lf 13624254603) (lf 3293511) (lf 13624254603) (lf 13624254603)) (node (lf 15772016811) (lf 98966650126366) (lf 15772016811) (lf 15772016811)) (node (lf 1026937276964864197) (lf 1098963530625744908) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7449960523) (lf 9445561706144642564110) (lf 7449960523) (lf 7449960523))) (node (node (lf 3288473609) (lf 7822104113566684741648) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 131952938975276) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583932489) (lf 1130537656955863062) (lf 7583932489) (lf 7583932489)) (node (lf 8657969201) (lf 135250937036836) (lf 8657969201) (lf 8657969201))) (node (node (lf 100615582834835) (lf 131951059927056) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424767508519) (lf 117659958689846) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101141145) (lf 1130504673351368752) (lf 15101141145) (lf 15101141145)) (node (lf 17248985273) (lf 9002902928456405270596) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 1006706695) (lf 1006706695)) (node (lf 125906229436549) (lf 8855247889082935050268) (lf 125906229436549) (lf 125906229436549)) (node (lf 864795044384964764) (lf 1130484879457419272) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15638241445) (lf 129751499767816) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 3375457) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318390243469) (lf 9371846796239801221150) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 882790748645785614) (lf 1646665) (lf 1646665)) (node (lf 132507057823917) (lf 7305793440084505690132) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 86871082516496) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 7822338317239982850094) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 16845946950) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011597586608) (lf 135252279214136) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 7896026202252887867526) (lf 6641602569237720039448) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 7822338327135587500096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 1130511270958104632) (lf 1827019) (lf 1827019)) (lf 141304358953199))) (node (node (node (lf 13355835527) (lf 3178801) (lf 13355835527) (lf 13355835527)) (node (lf 11879637157) (lf 116558702215196) (lf 11879637157) (lf 11879637157)) (node (lf 12819292335) (lf 1130533257969762312) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 9445777875628221857800) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980976582788) (lf 3162479) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61026184060943) (lf 139648580960286) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147913) (lf 1130493676355878932) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192090799) (lf 90170020102166) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626131) (lf 7527055287578597376016) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308936883) (lf 7527136372163099492404) (lf 16308936883) (lf 16308936883)) (node (lf 14295802005) (lf 792723704772952100) (lf 14295802005) (lf 14295802005)) (node (lf 16443547829) (lf 140753058660456) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893321) (lf 100065759117336) (lf 10268893321) (lf 10268893321)) (node (lf 12416639129) (lf 139650862661696) (lf 12416639129) (lf 12416639129)) (node (lf 15101305037) (lf 1098986071620747332) (lf 15101305037) (lf 15101305037)) (lf 141304358904001)))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 1138821) (lf 1138821)) (node (lf 990895282651873420) (lf 6346391615862070296604) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548467) (lf 131955623329876) (lf 1548467) (lf 1548467)) (node (lf 17248821471) (lf 1108013062084804712) (lf 17248821471) (lf 17248821471))) (node (node (lf 110510650499205) (lf 3473729) (lf 110510650499205) (lf 110510650499205)) (node (lf 828759099600830600) (lf 9371720695450234617886) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1153027620096901296) (lf 828747552983023628) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16175145191) (lf 96766553096206) (lf 16175145191) (lf 16175145191))) (node (node (lf 783713206245908614) (lf 3441023) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8781505959783715651750) (lf 109962706092076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 1130494776001740822) (lf 112713566560397) (lf 112713566560397)) (node (lf 8657969263) (lf 8781695096670051434518) (lf 8657969263) (lf 8657969263))) (node (node (lf 17044108140551) (lf 7822284257551779889168) (lf 17044108140551) (lf 17044108140551)) (node (lf 134702859460773) (lf 105565330604086) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430150857) (lf 1130512369261789222) (lf 14430150857) (lf 14430150857)) (node (lf 140204310323383) (lf 8707908134668730171440) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4630814725) (lf 3375389) (lf 4630814725) (lf 4630814725)) (node (lf 1315106070263595045) (lf 94568469331996) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 4362575925) (lf 139652204838996) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 9445399573259522048008) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3178833) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 7822239229252087496734) (lf 59926403964965) (lf 59926403964965)) (node (lf 1026937276964839556) (lf 698139315632504846) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040943787) (lf 7305586274501646270484) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015049) (lf 6420169578360718196752) (lf 97316511015049) (lf 97316511015049)) (node (lf 11216124835161333678096) (lf 7379517380278345973806) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7583932433) (lf 16845668388) (lf 7583932433) (lf 7583932433)) (node (lf 141303419363561) (lf 140748629475366) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615582834823) (lf 9371900831738748370960) (lf 100615582834823) (lf 100615582834823)) (node (lf 93694038668630720082395158) (lf 8855392018564662329398) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761939) (lf 1130512369932877872) (lf 761939) (lf 761939)) (node (lf 2105529) (lf 9003056051943247773766) (lf 2105529) (lf 2105529)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 1543626759) (lf 1543626759)) (node (lf 1324114369164197927) (lf 100066027552796) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 4362592287) (lf 738675560167014408) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 7305658325498614562824) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293082253) (lf 3514795) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884133) (lf 116558836432926) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047028807) (lf 1044920335231418382) (lf 7047028807) (lf 7047028807)) (node (lf 1080994218402152620) (lf 8560181044298291658772) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 46730922074131) (lf 6641602564839673528336) (lf 46730922074131) (lf 46730922074131)) (node (lf 132503030833297) (lf 117659421818926) (lf 132503030833297) (lf 132503030833297)) (node (lf 1089988771796639890) (lf 16846258284) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16443662547) (lf 129755526299716) (lf 16443662547) (lf 16443662547))) (node (node (lf 13745439023113) (lf 8855211858086892765208) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772813337) (lf 131954281152576) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 1130533261190987832) (lf 2056403) (lf 2056403)) (lf 9445881521099733975230))) (node (node (node (lf 7305658333200028598407) (lf 3277107) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416589991) (lf 139648446742556) (lf 12416589991) (lf 12416589991)) (node (lf 17114325167) (lf 1130537656016338952) (lf 17114325167) (lf 17114325167)) (node (lf 15638257863) (lf 90169349013516) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603766799) (lf 3482023) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 7084360466799689891884) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012041) (lf 1130504671472320532) (lf 15638012041) (lf 15638012041)) (node (lf 140203773485231) (lf 129752439291926) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516339658901) (lf 95667175669776) (lf 99516339658901) (lf 99516339658901)) (node (lf 1089971177462849682) (lf 9371810779537410097204) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134704470204565) (lf 882795697320525860) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 135256305746036) (lf 2023543) (lf 2023543))) (node (node (lf 828746454143238280) (lf 9371810764144247308312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288703129) (lf 131954818023496) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832738461) (lf 1153059506470518852) (lf 14832738461) (lf 14832738461)) (lf 17248821441)))) (node (node (node (node (lf 1204363) (lf 3178765) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399822) (lf 7084261378811794538524) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564851) (lf 131955757547606) (lf 1564851) (lf 1564851)) (node (lf 942181) (lf 1130537662861443182) (lf 942181) (lf 942181))) (node (node (lf 110511187435657) (lf 3178821) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936280432230536) (lf 8855220868584682405918) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 11953868503918762827780) (lf 891797947766325260) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16175145189) (lf 6789140487533087719438) (lf 16175145189) (lf 16175145189))) (node (node (lf 26939175854093) (lf 5829855753602429288464) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959233624260750) (lf 112161729380396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629901) (lf 882790749182656534) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194665) (lf 96768029491236) (lf 7584194665) (lf 7584194665))) (node (node (lf 30238650327059) (lf 7527172381168909221904) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857885867424759956) (lf 9371810780636921724982) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761481) (lf 1071947981182058534) (lf 1761481) (lf 1761481)) (node (lf 2023669) (lf 9445795912016963928112) (lf 2023669) (lf 2023669)))) (node (node (node (lf 13221568645) (lf 3490077) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 7084333436405832597532) (lf 11611185285) (lf 11611185285)) (node (lf 4094074909) (lf 139653010145376) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 7305586267904576503816) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 3424597) (lf 42334217805837) (lf 42334217805837)) (node (lf 59927477723173) (lf 105563719991326) (lf 59927477723173) (lf 59927477723173)) (node (lf 12027736550504451858438) (lf 16845488142) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13429734148749317144652) (lf 108861583835156) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 792713258540826760) (lf 7379400270195359711248) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524526737) (lf 100067235512366) (lf 97318524526737) (lf 97318524526737)) (node (lf 7584096273) (lf 11812429872) (lf 7584096273) (lf 7584096273)) (node (lf 132507057856689) (lf 127555160834096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782145171) (lf 6715317487938654404632) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 9371909859828724056118) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 1071953478740197424) (lf 680011) (lf 680011)) (node (lf 2089211) (lf 9445804950002544263272) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4764917767) (lf 3260711) (lf 4764917767) (lf 4764917767)) (node (lf 11745419399) (lf 105563585773596) (lf 11745419399) (lf 11745419399)) (node (lf 8523341879) (lf 828747552714588168) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 7231952413996934955016) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3178857) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 139648580960286) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899512329) (lf 1098963530759962638) (lf 4899512329) (lf 4899512329)) (node (lf 1080994217999302828) (lf 9076689878363098628116) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 46731190542357) (lf 94567664025616) (lf 46731190542357) (lf 46731190542357)) (node (lf 132504104607889) (lf 116559910174766) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544200348022960848916) (lf 16509747227) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9224480056519836713138) (lf 127556637229126) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261021641035644936) (lf 6715425574329711493144) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1405158271937314840) (lf 116561118134336) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 9224371956932425629850) (lf 1130538758749208632) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 70927023743073))) (node (node (node (lf 79791760533807327459983364) (lf 3522871) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637880999) (lf 8855401011470265925660) (lf 15637880999) (lf 15637880999)) (node (lf 11806208975238779568176) (lf 698136016963354636) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16040911015) (lf 135249326424076) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448974183116652550) (lf 3342709) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122137102) (lf 8855247897879028072492) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1486246156249423882) (lf 1130512368053829652) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 1080995317913796782) (lf 6493992586751244533782) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626117) (lf 98965710602256) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339638464533) (lf 7896125296833490157620) (lf 31339638464533) (lf 31339638464533)) (node (lf 12617996332616565440534) (lf 1062939682415673380) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13798700558169410289718) (lf 7231952429390097743908) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1286299) (lf 8855355973274968883224) (lf 1286299) (lf 1286299)) (node (lf 12416622745) (lf 139651399532616) (lf 12416622745) (lf 12416622745)) (node (lf 6510338079) (lf 1071965573368102982) (lf 6510338079) (lf 6510338079)) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 3244303) (lf 1409359877) (lf 1409359877)) (node (lf 999886538786652302) (lf 86871887822876) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466539) (lf 1835104) (lf 1466539) (lf 1466539)) (node (lf 1594336947366314084) (lf 1153059509825962102) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 1138699) (lf 3162439) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 7084360459103108497438) (lf 11745468587) (lf 11745468587)) (node (lf 112713432342661) (lf 1062934733606715404) (lf 112713432342661) (lf 112713432342661)) (node (lf 1974505) (lf 8781388847497343172622) (lf 1974505) (lf 1974505))) (node (node (lf 3288473615) (lf 7084234350616960499728) (lf 3288473615) (lf 3288473615)) (node (lf 62125695688749) (lf 139649520484396) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097464460) (lf 1044920335768289302) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7584194609) (lf 127554355527716) (lf 7584194609) (lf 7584194609))) (node (node (lf 84023517546408279848181778) (lf 112159850332176) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1499191) (lf 112162400469046) (lf 1499191) (lf 1499191)) (node (lf 1745097) (lf 1107976778201088038) (lf 1745097) (lf 1745097)) (node (lf 2023657) (lf 9076680890955053170744) (lf 2023657) (lf 2023657)))) (node (node (node (lf 11074183301) (lf 3440927) (lf 11074183301) (lf 11074183301)) (node (lf 15369281669) (lf 6715425576528734748700) (lf 15369281669) (lf 15369281669)) (node (lf 12953559197) (lf 1130480481410842632) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 96766150443016) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 3539287) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651596) (lf 105563719991326) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 117661167575174) (lf 792718756098211854) (lf 117661167575174) (lf 117661167575174)) (node (lf 132507057873101) (lf 7305658332095684329492) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1543675923) (lf 85771570872336) (lf 1543675923) (lf 1543675923)) (node (lf 16174686383) (lf 8855301942174068244526) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 16845832248) (lf 1728595) (lf 1728595)) (node (lf 9445818464107210014896) (lf 140749300564016) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 118209782145159) (lf 7526983234382605828120) (lf 118209782145159) (lf 118209782145159)) (node (lf 7010591510958326464662) (lf 109964048269376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 1107982275759226928) (lf 1810635) (lf 1810635)) (lf 115457138711704186634747998))) (node (node (node (lf 11208302727) (lf 3457325) (lf 11208302727) (lf 11208302727)) (node (lf 15503515783) (lf 112160655638556) (lf 15503515783) (lf 15503515783)) (node (lf 12953575607) (lf 891797947497889800) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 9076680864566774104072) (lf 7047274535) (lf 7047274535))) (node (node (lf 7526974222789667537028) (lf 3309929) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 117658348077086) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 1130485979774369812) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438324271) (lf 9445777882225291624468) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801187861) (lf 9371720687753653223440) (lf 46732801187861) (lf 46732801187861)) (node (lf 7717953587) (lf 7896026217641687826484) (lf 7717953587) (lf 7717953587)) (node (lf 134704470319301) (lf 17181139072) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675403389523623988) (lf 140750776959046) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 84122774184073) (lf 7084369463003828371480) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639157) (lf 9371909865326282195008) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 1130531062973005892) (lf 6510321693) (lf 6510321693)) (lf 17249067249))) (node (node (node (lf 9740205143287027277828) (lf 3359035) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15637815461) (lf 9372026939125384740892) (lf 15637815461) (lf 15637815461)) (node (lf 11806492703664705568816) (lf 698140415009931276) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9076870068535266164902) (lf 8707908114877520871436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96216999387271) (lf 3342711) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318524477583) (lf 7822239236948668891180) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 1071941933398343700) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 7231916392896497319958) (lf 1974385) (lf 1974385))) (node (node (lf 6641530511650192507012) (lf 9371756716550672252944) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 1474612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650887) (lf 1130537657895387172) (lf 16577650887) (lf 16577650887)) (node (lf 17114783975) (lf 7305793448880598712356) (lf 17114783975) (lf 17114783975))) (node (node (lf 1286173) (lf 1245208) (lf 1286173) (lf 1286173)) (node (lf 1515673) (lf 139651667968076) (lf 1515673) (lf 1515673)) (node (lf 15101321431) (lf 1107994370387132486) (lf 15101321431) (lf 15101321431)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p32562 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10aa44cd097113144ce33483ad04a544c633784e3098144ae020912aa25f19ac129512d8e3a11d4197512b89d212b284fc1d3074a427c03e51298ace41ba893c2e304a1449616f8110a247229c8898250a24300e4837511f88e244763048220a237237c34448e191c2216a88cc3a506f621e48755117801a193c2b284ac8597159c0c042c185960b042155115a0322282889c8c510b144462e3851881c30b3428a80e0a21f18c4344510d902a221c45484b4a21719cc3c9862b0df9442684088d6a20f0b94128508589c24212816c06d205944163a6864f0c59440e3278565210d001602481a1000a01ea880c3ad21d5238644388e10d0943fe3338575096d43f686e804d21f7237c87cc07b1027231440943c78cf2018426143c5878a105c1e350f7806204ac86050f5874e094c848868a903f23ec40f50f38b02130a878c011001a0702877c00d038543b6128857d00f543ae32f805504a543a609f81d1074a094c0d08857105323ac41450e780ce13021cec23b02fa0e661ce840f073143962bf84bca1c72db40e4c42f08622be20e2c1c9002a07122b5c7830ad5438622785f7186d1b5e00b80c51fbd1b4e36b86230da5217e477885ea1bf082c0a08fdea1bb197434450db853a0bd286cc653049115862b085d6a1af029406e4223882610343018222a1ab11a42368264a1a7119c1df50d18282070a867c88711c1433685d868ca19742ec34450c9804e0ae411850c782820612862c17b072d430e052810aa183029407047558eaa0dba438c1f910e2175a85ec169217942fe33d8264921f0fec24649018762243c43ac90110e942f62f6847ea177235c84084b4841f07dc10750b9814a037a85bc5450ead23c648288f0a16b029408450b385420062846c04d211942c61d38252a15f118424250ad85be1bda855c66b096942a602c84b691e7212c47588f2a14f0d8c21550a58826109416950a380820602850c6770c59427e129857d8df2202a0a4c1490afa153a84ec05b0271426e2ad9086a13301e4423c847212f241440648db91b621ae47d886aa12b1a1c849c25121231be446b48679206219a847d081115d423625a8079113f227c481880aa117005400b8108a113136c2678c609a0737541bb8d02916f240445b508789d6421601b84ac8ea718b43dc87530bad420e42290819206227a83fc5c30baa146a83ec007017141ee02e809ca0f30c3437b50778c6a135424c507590362122839c3770c6e00ac119487987aa21444818878a0e3049408f8e6aa0df05040c0506d844211c4236810e81cf182423887d081c7038c00780e6912711a44494c37986e1832835c7b70c0a1e443e7506983ea11540c88214a0cf1a743a34c3788fa30d646688cf112108860fc822097c318043db87e908ca1f42247c579100a20fa0c4cbe1186a1f6461b4183830600440c4448d891e103424647f7808212a23fac00b0fee1fd2811c06b204541963db87790f9e17143ab50639212231a7fdc3351ff520ae480882aa0471624811506188de1f4a82fc645094d417638686590d15416e31b82308ad711ac3e6455f8abe15ac2eb50598cb21c2434550578bd6147a82ac66f0985414e1b183c0a0a301040c2487ba08621ea827c141038d1f4e3db87d290fb23ac43e504d80860062825c64b0a22129a824c4df208123d6824868891cf240c47347ff8ffe23d2669ccd519a6175a824d04311b1411e329804309554116462889aa087241442350418cde130281fc143085540f60a0884f807e0e440c248039006213a81dc019015b07f40565039a01a126a81bd00b197d40d61c286510ea21db2814c237003120ee814883aa0671b6418950318d521bca817c7b704ca19dc33d87d2a05b19f4260502b888a0832814c90b118d409e0bc81690031409614f8312841b17b410650238cf2131280bc1f7202d408633e8264a03f10fc245501d8a8615c240dc8fb103540560fb9014904b23ac41248e591f6239280dc5e70a35406648288989173242c45c48bd9062232245dc8cf1179201640288baa02f17bc80ac43f041d404e44d88c51099201e2f78806a0230a7c7f547cd8f6e1f32807c0010c6a1264344900d9132241446c500b83f207f408450098d521b3a803c33b1ff1401633986f2a0070a7c1875001853e1b2c11c82d49fff18a431586f29ffb188431186f29ff710f42424ff987f212127e4c3ef1f913fde20183b09feb0f2420f83169fe7035c1074ff1853e0b627f7c4fb0bad3f762258fdc9fdb222c418c90710613fae11a844105a53fa6082822290e30524110437f86fe222c48388709fcf15042bc4fe586c63f8e14f844108553f86221816f08fd3f7e107820b088606127eec35d0761224e0fc81ab04411bee32784ac8df3240c428410f8df2189c37d410d821a004c0874479922611e4404c80911252196477886490c3242c4304fdb828200627ecc1f904453f5e11d82949fab07d4195844f08fa085c7e9c8891fa3242c41d4fcf9222210e46788429213242c4844fcd890a103c1e04fcb87da3f2621d84849f8f110416a4fc588fa3f0e484890b1111201e0fb80db088a083a240c44d086607cc18d847d016622441028807106d08360fb8171041911fe0fb820c88031204200847e9f8307cc2ef843304053efe0fa85f7089e08527dec4f90a313eee1e8844b08fd) (ReplayFast.packedGroup 6 0x18482a51c3a33200dc8dfc6450b4612b281dc21d043e105c20c85c7029640ea8dec609044946668de80612331424627d80ac9ae735c46b985d69feb119c7fa5039883e0f227c1c5070931216e24c86130969079602e885b03ca00cc01b801103ce070c0e384691fb217142dd86030b5a1ea42b84f819d36132474c485b9f0201740f28011038e070c23480370062216c7ec85bb0b8e146c5f48f1b0a0e39ba7c0c1e5006e00c442d808b13323dfe74681191cdd216e02e885a9ef740348964f79a12244b242dc4bf1f023e0c26a8f7e83cb216c0f2828d1e31079642d91bf03c93dde8968635005a40e20f2c05d097e079404e81132386471413a8e971ef63de47ba80530e4a197425a88a32102221446b853b0d0e44b427f862f09563dda8e2c4bf237507960f28f18a3870a1c78c517d80a245f28e0c65f04a144b631a8686a22719d42614f239d3a133c74d48fb9d3a135474c453d8cba1c9425a908f0a79216e02e84bf10b6079c397809c91d342ac889912e8e5f044c13c828b07963a3478e8f1702723c5402982e30cd6470412884c910aa3c6c43588e9220644ac8a083991e4a3acc790837b0e3e23ec8968b7d1e461cbc79451c1851609e48dd485b80ba12fc8df81e710b602728dbc50720ed216e7468f1d1e3e014c32e89f1236e12d4138835111523c545df885b07a244ba8dfc05d237b12fc8cc4f81899e13247c051bb9d1a3c7478a8f1721fb014c87e5123a24642aa8dcc64b095546de7468f1f1e3a3c5c02990f58cba1c9487a51999e3e133c78e51958fda12328c6c0bd0031461604a8998a2ff0dec4ec51738c063f628b6c7ef091945ae3369030a2b717a4221820ea29717a410551458c021f84893c5e70c2143f6855866b05c6448a87ac4b52102235c34550ed8cfa130a86fc0f10fe9400632f90f49fe7012c8764fe989a643f27efc1f721bd3f760fb8fde9217197c8ca49078c6245ca482c65f22fd240e32f918c91fb198c8c248fb8cc645b243cc04b10f123be034919891d7011c8be489b874e226a469c04b22d5233e0259126919b01548a548c580b24512461c05922b5080e0f98202842f07d410b48c18bde3fca102c1f30409081e0f98206840307cc10048b3879a3f7210ac1f5042922b62368fe88f8b1ed43e247c18f6a1f023dfc7b50f7d225619990008f871ed43e14877912a21da41cc8951071221e46788cc905b233c4164801910e2002410c8871041205644388148ffb23143fe48a7918a229a411c8ef1045220e48388828ff7241c3fd45b9921616e2439c90b10e50d864758360915723ac47e488191f62202442c8fb1165206648288188fe7240c3f9461f91a6187a2dcc8c10b71220e46185b889ef22b427b4881915613da205c885081521be441840a8ff72204205436190de0d82005c7fb00151fe63fc800a8fe71fcc00547fd8ffa002a400c801001546d631586cea29b07dc8a642fb80a60bea897c059225d42de3dc90b6a19318ec86450ab80b242aa7fdc4611ff5052e0fd814a8eaf1ee43ab47cb8f6e1f2a3e7c7b70f9d1f463db87d0841307dc104420b83ee082a108c1f704211ac63dd86b0843f07e410f422583f2089210ec1f9043945c633c9170a0d711ac83540e78f6e039a810c06d204146ce20f8419078146c60d28018a35f03e400c51ad8c2a1b8a8d5c63505bb197c8c5825285af0b5c20882dca353138426051a78ae612fa8d2c0a101ed468e00b80dca34319d4260519f89ca15fc1e35115a22a12d28a0c64b22813f962338fe4906f20dc20588cf1109467639586f2a33305048cc519b86e2061242dc88710b546661de81c6a32f13ec28f5093a0ba0b94849519585ca1c3484a5193838e464600b810aa0c31814830518f88e60f5a8c6c07f2317424434451898c6a197486546d78bde1b5a872c67921c915562aa88c9116b241c45a456d9fda11da2b0c56d0ac11aae32f914885871aac16151878cba12d28c2c2fb05de448a8c1c11500f146060208018a2ff1c8c345517d8cbe449a053c0a70bad45ee31a86590e1a1a1a8bcc63321b945de35486cca19f20548678686a2eb433c40a51738e321a1a46ac85b0c3e221c46a44e380d6138a2aec55d0bad45c60358589098543a602a90e8a2df19bc03084c09137012c334889aa2db1a9438386e2a2d707541bd887891c7241447151698c7a154c3ae4879874e21e403f481d92062072474c8fb11d12146428832ca2cf005c088512b8c8a44aa47bc85b0eba221c47b47e58fca45963008610a257159c895487f921621fc20551638d3618b28b0c6af0ded457e32186a90e521b428aec62b0ded456e1d2912ea2b307a4019809ca2af19bc27384c0913701fc3a587771136216a8aac7870789454e1bd891aa2a312d48a7c0f7103e228a8a6c5ed0415219e31186f690a3219c42848279206209a8a5c61322930e941295141807a450289dc04d227601ea879c13f0341138e33784e321e5451e16f810aa28b0eb487f912f2227444c45351438c8600f426f91418a2a12aa289c5130a1e175a17dc66309690b0e17d82c301520aa289fc7790c5923fe39491389137221c47f47ff8ffe226a47cc90311f142c6025807f8cd242c203ec07d000201fa89ec023093544ee40a8887115242aa89cc6a90ded07860f0904ea26f1ca433686f6a26b20c441e5097854e)) (q (ReplayFast.packedGroup 6 0x40418948bb91762442939c0cf041d49c616982a30d9949be1f2848ca4db062c935c76f078549a612a830ca4cf17a480a526596362fec05b8a6aa4c717a41074efd80d612fa411c8231081393e77e8e4f00b2015c7184e4f9dfa393c02a8e369dfb0124025804d1df9498632091ea904b480c1bc8824a4bf011c08d8074a4bb07548f4884700f947560a081e3007247527edc0631fb5496e093807ca4b3050482652578cd609421b7d1eb024242620a1c14306dd495612480db0305459e03291be909f15a442741cb80c6459c0e552538c6e0084406880b20861be482d8233238210d414e886ea4a3008409090992459493e091807c90df197c02591c104a60d7422982f585ea2194437524d8cbe18dc3928686a49718043e7524980ce46824f8c55313e1491e0118fe8a48b237c921c65f0d11457601c918d030d21762b984bc85db065c3fa42e98c6e008432f8047101a202c82186f920b608cc47591c104a60d7421a82e905da21fc42e82bea1bf18a48ae419d9016209c37c880d074a04fc12690df0339490626d868aa47f0ddc11652158ca6485291ec581098948ee31f837d00ea211c1194ef98c823be291cc6071fb10f5e23a83d6a46f00f425448a389ba228a91ac11b211948ce3199231803e07547f4522f803a489a916c63723d548ae3298043095d48a68ed807ca44f01e48edc81323b5489632e84d30042488e31b90cea4430074846521f8d5e0aa290ec02300f5486e37f868aa43318dc32c870d09de47aa8c1c01d008e460a90bc58109ba43b290ac0430959484e00e865902461c2c867d0cf00f105860b08232a237204c88d5211839e01ea866c6590e164332907c641093208c427f82ab2181472602091c8a41b18fc8f551078cca441a905c06d2091480e1bc9202a41301ac820520789fe48163208498a40718fc1194f838c823e0a900c663003a048c84646b189f21ac243dc3630785209643d83d482c320940b051ff8cca012c08e82ef23fb01e42be8250a3f7137c25551f9808e0bec44f8076a3ef04ac86151f58e4a133c34351f3910a14ea83dc1e720f547c626490fc9fff3ffc24c51ef80b604ac05291c4a3db016c09581e7013947ae01382b1046147a601691e786ee08ca8a4c055229147962c091c6a197016432f86350996432a8eec02f0996477411951e3909623628f0c36308ce0f0a46dc32d11b61a2a8efc4411fe113be82184eea3bb410c46c90dca3b7237c34551d9913a200c11951d7a0e618dc47a484ba08608ca412c825109547562b48184a3570e948d551d382de473e22185ef08fd466e01786370d0e236480c9043093208c427f82ab21ed3be6017849b046615448cd45238cbe3be228ec51d0b7e148a1e3c6f9238a44bc00b83c6a24719ac02c82e52245471633580590df2451c12851bf861619dc13251bb828246bc8684f7b9ef63a5a746c4690785158e32e90ba8abb158c2ae419d827e07440ce41e583ca3a328dbc3e30909466622f8486a30b217c437517f8c1a220c464514f80a60bec173914ea2a705048284f1f86c60e4a78dc36b216d1cbe153862c8d07403434544ef91b21a0a0f2c72f00a6079426384ef09d63c7c8c48f1aa1eb15bc25750eb85ce25a278ec537182d1cbe3978f1c9fff40343414f818a0a41da7bcc46b08553c967ff87929e4720c47e04f158822083a77dc6330d051aae02a86aa9df345f43928f788d1b45f4392868c9def235c751d08121551a3637c868c9d4311c474fc6091fb13a5631a86889d070e7c16e48fb8bce146242dc6a922091cbe27281e4878f0e7c0e341e58e5e216c1e381e51d051cbe397827903ca216c1e3872f11f63a5274ec16b02953a6e31986889d2f00a48db4e9580be43b477c805304e23bda744c7250d153a0e47d8e8893e318f424d48fb93e22fb40ca819317323a6c56148a38ace12b2397d1c7078e46ec8e383c703ca0a1c87a43c78e5e0f1c74a805f21da09e479143c783ca1cbc74483c70f621cbc42d81e51d120f1c8e28f8122563a0c8818ea11d2e0e6445143c79e463a7447d8061078e444c32f91031d463a7c75083ad0e1618cc47090ea9dcf10341e4481f903e03da759c0370c8a12aa451c1d122fd1cbe8cc828d1e3207948e391990516216c759872f11453ace08f8f1691473b9c14691d3220644ac1cc8f191d66228c7924b758b8e1842451c1d122a5216e74691c716ea216c0f288a303da07a40e682791e3a014c7738eb31e323c5409f83a52156229441481a10aea1e7c79348a380623c748c2805304e23c7c78b865d023e1c9425a88a32102221446b853b225a1a1c27f8efb1e3546160f690f59e3a3b9c78c8e991e2940ee21f847e9eff118c10e4efb8c5e12aa77bcefb21ea3bda74dc46904393a661d288e89cdb0d940a54b75a3aa216c01891bf2331216e0f2918503d207b48ea91c710b639b474c8e891d063a5c74d8f7f1d3a1ea4750839906f6154c2d18b749eff015c8e7485b9cde07948c281e923aa3dfc8e38f1b1dce02840148507009e2fb44cc808b010240ec56181991e3a1fcc40088971152216a8ead1c723a73c742648f1a903f207c3fc51d18b9a146a8e7c029236e197488a51cd8c6a240a81dc21f0b8a40ea346c8d70d171a34309868aa387180c10f51859efe470c8c251cb8c660b728e4c56f0df5471e03084bea38b) (ReplayFast.packedGroup 6 0x4e6a685c5d50b8607f40fd921b209a146c2a9864d1c32006468586a926e9342e69b8c4b024e486c3928d0aa43734dc625812724364e8c69687252729486e00e939c9c3334dc62585530dfe049c90d801d1c324e6c9ce93a38d0217542e585c30ba235cc92892190096011c0248df71b1a332c68d91bf27430ed414c539f9bb248946b7539b803a049c34085d503f6170c0fe904d0a3613c49cd8dd9273b1974846539b83f607dc0fe8e970a0e3dec44e8a5b0cba205400c823b249e00fc5b8815519e938662a98d371896486c09386ff272a3864696539781621fca70cc5531a6e312c90d93970dfe049c685d39503f607f48268019007e38646f18cf120ba007446c88df2032204c9278af1039a4e046854e199c324e6646c90191d2d38668bd912d0cae196c9c48e18a72f1bfc09391db272d342e0fd81fd1a16413474b8d16a72f0074927918300f2073402580492702343457a8cb0a72b0ac4916925110922134023804910d6204c196924f05be07349c093551961486e09386ff26b64e4c64280212682204c46f921aa6834d0403c81cd00924e529c9d35b03f607f4326904d0032324c00d803f18f64e4c9a08af1039a4e569c08c7ea7272034409901911be27c48bd912d194e328c32d865f0d5232ac643874d21414d6e0fd81fd192e4e4c32e804d209a324c011935b22594e4e6428c97244b0134912539180f201346a2538f80b2242a9c6c0a1022e453a8a8c05322a14e2e3e786f2a71315fc26253879956360492892190096011c70c8d9f15ea33629c2c391030d4e0e35490a0a70307ec0fc858103854dfe31a86371b52010c6b3537d8cb61a229bdc24105a54d263bc93490ead4de61878110a6ef189c36a5375846e1b429b9c7010d09154e2a98d36a6d7049428389548aa7154c6a64af18092073c03a49cb882607dc2108a2d162a057c4e58af107e60e4a4e5c9cb1459327e05081170171154e209842505b24d149b58c4b0aa600dc6a085c30baa00dc29082b50a16023409289548aa7006c61e8037006a00cc6498c9f190a4dcc64d87a918f6321464984130b8610842e88ca7073615c42a95373a0b621348228f80a6d74dac6415371809a1c6431884d30cba433a9b7c50b09b212629b5c5090baa170c28f8121056a01c4209842505b24daa9b6c4c709b649246f8536b827a25529b4c07126cf1ec4147536589324d8e44c807895eb07f40fc830b0221154e2a9837d15e94d868218868a6bf0ed48784d6b83f607e40e681d5039e35ac68583b503814d762fb931aa6b745d403c53598096441a879c049039e43ca9a1c2e7022e0cb26bbc11119a5272e0ab89ca993f35dc9a18c9e9aef0ac415a8d76a6af4d5c17382e31b2d4d5e2ea85cb0b86174465d82e519a54d560fe81f902214d4e6c482e3198d4d460fe81f90222402c16f811323f94d3e2be8078a69b113c23d534b8c321a129a4c7a30f9d4d1e82188d90d094d160fd81fd00314d0e1598c84a68307f40fc807d24be044c0848c76a67f095c12c84c4a67b02dc102533b84aa0f9c14b46c58d7e1b14316533984b219fa99bc87511191ab63dd86ad0bad4cd62ef928ca66706d40dd8018910717d43da81f30bbe220a998c39126194cbe1528312a65b11a430381bd04412f7e2f985f517bd4cae2ef9318a65311a40d5821ca64f181c0d6821ea64b181c0d68220a64711a40dc821ca643177c98c931f917a183298ec0d704214c6e10b883b90761832989c33f26254c6621c80b304094c5e2fa85f715814c5626484d71cb14c4e12a8310a6230cf409d45598a821562968c09506aa4b42952c411081a095c952530f812a0d5409e530d8ca209222dbc257051d14062db85010aad4c2e23783158f0218143e74311862a1064188530982e24532975c44325d54c1e12a83c4a5ff1bb497f530584aa4c0e8d9830ea60318043f092ff88de1f4297ec0d104150fe61fc9194a5f71fb493d519586a64652803c461200d4b761fe92dca5f30cec24252d988c24b6297bc0ef13314bd621d83ef09114bce8b890ed07814bc636e92ef88ba17f43e152ed88c20d0424252eb82de08227e4c4611f91459621d84888fd31fa48b2503381d240ca974c46125cf0fc424452e588060eba971c3fb24f14b863c187cea5bf1fb494847e58bce1f9296ec43f09114b6e0689016a5b30cec2454fc986823f2296bc29d063e0afa96ac7df25a71bb42b552d187fe1a7c14c52cf8bfe1842966c18b0af14b2e13090d28f1f1e2c3c792c98d8e1b0431652c788a21f028dbc45f236d4a1e3f69286a58b22ec2bc52bf81964afa961c23507254b0636e87c2a57f02fc00c52bd869208d414752bb8b8e147a95cc4fb0a3e4ade28d92b58c9612b2959c76f03160f12958c25b077d4abe069813ca55b21d441f52ab8dda11bc187806506254aa648487c2a54f151c0a552a581fe0c32951c23507294a0e21e833525054a863f6929c82eb05d41cb529f80ca006294ec3fd09194a6e3f6848aa5330fec8ca52978d92034c16c52958faa243a792c6731e494a4e22f83e509094a4622f83e5091149f6236927ca51f19e425e528d82aa080a945c41f05a94a260bd847ea50f0fc4246528586824a0e230848aa50317a481d527f8ee61f022f0c4350bc202dc0af8206a4fb04048b9527b87f249e61a8848ca4ef0d443f7890ea4eb))) (q (q (ReplayFast.packedGroup 6 0x35d4158936a9163404c24c44efa45a18dc277486d899e13546ec43318662324a2a9cd5f08ea34f20f5c1eb0aa6402a423c4e12491154e2a98076903317542e585c30ba2325c1588d728aa702349a241eb884a07ac03b8d370aa6106c186884710324d5c434886d115e48b442690450d423a5c9a948af999e0b8c6c8486d9aca0b8c65c48698d5244da40ccd37108e049420d8425061a206403b48478836109418680771a6e321c63b811f05c620660fd81fd12d2023400c47f5932e24dc05b89528d4307ec0fe803700311286212841b26e90cc61588d6e83d707f40fd8077006a006205dc425082607ac13682d2817319ac8464077866201dc0fd81fd243641349ad407786624e5405d8c9709a234dc09380b909fe154c68580770c8642343318ca3093f1aa439486cc81770cc405c84ff1a6e342c9ca80770aa6141c05d8dd909a21fd469b8d0b272a01dc05c85070176127c1988dd909a2154c350872909411a86209842505a607ec0fb81fd14d62fbc00c803f048233c45be85ab02aa27f224fc4ff0aa6190c69b86ff0e2645dc6f140bb8662007469b8127017213fc685939500ee154c21281fb082607dc0fe904d05a6457c05d92650e26149c6bc8df7009a4e8a05dc4ff22be07f40fd904d024e190c2ea85cb0b86174424f8d731bee0ac405d88690d42410c25391eb0aca211a24fc1fd03f64134268849f05622dc224fc69d161d0cc605c81fb03fa30f42838c5b209a313c00c80410662311205cc5531a6e342c9ca80770baa07ec2e181fd017230f424f8c4f209a146c62d88190e522fec39387ad18e5206662f84c9005204940fe81f918d21c4c331938d0a76310445888af0222406447382df235a126224fc413084a089c16980b9187a34dc1588331188a07ec0fe8b13230241fa198c413084a089c1698c3d1a6e0ac40138125272a342c03b8553083607f40fc814d093e31a4389895706624de409b449f8826109411382d31a6e154c685939500ee07ae32193a68173154c69b8d0b272a01dc32185d5084a07ec20985cb0b8617440fe812703d6134426b8c971bb244ac8268cf505a635cc15880b901764e9c6fb40bb83fa07e43899343065a449466540b9803a21a443688192086204c05c80bb045a001c0aa807483d734dc0938d0b272a01dc0f58c97009a07ec0fe849f190a41349ad8c9312ab01e4406901918c5127e02685530c8634dc2128413044e00841698079101e221429d93a7194507ae69b8d0b272a01dc2a985d5084a104c2e1801d14b6089c0f582d3093e146c6ec87f5a2be12869008de2893f1fd469b8a5b0826109411382d3024e4e540fb849f145a25549a28b0d026e01042508b15139635dc67a449f83f607f424f8018908f18fc6fd449f8826109411382d31a6e0074093939503ee010424f84a512a628ac58881371aee33d40ab815f00fa211c1164d77803a07f40fc804d24020dbc03c8613101a410c116811126a2057c6748cff04aa46fa52dcd371a164e5403b85530baa109420985cb0b86174452d82d31ae62dc632192012755296e3fa801d1a6e049c2a98d0b272a01dc2ea81fb0b8607f4826851b16e209b46c6804b00f2203440588190df2327c8838a5a96e301342ea85c303fa07ec826851b0fea007469b81271a164e5403b855300f248044068819193e296e13681fb03fa296c814915e94b7175421285cb0836170c2e881fd03f20c3c6bb453b8e2614ea3fac7f510161be44068d3705620aac09385531a164e5403b864314b62dc490093a5275735e49d3c6a90e521b3a9d2d20120320aac00e85d503f6170c0fe904d0a36457c6f18c63a73612625b8c2b1055617540fd85c303fa35c4826851b22be37dc883826d1b19296e69b8d0b272a296c03b47f59a6e0ac4685939500ee1fd452dc04d009636341368d708feb34dc24bc01d024e01e203bc5d503f607dc2e181fd1936318c6f8801d024e134402693a500ee0ac46ba904d0a3613c46ee8a5b0162006401f8cf9092e203403c4497a0321fd40a9849680ef326c6318df1024e4e9402684d1003a17540fd81f70b8607f49d38d75209a146c2788ddd14b62c3400c803f048233e45b8815502be01dc9d4c899092d4e9e9d2804d09a200740fe81f9240201e41b78e07101a184c40c8c9f199e4d44088830b1b214e9602684d1003a07ec0fe85071bba41346ba93a386de4e6e309908ca72b342c8988d4883d7135c0f54331988a104c210827718ae0e4c91f837710922bdc4358735066211d4639539380f215f4883538989ae36220f5d26120263e0a0bfc1fb03ee00fc1c481eb02fd4e1e6438d971b1a4e3465d5375861e4d529adc01d0046324a4c8cd41099a35124b6c13312a325b44ad8951063e26424adc31b0646256a4b6c94d12da0c9c4b153418cc6423283ad07501714cc61ef8396a437008400e8c849c3300fc9984d0b8aa638643548d0b098e34dc21281fb082607f490d864b209a0b4c9a08c3d189e0ac4013922d099e212462f881b2492310464f84ff0da94d0626d8d0a9c33342c0fd81fd1c32413490dc4db09aa316a70ccd0b1a6e07f40fc84db187a31a4627870d056248b4092884910d64d0c1968c4105be04f40834d0b9a6e312c2a981271a161c949ad9393190a18dc01093411026237c34386570cb64e249c34d0b9a6e312c90d8d0b0e4a) (ReplayFast.packedGroup 6 0x7f43cc80df01ba13fc28a82ab05a236a483b8d67113a200c82d4799822619740fb803b1ace1e6401e8da926fe197427f9115093105fe07a80711a9a05fc08981271b5a36dc026885b1b6e07dc0fe80df01ba145427886c917dd216e9bf90cc8f33038c155905b210612d20bfc0f503f607dc0fc817f0f3228b49ce8df70cb21c3442d917b0c6a236446f90191026126c03c807d0aa2011402481cd1a3607041da8dc903aa448467a485b9a9a07ec0fe8dd9007a006442d8045244528b66a681fb03fa006c0018023004228b442d914f253e233a42dc5d503ee172c2e185d103fa35cc42d8dd8945b07dc0fe8de310b635e2467c1f703fa331c42d8cb88f3303d46a681f703fa28b412fc01b119d05fe07a8d4d03ee07f40bf804b0cbe097c6d68db711fa32fc3cc908d119f008c0108da91ace216e28a82d101c91e66025800d00364d4212fc17f04be3542165c51509e1097e32f804b212505fe07a80711a9a360c6c68d97009a1c349128d650c9a0b4401d829704920e2c6cd8633219903d603b80f504be01940bf8dbb0596321c6c692011b2d0b2e03b825f00ca05fc07a8dbb0596018c02287f50cbe216c00e8c8b192e31fc52d8ca3271e427c3198c8f0f32329a42dc65f00ee01143fa807910161be48e0885b05ca42346d6485b8cbe1fd48468df6859701dc02287f51b62326c6c88e07003a4e4a0bfc85b1a9a1aa403b825f00c6019407a8b1102fe0b2c6f88d911a3e23148928e0e8597097c5888077008a00343fa88cf10b2204c03c807d26b6007400f81cd059631ea467c0f504be216c588817f1a9a1aa403b806300ca44944678d8d1a3644046ff48cf80ee097c0318065008a1fd452d8cab003a01e440590810e4a344487f8dbe82ff01dc0318065008a0b7c07f817f1be2363446791c082ff01dc02287f502fe326c6c8801d0cd647f20bfc077008a1fd403881f7119e47046c18c871a1a4944392801d1aca24f403c82971016203c0bf886b19d20cb409f9396919f01dc02287f510b2204c03c801d1905216e6a686a900ee097c031806501ea01143fa86ff1aea370c42d88cf05be13443fa8077008a03d412f806500c61bfc42d8d311936321c52d865d23821d3437c8ca711ae3bea698c077008a1fd400e807910161be403b825f00ca01146a491c11a61370e03b825f00ca01c46a6862d0c9a0a4a6bac6ff0ce632ac6f88c971b1a346c6ff801d09b64d3c8804cab94b6007465584d11b22347c4628e0e9957134c9134a5b993631fc6438cab09a62312467c25f00e207e452d485b9be2325c00e84db244d097e07a825f1be2332c64b84db2306204c46f8e891b59097e03b80450fea097c269865d244219742698c77221a370a40ec6350931097e03b80450fea36c464d8ccf003a134403c880b0df2097c68f80691b2219ac467425f9a9a36c46678c9b00ee13449c68e070d521fd4022801d00f2202c840825f0c9a03d4038818b21fe01bc70786772142207416f87790df920762688045003a01e4405881d2349097e07a8077008a1fd490d8dbb00f22034821825f1be236b440c905b1ae1097e3fa921b01ea36ec9ce807700e20a4c12f80690fea011490d8d4d01ea36ec03c880b210220348218db11aea326c6678d1f24c20dbc9c690ff1bba18fc7038e0f10b6382a6ddc4d109b637c267cccb905f635e2516ca2d1b5a36c46db8659211903d603b807100da03d41494cd78cca441c12882ef197d22be6c88d9722f6362207ac07100ee01b414b841b00ce1094186806b008a1fd409b8dbb19ae03d426d8cce81eb136c64d8d1f1b2222bc00e80a101ea202c0bf8af119f1335e033806b00da011466b8c9b1a3e333c6c888af2131335e036806713963534354864d0cea18b4033806b00da01143929105197632c463b865f003a01e440588130df2237c880868719b218cc3a68cd6a20b01b46e1880b0df245f46984dc3a306320a6ddc41b00ee019c212806d061a01ac6a68d83197e36c46458d110cbe007426d91ff230636dc406880b10261aa433a90190df2237c74b91011b5236fc8828dbb0c661a1c37f87210dea1f1c6e15181a70e360a8bbc3df07ee071289bc72d226d45a602082ca97df1c2c5f747ff8ffe45a289bc677060244e2892c6730ded02162ea85c30a3601dc03087f5191636a40428dac8adf15bc9c241618c7e0df40b05099803a460c05080f51015411617181d3074a497c2be824ca053109420981f703fa037c071803b05a93dee26684b49aef07ec0fe806d0031342e320802f192742641184c8586060432631c1d300f931160258078987b1994385819789aa3dea042c5070992267c0428be881eb207437c824d01ea065c3f945a78b4e165425e4b7189b6197c911496785c6259a58ac5fd042d2c4e0339354962313449b64b0f8c621a1a586cfd308f5296e09e810c945b36c42698dac9457136c31b9212911f217c44749cba6ae25a229ec4cf0a790b2e0fd81f70595265e9168953a6c20cb249bd175120d2466268920090a30b9442891069163140c2dc47f580ee34dc6418117024232d402d8c4a866300bc32088b124c107ae242895080ef17542e1807703d61a8428d8d37084a07ec20981f7084207f4641812504f209d413582d3003200cc046809301220e4c3fa893709aa0cc4678892d123205544a749379bba)) (q (ReplayFast.packedGroup 6 0x47ec186813726b601e4406828305da321c63f8c77208a323a176c42108360efc0fc86631b12343465d85070142251417689828cc71d343318d170dea32c23a6cdc519861bd628389668cc7106c21083cb074a41141df8cc70a0e260a29dc4ff00ee1fd469b817f1a9a038c3218071084a106c331853b0cde35dc033830d026e25949ab86a90e521bd43a6862c8a7701dc02287f506de34dc0718d4d192e1e6400e8079101e221429d4663a0fe13a4071453b8a7637da1b7c0e306de007400f866326b644ac63d466386de00846968d4d02fe0dbc01181f703fa0b4452d80e486df200c1b7804d1a6e05fc071885b04da233c09380791016420467c804d00f2203480c8d4d03ee07f484688270cc60aac07284ff0a2a48146f148cf83f607f494f485b915e049c846480386de34dc6a680e30c861aa439486cd0d9e13fc28a82ab05a2216c093880290b701346b7812712a9200e0268079101a410c9cd823086df01dc6a680e306de02ec03180650c8619b4354862d0e5201343fa80791016420437c86f70de60b7c92b8d0d21fe1de46cf40bb8cda1aa43948425083602ec83c436f809a1fd403c880b21021be469b80e31006216c84686130cc6328c1b7826d19f1200e3fa807700ca200a457c6630cd6365a42dc4b123024d5c92b4803817242343318d968f33190c35487290cda18b4379874d8b96106c21085d126911b466a681f703fa037c06e84ff05560b446b3864104bf1264809823082ff34dc0068077007600e401e801b01c6097c368874d0f32200c13b885b009a22bc0bf81d5119e01ec174880b210233e2467cde3198e046c8fc417f801a01dc01c801b19fe05fc9a048af9ba2330c331923485d30ba40ea90f91099216e6ec8cf51ae2332c6e4864102364972413c80d1016410c84084b50c26198c1188d789007097c3a68799001a006c80581131a8a4d046a84799801a01dc01e89908e9b038c00680770e9a3532368c79904be003403b8d4d01c6190c368800d00ee00f46c48d8d099a006c6cb84a10cc648d465d47998496038c006807700764da23a6c6430da31aa439486cd01b21b3a12fc25f01c51a36320925c85d319048f442938526246c0ab89308527057c0ad891484bf003489841a1801a01dc01d936681eb211441381a081c7038c26d80e301ea3534263914109ae3772071c0e31a9107c608d807882ff33b408d8cae81c705fc07a825f0526003401e8039007607c41748d370e4a038c57a868d0c6a1a2c00688d911be40648218813093601e403e8049039a1b449c08cdc8da31d346b5468d83f235bc67886371bc6196434388d911be410c409907300fa2bc46e281cd26be345a071c725001a00f4174803b007235340718d6f19e2331c31b804700f22034409904311be08cc343837d0cb619646f38deb0d1a378a071c725001a0ba401d803900e235340fb879920ee13fc09d80e30556200c40688132086237c82d917b225a339432d89f10da1200e03c804719691e660fc889d2032205446c807900fa44b40238049039a196c6588cd9077a43c23a6c15b04651b466bc8d811afa1a36354874d0c924282174c1f90226049c08e90b5197d07c6149800d03e2044c093811d206d07c6149800d04be05fc0f8807900fa012c02481cd270234320f8c0f5052600ec01c803d04be05fc057881311be1a34174804b03e10ba640988df101a40646a68d831b1222bc67487250d5219d44f8912d1b36196c3248d9f0e9a18b20f8c637101a410c119905b086a204c46f880b0df207c49268b71238230ec385829d05d221ba346cd6f1ace359431a87250cbe1a1a149c25f02fe03d46a681fb03fa35dc34684ff0a2a1b44149879900f2203440590190df2216c83b8d8911d6006403388ce8f3307ec0fe804500310a4e0bf8d7700e2089c14946d19a9a07dc0fe8113024e0374401901310b51a360bf8d7701ea01c46a681f703fa0394168829284bf05fc07a80711a9a07dc0fe801b0046008400f825f1aee049c39286d10a2a039415582d11aca1a3446d88cf05be2c4a368cd6f19e21934168824907120a5a0bfc0f51a9a05fc3cc86d10036008c010801f145a296e28a8d40945b07dc0fe80e505a235bc672864b0ace12ba368c6d1024e28b44069390945b049c6a685d503ee172c2e185d103fa40648218a2d1a8241dc27f80e505560b4482d939d1ae528b60938d4d0baa07dc2e585c30ba207f43258515095e03942b282ab05a2416c6b98d7d009a1974319807922ea47d2368cd4d0d52003401e80390076296c36884ff019a28b480c881d1bb235bc588c1270e4a489252dc03b0072003415580cb145a410c82d8d2c945b28b40fd81f9101a228403c807b023607346a2865d096e15cc80581c3195e073c6584a2d83fa07e4026804b008e3634665830b020d1b4601d8039007a07dc0fc80e302261b44406807900fa01340258049039a376467a8d711b1a346c31a925d26be3722368cd4d208628b4678939f1ade1bfc31b82330da20df43248de6945b406431a939d19ea35c492e89f11b921eac6fd47999a9a07dc0fe8dad009a1e6412f8079101a204c80c904311be200c42d80e526fe437242dc4ff0a2a41dc6d448039a9a0aac168905b1acd097e0fb81fd04bd1e660268d4d03ee07f408987990036008c06f85151b511e660898d4d03ee) (q (ReplayFast.packedGroup 6 0x228e02088a298ab01ac90b4c5180ae43fa627c46322e523060fb88c0915b07e44564c41887e0832288c64d0a21128632784a0987713b47594bef80da43b25dfc04321b12dc62319324968711bc378825920052c4e2f2933c95eb17942b6933c94b7179423d8fed267928b623f820f014a409a4e5c179042126461b1817b266125b622e87c092cf095486949658bf249fa4b1c77d0f0a1b124aac60108d61f3a4a6c5e3263125162fe8fd1121208541d487c0922b1f6c2fa860c91fb23f431687b906ce3f8a47ec2590dd6400a475c0d12611198e1a7869f0cc5239e0c88fbe91b71e0c1e148cf8be622be2ef860c910b1bb4436c7df01cd123e247821490b717ec0c9821490a33fdc23b48278c1a418c3e0481988ce49a2401c60908e21f3a3fac30f0626029494f474d88821d323ccc44107ea08d43a6d28b25451586020856125691cd62f7820e8deb11bc37687cc8da31dfc89f467188e2182407387cf0dd244fa331c0cf088a08d41fa8feb0532107c041808d072617460b390b28b8711c48de451180760b44124450d8a1a14442eb4553804218dc7f4453b8096470225cd01920863be2250c04121e9127e276916e85db01740a081df038d097e33a86f283db0df411941eb80b243320d0c27b072d038e1d282dc81bf190412f40bb8c8200bc0f54077893e01dc03082ec810b02740f6829080ef02ec6258077268a01dc04280df1a9a104c210805f00b6038c2508d8d199645f41718725023e21540d0886b10da0cb43259103210e450415588190ace092414083968943016c65a80df010a038c267811f0343020c4cc40e38836017c212805b061a07e46d68cbf099e2d0c561808325ed02160428d4881bf02140fd81fd098e038c24f84eb00ee037c6d88df10032017c02d8d9121fa333a03bc00d006201da06fc0df013235340fb81fd03420b4406e40df8342131c6a6842503ee172c20d85d103fa026406e80df055613fc36184b9268a011402f805b00ba128418691250b16079431b825f1bb2362487e8cc684bf00bc12f44b99ace36a401786d083d727c41be91d881c702ec62580e30343022403b40e39a9a00c404c80e282ff19ac02c86f9215a0942042c6a30176104c20d8421010a09b43d4827904ee1eb41ca8c5518da313c6398c57090e0de423a8b6c810b02146a685cb083605fc354866d0f3e1eb49c5417f810a02ec212841b061e05fc0d0849f00b64d5c25c81eb01061fd42128413129a0a1416941eb8fea104c20d82ab01060a340f544b98342003424f81f703fa12e4155808301b912e66a681a1001a02ec0bf8045093e450402d8083094312e46a681f703fa037416884a0897317542e585c30ba2365c6f18df723e2334a250d357084a106c1878969094212e41b788450df2441c08f8cba8973047c66344a1823e32e224fc0bb18950dbe01786410461068603b9345006206820bfc42508360c3c62a8dad1b0622bc0bf82ed80ee00c49a2417f9b5a01646db81f900b6017465f8cd71a220bbc42c8a91114e021c25c819313a502163478d4d0e521cd405d808500ee450417684a102fe36b46db8d831b5232fc02c84c911f905fe03b81fb03fa05fc018801885db09e462a84130836317c6398c5b099209dc62b848708ea2efa042cd4d0e5202ec212841b001a02148a080e305da017c0328c5518be31a462d8c41062613241738b4285db34dc041817f98be31a462d8c510992448a071c1f703fa037436480de810b3534394841b017610943fa8c4b00b6017c18680e3010a4d5c84e896881c7003421085d1220646e429d86c48177353421085d101c605fc05d84c705da0dbc338849f132246e495a86c50aca14ee3cf8756893f35340bf80bb05da038c1b78d3700e2104c20d826d04ee1eb4243934500ca095c24f87f5214a25b224fc4c7228226421b7cd4d01c61e6405d82ed0a7634dc1b782e51a9a02ec176836f084a106c18784c71a6e038c0388991228244ac03b87f5008a25a409b80630aa62164409849f003a007c63d4553a20e14ee2688d8c893f134467a8af11a350dbe2688df685db038c69b817f1aee0bb403b80671a9a106c212830d093e4d5c3fa80710826106c3d687b1090e04cc2a9896285db05fc0fd81fd05da019c00c42ed9a9a05fc6bb80e3084a106c186849f0176131c071920902fe35dc69b93570836109418680bb098e35348a08421271243941e484d71a2e37ac1d68b30817702ec1b78d44817705fc0fe81fb003202ec0718d4d228605fc6bb8d37084a07dc20d81fd008a01ac0338127061a127c9ab82ed05a20a0c07284ff0cc6008c03c880d1016406437c88e7093214ec30987a304a2368c6cb86150e4e1b8a331cd171b12378c6e28665213d14ee01184990c2618f41288d9a893f19bc47f42ed824e0bb40fb81fd1af2378c0108d0b00f20aac40680e52032481a176c1f703fa1c4c17682ab01ca13fc24f910723e6215224fcd651b1200849b1920485db21446b28d0b1b1102ee69b817f1a9a038c0388425083601dc3fa853b017635dc03382ed061a04dc852915f139502ee69b836f00ee1fd429d80451a9a038c3218071192e007403c880b0df202ec0328d8d220e127c6fb40bb8fea109420d8ccb026e02ec6fb831321d50bb60bf8d3700ee1fd429d80451a9a038c3218071084a106c6bb806b00ce) (ReplayFast.packedGroup 6 0x240622b87731202259298ec261061942de1b58fe98ec242da17cc2f923650bde7e889092066107c7f442f385ee101c17948b391664cdc23b5309886e178c0af8202a5f3112c23d4fe988ba3fa266bc45519ad4bde4188202a55b066c2fd83b1255a0852970c34308c2121a3b2c05b02151d7e3b2862c8eb7047471f46178ebe185c3ad42bd88620af20d0c1a107354b3604485ac9a1b1bbc68652c1801a060295dc397007e0e52958c313061e019485a52a58bfa117410a494588ba251258ac45d16294a8e2f585210b9a15c294fc33f0fe143ae23d8fd321d54a5e21d846125f14a3615280c521214a2e36c80e9062106e60dc92caa51319243674f7582ee091e123839899f333e43e14e7b9f163dd415c8e7aa4ff1934367527384b20c423e2c7730f8949b61b187670ec6332a84bc7bb212d49a631386cea4cb06e40d980188757115c2fe896d075608526a8c7b91aa1497601c803b073141c601c9070a4af11c46ee5255801a042a90fc0a9243d37c62f784431be14936221817720e148fe218847ca47720fc91ac82b03b135c666c844303ee17bc8e988c10dae35c465f52238eb205342ac50f188d243c2910c7691b7540ce2fe845d1fa22424819521b88d64b8290bc3930ca20e5a909c06b038d43fe23490fe99bb0d8c66e482385220a6402f826485530aa42154129904604a215fcdeb057d418e0b990628383018c0e05209853a0aea903c6070449481623287e325e948062828c6ca3fb118c7ec51fb84960a3a8fcc69f0e8d47d637487cca14b1b9485251f39fda11ea8f8c541091f17ec2474d81853e36028f4c5e323d147ae2f1843323d3055c10151dd835e4b2a822c76f031641128ecc5c7018602b23bdc5490ef61d8c6cb51c18ee6065471e503788ba17f481b92ee9f9f11747e751bf86c60efa8dec22100c63f628d8c44102ee035410451ad8b8a08828d2d0c30439464e018809ca313016c86151818bf611744b2819b206d45ee1c1842aa29f110412081770725450e1b18783078144fe862912180ba071a88cc46509113f3e14f830d200603a436c8fcf16291d36121874ca22b11841a38fcaa21b131c34450bf85320a4402f90bea20b00cc1cc4fcf9f9e4bba87fc1b92561424e2379092a1f31e0c4014cbb8d8e32ea87ac0d505a543c63c381bd078543b60c883b0a133036c84c50eb8bfa41a2856c3631d3e3f943dc90aca1b3112c1e8847aa1a70f441fa8f48a19b43140e34dad8c1211c46d650c586ca05041c946bd86ca0e5235dc7910fa5185635e86150d7542b61b18fe508ce1eec66550a58d7e1ac284fc76f0db21f1284ec0af213308d41a582d6a1271bc43778d76a1071d9c11e8398a0ff1b2416b467181ce1b9433850798ede4b32838c23b0725418e11d8398a0c3106416d4cf999f2244a822c96d206f3f3c10a503392da49b410a502f90620c9480950258d3e1cfa809c88b08f9402e37680e69fd34bbc8198b149f07357c6b18fe49ef7062c1e14efb8b764aea77cc5d91fc13ace3dd82a308553a7e22082430ece0e52746c1a9236135d606d8d749c1f1f7c7494e0b8fbe15aa703c69f069608d41484dff88b2085a6fdc1fb06ca3f8a6cfc1051b3d37de1208173073137c60bb931c99eb03bc22c8cf49bd7217c41a4de78d921cf26f1c241217137767ec80a51a89376622086c704860b6a6e8c609112537260b38177003135e623583630d3a1f7c6c6856b0f0635e437290a1078137162dd82109b873fb423e4dbf9fa611f26ddc443218936de7e982169b6313ec6a24dada05e019474f48678c42219a68fc8030f06347a6d4c25701120a526d1c41f08220e526cfc1030031366e0b2801890e3088443881c69b230d8c6c84d9786ce1d5a3ffc7ff13e1364612a83c0905b20b44484d8d86ce1d8c8324d89846a0e626c1c78120c1360619982d49afb0d9400c4d798ece1eca6bbcfe306ce18b26bac5ef042135ce12b81050621315e2f7844318ae230423f88ad0dae35c60b38018855313e427d82a89adf1cbc2154d6ba0e239c408c8e8e9acf048c7384d6588de40926a8c3670855345e2208d169a932c348344d4584423f64031810a9a83235c84082fa9a6f3f4c23b4d31807a12ba68fc60908e2200c1108fd90f02018c8c94d1b802e071a68bc2d507030e042154d118c1211c43e94d0d8de218b2516c5ed145933fe15186b099f3202423d4cf58bf6085a678c44f042d33b622280db05b133a637786b099cb1bb419c873e99bb11a42154cd98886315a66bc19b0bf60852669c23d05311e661a58798999f0cfc373873e999718b466382630781331e3be87850c59330e1b18e8c997f110c23f4cbb88820ce4121829f05a91b9e37386eb0c59067602a819c997300e492a4cb5805648ea0f5c4cf03d52c3e02590448a7b047c29e45b18cbe2c3a280c5b10a0132c626790cc995f19048ee4cab8cba47d2291c4d50a45329e26591889947012c84f46d7801e1b5a4c8c7691321326e22d92c0992f17cc7f3463f8c664df20f6c63f03d9256e190895a991f01347bd4af1803e2bc2645c4372519321e1a79296990711049514c7f805648fa63dc0271f05038601e80e098ef074488c4b4386662d0a639c439162525b62fe896c92cb115c4b24c6d805e4812634c05924ad317e19e92a493e300b44f84c5b888a49ca62bc5ed2511))))) (q (q (q (ReplayFast.packedGroup 6 0x235c7448d4aa86b19cc37e54338f761ee4329862ca8630b7c37e48d585ca1a9446a542f9b260e9c213841d0cea0c3c70482e509ca2cbaa16c9071d363852a15c65d0cbe363aa14c68b0dfe043aa13cdf31bbe133463254258c6a18cc6f45423a0f6508601a8290a83f0acc118541d80a20b8c84a405380a6461aa0dc7db258d4b863f683f125c1506631a84cb21b91ffe1bd87fea3a317ac8e88570a12b197c84a541782ae3f348f453c7812a4f1aa0ac6c90e85424e3db9092a533119494c54138c06118c1105411832241a41e7923a9fc711047f18eb30ded503e1598b1aa81b108420d83bea8171ee43dd862ca0fb41f403a540981a21472a03c05b013950160108078a807012403d42f588a60bd2854c66b2151370e6e18fc0a583005496048f391e6185aa00c19108aa0e1a9ffcc8b226a216a480c35d12014ff6193923ea7f711b43048ea1044206946cf53f98cde12f29fbc5df12714fd621b8202a7df116c413440987c210228a1c3df228535e61ef8d789c0f0fd4703453d80a614f236bc1f70dad4cd621993ee87db0f9c1f6506387e6418a674c2a719d12646221899083db00ac0f6454d886e4cd21b6c36d0a99109621280770d66104c16c43c780c60f1a907c02f241d46ee03191ba95eb10e457a52f380d64bca1cdc4431b9235f41cd4b2d88ae2cb23dfc1fb0f7d4aa62fa92a90c19130e2c084c2a7e71144226844b16714fc621c8204a7df10e458553ed8bea17dc2f98ae0a7d715941cb539781de4e5a9ddc44f10b54e9603490d09bff03bc6ff44c380d6130a009c013001a03729c2c67d0c5939ae2fb882f1fa2047c10b4e23a70a4e9471181211cd534c628a8d308eb71d6c9dd81271c454fa61b387c4a7cf1d9c1218654a7874f0c2b853e58c42130a9f1c43904054aa695488c6a7c3105c2068394830305140c04de388820b546f182d8a7bf497485c50af887642ba054c0a908553a762a38e9c99bb07e466e4a5b8872296a9eecdc908fd4f6e05793d9886608129ebd2150a394f560268ca6a25b49748604a37a25a403440e4a29946e28a41908a22946f0c9418e8a36a7a738fc25453d18c8a12b29e7c5db17ad4f3611d804107314f2e7e9923e932b257c4b8831b132929862ef85dd0bb62982413c5f5104d38fe2218177007a08226b3ce3f1acd4f262218d7d1b920e5a9e3c35502754f160c58386a787411c1cc53c1819a006274ec3651d394efe0b58570a6ef18849bb53bd889e11f29ddc11f0eb54ee63b58394a76f177c2ee8a64a76b17744d053b39a2211c48b88220a763177c9d7c5db14e94eb604c813a9b3700e46cd53ab8c96129a698c64b1a614e9e20b840d07351e2e235878b26ad4e9608d81171c413a3e2198431146520ee41d8119023a388241dce6b0246388a3adc75b1d1d0e1e2fb883b04290e061c383809ef31edc1b18f78a74701540714e3f824a049c7104d679ace38fa8dfc06300ca46fa566c5dd15992f262ee8bc8a73f110c0fb939d9afa10aa39ac0d10e692c5e2968b16a7372c3410b539788b24d729cac66521d14e4e226923f15194e462ee85db18014e3e2de814aa63717dc227931a9a37004c68d4761802a00340c3475f8ec21d7a9c6cc731fda48fa988c09526212c4e05b86b516254e2e0d78261078921d622a887485d3008c1745119887e44628d9c3e904aa46cc40c538980c6070a9c3c64d04910ee65df82490c9a14620e0c3b90855041e08381c0a1070fd484150f5846e43d217ac29d05e94ab606a816d04110ee61dc92ac9167112c45953859ce238fc08a8e8ea4ab003c92a5381801e00340844107802e005408352ad828e1d521d0c3a105e945961ae8455255920d60a0821c88f317bc0b6938087db069c41a437388f225920bac76902e90aee1f69164840f07cc1b982bb040d35d62228d74939717b422280d51395067e22b819e85ef119c17b538181ae082a876c3692701235646a824e8ea719e43a94db18b8e36c243ac83f10ea43b23fdc29d086a1fea676c6c919d9243e1a9890ea1db0d741e790eca7030fa44b3537f821e19fa822c46704aa11742fe8967208a0f0275ac3d31d694d7e11b935ea6fb0f3469b53798db24d4a9bac23905a522ce1e688b2a6db08e4148536b87fe1a7c14b5369802e005408553678f061f4a9b1c4f90bad1ab6356912487630f3c1d853618bd6175c2878570a6bf0364169535b8faa4a0a875c45d21d54d5e1b583c0a6ab0ccc12a84671f9d4d4e199825508ce400a67cc45119f115362a687568f8b1e6c3d287568f7f1ee41b6842a83471b643df419f8bf21f12004c1a30012067a9a8c3d323e6322a7fcc4631ff124060ca8900a69f0da41e153498326076299ec3e907814b5e07383031d411aee23586baa30b117c1f084869bd719bc31642bb86ee0dd48c282ba86e710d41b94b13a5ae37ac58953039fa6335a7fac2551fe9427e22e85fd0676118412a83e1267a4c0c42187d51222121c20784110782427c187529586a64a529a1c6a3052d4c0e233825506760f8499e8843122225b4977876f0db24c0a99ec3e1067611742fe8b15042a03a40c5921fa43e2062998c46b0f064a663f187cea46b0d4c94c521f883e259a7e6d2351065217e3ef90f8906b0da44b34307860e487a1b9c82f106a21fc42f83728813095419d84631f990dce20483730575) (ReplayFast.packedGroup 6 0x26c6328c531892197c0718cdf165631ac33a8c61118a15d47014cdfa2021be446b80550cbe026c8008685098e18d43198c5d18de319e2b2921496571eec37f870118ce1dde164927e81c7440437c88d70cbe026c3dd87b90f6e50cc62e86350d0a1bfc316864d18ce1c043798c6a800b344c13f8423083a0efc04d87b90f6e0014071856318e1038e3dc87b701c636842b1c6790ac5038e02580e30cae19e47088d290d56074c42c86f91026235c2bf8ded1a4e131c90a85670aca337a2bfc4d92439038e02587bb0f721edca19862d0c5e15fc3bb856301c634a23bbc7b90f6e1dda2bfc7b90f6e15fc3bbc5631c2115fe3dc87b709b237b42b1c57f0f250016689827f084610741df809b0f721edc2b19433000a2cac3bb94270f2650ac2b98d2b09a613646ed4d2b8136380c63040059c9e442c0028c6518a646ac62e4005a2160014695510b8f721edc6908d291a3a3464a1587930ae612dc8849418800b0e940e9800511861aac6f940058f721edc42b88591052204c002807b0ae6008c3c98dec9a57364c6878d8f1b16074c31a92468ac7026c7278d1304fe195c2b18d9318a6343c6c78da109a619cc6cc8d2b1026237c74d87971b3934ae0e984d3249e01ec644801f058e33ac70c8d9d0c6632c22b1c6570136393c689827f0ac619cc7088c711a52380426986ab03a6216437c881311ae349e927807b1d3632b400f8e1d058e386468245638cae026c7278d1304fe108c20e83bf0cfe34ac1d28c491a42347426985631a4d380e263809b18ca312426590e918ba311c6c2c567242934ae32b82530df2235c42b887d0c4209fc04d87bb1c06349c6c282df06660cfc3678d2b233e31946358c6720b318c49b94d2b8cae026c6958c65221e319a695c6210cae074c7f98d2b07a9380e32b809b1be637e484490591d36380c3ca8dfc9b0b195c12986f911ae2164409885710fa188413f809b1a4e361437f834b2216467c2678c64a33f026c0e984d307aa509c1b88bbea217026c3458c6503a60f5403d8d2b86e2006c1244d279892348469284d320b23a6c69587951a4d36166c284c71d31361659b8d8518d638242698b9c9b0b1edc5de86dd1771344e04d82970d26026c14b864728152cae6388e01099a37b23bbcc531b1e13346c5424f9b0e34546e588c51bad026e135827d0502026c12787771656131c8cf8d13242a440c2b384cf1b96363c6c28d1c9a2750ac68984cb1a32362c6e38dab0d561be446b879b0f2e37bca1287230d09344ea158dcb1b5e363c68e8ddb0d5618d437c88d70d0a1c8c3cd8e0299bf341463b8e1c96bf337c6878d8f19d636741d4857506f62d7a66fc3a71a26349c66f8d1d0c660dec3a588f7225d344e68985751b0b37f463b8cf69a270e9c5da4b2b8eee093c04d828104fa09ac5954cb38ca6228a595cd3b1a7e35746848d3309aa1c9432d86ab1a861be488188d71aaa1e1631986848eef026c2638b2f04fa09ac140809b049e131c01a877711f2485483d85830ace1e123bbc4c7006a1074211877707820bb483d878511f3133c47c4785898e00d421384150846194c2559103072e092464384cf082a108c1cb841d0782372c6d78d8f1c0233dc6fe83a706f61c945b04777884e10742678daf1b1e2cac339830f1bf20b946d78dcb082a1074211879b0f2e1e142438e031bfa0bb423a8cf7072e1dda595d43311f313546ed477786f62caa127c2851a95026e140827d04d60a1420e8423286e1be404d8dcd1b2636cc1278d210eee37cc8cf84e51c220f04a1784c28eef026c14294370df209ac6c9827d1b6642043db805918d244bc854910705be0e7ca1d857322163822127c7bb0f6e01548a483a5220e195c12694311c11026ea1b90810df20a0413e826b083a108c689809b077e1ddc8be865f11f234546598d851a520e9c897824f1a3a0b9427292491a4936163db919f1a3a016463490a9220e0b7c2b9910b1a4923e632f87bb0f6e01548a4910104a2441c6e98dd705be50d23bbc26b1a65026e135827d050250dc6898e8911b2406404d86570cbe1ddca15409b84d609f414094371a261be43dc87b701363614129839f287623e4a1ec6790b121e4a47cd0810df2441c129839f04a20b7c3dc87b711f21e4c33990ab1bf123e63dd87b70ae612dc47c543b850234fca1b86f900fe35726c2c09b04d650dc84091e5096a363a597c5811df91dde211841d04d60a048cf83c10f761ee4a19862d1b1619446ce89f119d61604176409b8136408c3bb48f9a86a37e23bbc26b0eed026e135809b0eef351c02c8d32813709ac140809b1a6634fc1d38d5c8137108c20e826b05020f0413e94371a261be43dd84270f6e026c186877711f245f417284bb19a923e63dd87b7197a0b9c25d8d988eef093c5978cbd0132047c4b0409b84d650dc37c809b049e34ca04dc26b04fa0a04a1b8d130f761edc16f809b1b420b9470d84bb8cea1bf204dc26b1a6609ac13e8281286e344c17282df084610741e0805d11f2361404d80990f761ee43db810b1a3615cc25d87770c5a1bf43a586511c2d36161358281084610741e08b989a271be46c28da70d56344ca1d8dc1074e44bc6d791e589ca4792a1dd081233e42ac6d7543784fa09ac14288d7286e36cc6c2865f1d3636f43448635220636aaa1cc70b1b5e19d46dc5437850a)) (q (ReplayFast.packedGroup 6 0x9266ed87b90f6e37b412485890cf245c43178793098e3a0a00dcd3f000a18d426c801b095e097c80c88d90d12490ca1590231b41097e0028d3f003612bc26c8635227a154412f881311be1a24921861b1b3a12dc3ff8cea84bf001469f801b095e1364285825f05ba36744f88cea85bb136431a87b90f6e012c16e857f073e0754a1e8cf68a1718d426c913d0aa2001469f801b095e050425b804b05ba15fc1cf81cd1a8e160490944b7828200fc3dd85d3085217242e08d8f1b4245c43a985ab047a0612257c4d90c6a1074211876f0cb60f0434488d911ae406437c90b11b1e367403589f119d61604164c14103c6071a00dc4d90c6a008c3dd87b90ca20b2432d868911b2235c46f90190df2204c89e84992162154427f876d047608d41c886d519d636540ea801b00f601f464480470226430465e42c98ca2136431a87bb0ba61ee421485c90b820b2431687530cae1a2446c88df2032204c89e825f0aa20e443b642c98f2e380212fcda11a0a012c0ea857e84931eec2e984290b9217046f687531bb506868c78358822b045412484d3009a194c69f87b903420b246ce85650eda1e941c88da504be33aa164d4330cae093e85d8e9a8343092408a943301361a0414b8d3f049e19cc3cb841508460b240d08bbf058e12bc25884b703aa246463e44b789a644ea258c01d003e31f2257ce1724663402164d4330cae194c0218567095e134c75188d71d36385c38589190b6232a428a8e14849f045412484d3009a12c4a19865701361a0414b8d3f0cfe093c1648e1d1dee3a6a164c6530f7215943b687a50722387c682825f8e42007c0ea90fb0d15093e269804d0f6e240c80086310c661bfc3bb810f1c2a0ccc5df8e1906e233f40ea88788493045404d8681052e34fc62980590492159490a84c70f2e1e946388c750e424002124c0592866026c20a842318de18cc12492150aa2159c62381a106f62efc1a5824f18e201fc3a588f6849f19cc6358b2b1715092602c84c7120631c40f5867318d508e6021856e822b50cc329809b0d020a5c69f87bb0ba610a42e4841d0b82108c08a8c5318c21d4c33a83c118e231ac1d38b2b013610542118cb309ba311c90a856518de06841bd8bbf06962d8208ad43301361a0414b8d3f0492045411c8d8f1bea012c16493770a2a326426d8123245d08e608a8d3f01361a0414b85c90ca617043dd85d308521d4c20a84231966137490a856503422efc1648d9504723da208ac005049e01ac08a424f8c6234fc04d8681052e0924a1986571b1e093c700825f11b2238ca1986731bf21a9435b84ff208e167c915425fa866195c318824f1c0219cc82c8df8849f23848584249a8661bfc3bb82491b1e37d402586310e0237e43398e011206131c90a85670aca33dc4698dfc849350cc32987bb0ba610a42e485c10ea619d41248e1b0e023da2124d4330cea1c2c7098d990c62012c48184c7242a32cc2b28d0111a6385a11cccfd11a6385208ac58109ba12fa071c01d024601e2002c09b0f7210743db8423077e344c13f800518b2361c6e68d150cbe038c6eb81150472371c74a82490ac6372a124c65f0096235c46f86f92102204c89784b7032a15fa11cd4330ce6374c2e485c10f76174c21486530ea6372c13f8dcd04721e5c6ea42398c6607aa08ac4d909a6371c6e586792865038e04d800518b2361c0258d151a2609fc6e684150846440442c86f91026235c0718115098e13642698dc71b9632cc5df93eb2429045631f8dd51c3233bc00f921081c7344c13f80051b9a361c68a91010df2235c32f809b18b20d2c1648dcf01c6134c6e5825f20b2374a071c6311b0e345488086f911ae1dbc32f824f0d0e097c3808dd280370074318936e8013142c24c40059a2609fc04d87bb0f7200143b780e30036364c690804b074e19a485881d310ae21644148813022a377c011807b098e509c43c83710e66092411c80090c59092698682491c1a188442e889a8e67003401f8cfb234e43a208ac27f1b2642c442c881310ae20a40e983a70ede50cc0048bbf06e221e2004c27f1b26012c3db834b058e0ccc1a48c9d003a493c03a84c7022a33449bf810d00ce084c25f85730011006e689800501c6108c20e83bf00361ccc3bb88c51a1e36541d481d30c621c045af89e5098e13646c585a324292316399865b01c642c437c88d720b21ddc6a7473381c61bfc1a5924111ae237446f86f910fa204c8588d0f00920ea40e983d50afe0dc45df8d8a8037001432d8d1301c61dbc13f8423083a0efc462801b06962e6c6878d990092074c399872d1b2a136c31886870f66237c70c881319d6007c03d4b9b918a012c26d9000803723143bb8b9b0c62348c00d8d949737196c34288d70df22d7c8588c491b312d7e5af804b12052d7e68783a903a62e6c2d589e4918b196c37f8777118a36546878d990c62312434488d7210231445af4c4989a62d7e12f8d8e918b1bfc3bb865b009601fc37c88d700363494691910f09a6097c68e47778f761dda00dc04b00fe1be446b88591026196c0e9887906e22314481807b249e443c317801b04920b241638ca0918b074c43c8371009601fc42c88130afe131c26988c504be379490a8cb30aca340463b8e1684bf1eec3db825e918b1dbc2e485cf0b16376c90a85510ace15945af40e384fe) (ReplayFast.packedGroup 6 0x75403d407d9be613246ef4005800a01f4263902d05b901fe02481d30afd01f60e5807f000a09a4133826d022a194424d8dcb1be636bc09387250136376c03e868a8137001408a8651093601fc04d8df504da37cc1338daf0e4a072c3dd824f09fe141c36a82d11931093e31a80230d06126204dc00504da01fc08a8651093637cc1338daf0e4a026c3dd85d30f721704359824f0a3213c46ed850517d642843a0424f83960014133807f022a194424d8daf024e09b46f982691b9650cc32b890700fb237c4098c6300fa34740e681d519ee159481e411583960014134826704da093c08a82dd0cfa126ca19862f071612c438b868711b2237c80c881303c2371c6d58d19024e318a258cdb31bbe348409380230a0a01249b2438b80da19f491e42dd80fe351a0f0c0231f01045603f8005022a194c24d8d46822b0b7412781cb000a09a413381e10c9a08fc11e8dcf1bc236d470a942d024e236446f901910260e2c4f88c6300fa154467e81151a45078616e824f039601fc00282670f76126c6d78dfd1bb61c9474d8023032e236464c901920ee13fc0f08df489371eec3dc938485bb01fc002826d0f761ee46f98e050cfa12da127c1cb00fe0014134826704da1eec3dc865728660b7412784b71c09093e002826d04ce09a403f81cb0cae50cc16e849b0f761ee432d84b1024e093c25bc64d0c59093e6e78f690d16237c4098c63049e348a258c07f000a099c3dd85d3085217242e084b0893701fc00282670f76174c21485c90b82126c392865b096336bc6e08db50c9a1d4a24dc00504ce09b43dc8db31c0a1c4c32693831c110b7616e871f0e2e36ca16ec2dd1b8e377c6d58ddb0cb6049c6f6868b11be204c6318d190b12126a16ec6570c26008c2828499113a406440a88d90d1637346d98df3024e01b403e81d3247a3482127c583093501fe04d8c4d00fe00141368d4a80ff001413387bb0f72134c03f86532142093c34587250e1636e2127c4d30cba013485d407f89a60134002826904ce093c03f8da71b8e375416e823b046a506401188d911be4064409881d00f213fc0898121023632448608cc480ff0134653807e85bb19443dc876d0aa25064806838a80ff093c6f4807f039a07540e98cf31a3215a481e407f849e37a400282671b56134c32e804d00fe22a4453881511be01ec9278907003e32546f08cf30722144203fc24f1bd2194400282671b56134c32e804d05ba34642588c9500fe237c409807b003e33cc1c891d480ff1eec483868b1bc21bfc03f44b189a61ee400e8121249e4dc44098de111be41749c18de489371ee43db867b077a1e4a16ecc510f2e37b2127c4d30cba013412740059a6600140e5c09b189901fe168927e800b01fc16e84d303961be446b800504f61eac24d91791b79126e03f81cb0df2235c16e84d31d1201fa1c5c63509b244f216ec1cb0df2235c42c881300fe197c002827b0f560b74a19838b009618c43198dbd1bfa385426d849709ba4504654438b89b61a1c392943885bb00143d581cb0df2235c42c881310a6406403f827b284a136c32f868705ba1c946d542dd8cbe1a1c0258023103a14bc03c41e185a21b520e5c07f09b601fc002827b039634ec1c587a705ba07844828dee85bb008c16e438b80fe072c1c5849b03c3012c002827b00fe072c69d88df1026125c46b9081220e45f432f8253073e14ec16f8de51992325405284b12202346403184b71bb642a48e285730226078403c801f19e512de3dd87b7097512c66f287bb0f6e50d46f6449b800a09ec03f81cb1a760e2c46f88130046049c622438ba84a490a16ec6350f720e2c328876d0aa2126c80692428397001413d8d3b009601fc32f80050506441c0e58725024e0b741c583891c2e3404319801f095f1a1c8ba8c4485bb012c883917d19aa194c32f82530f76174c21485c90b8212bc70d87531bf2476c24b807d194a144470985b111ae420485481951a4a018c16e44af8096441c8be8cd528661dbc880867f1a4a019c16e8ca523b6125a16ec04b0a220294709904d0b62050446f8d011026007c03c41cb80fe3a2403f80050cbe012c129917d286619cc16e853b05be12bc25b9101092e0e7c3db88d7210242a42b9810f07ea0014141827b0962072c2858c788963142c64041cb850609ec04d85c9083a018c0e581e10962044c6ee8d66896301e4258850b8a221ebc3a344b78096125c1cf8cdb195a1c94093807900fa007c0e68d05071214447b485b111ae42048548573032a34a4031904e895f1edc40988df28510b76a1986730cea45f46668e0122021c940938d1d23b6018c025849700f2326400f80a524b233da03fc0050506352a002c07f000a352a08ac1cd218d01fe32386932815006e3dd87b91bd5001669f800501361a0414b81150036314c62e865f0c6a432c630807f0002014462182dd24861a142638b2b249231aa16ec65f11b240642c0806b0136131433a8c6b1656026c0cb9077187e13fc12fc03b058e092609690c080ff026c8658c610cbe1ee43db824911ae1be403f825318e20e7ca1e42498136432c630806b0c6a197c2c0824918e2240c34284c71656444c6354249a21a45c200dc115003601346538d428037045404d8681052e34fc002801b1b16012c12490b10df2235c26d865f2002443c37f87771bc1))) (q (q (ReplayFast.packedGroup 6 0x18143c087ca8b9f0d1418845c980c246a22a9c11d2119126e0a081e30b02484c03590d108d2315404f848587be414a211c725024e48a21e0c65b0f090bee390868a813f159c0f1915280fb159c82840299a5200a46b187a5000a108c20a8395083a1e6c1e08d331a5e34fc6ae8cef074e2d8a014c49b13ae1a046948005053212146948005082a108c01481e90726027a014c49b090a01f46b18d2913ae40b417d8029000a351c6978d531a1218dc02b8cb0805301f401442fb8052017c816800505f617242a98c8d1ad236bc013863721ba236482182330f4a339a2a9c2fb0aa61c3434588d91a8a410c2e484150b824864648907318fa00cc25c8c95041e44a22e4c03123d9154e0028df91af618dc86e88d9208648b48fb8ca485f7154c6a9870d0d16351c46b908105f632da2a9c0051ad236e46d78cc10c6e350486e449b9a52126c2428d630f4a00142118415072631ec5b9449b9ac634a40028415084609c424d87a50729126e6b18d2913ae01f424d87a5205a00146a38d2f1a8633bc657449ba05a107421180410ace12b4310849b20a200540a082650f360f0a24dc005039a351c6978553189912164eb902d090900a63dd87b7005112162678d46813f2dcc69f8d2f06ee338a03ec07d04e2172403e8d6313ae40b417f841d0f6e09546bf85931fb2422424d407d9ac634a44eb825704b2027c213841d06261a040028299084610543d283950b82121403e81e922b204ac10781830b3635b42e7407d883a34a420a84850f721eec31680050846358c3d2839513ae40b42e985c118f6173c2d4859b00fa192c01b809d1b0e12a203ec68100f9173e6b189d7205a1ee43dd862d0d021edc3f887410c9601f204fc7b90f760964316825504ae358c81687b722ce467436c89d70d0234a400282991ac61e9416f85d3082a172420e85c10f6e19546c080371ffa1fac7ec8d8b1b1e173c0f492d108fe037404f8d471a7632dc32e84cf023e45422e7cd630f36275c2e485cf0b5a162c0c58d47099e276a6c7c005084610541ca85a30ace16440e28c7b1a7e338c4de8d089b1700dc28f81390952168c04e4d89806e12a26bfc33b253d35b66778d2e9aab0084a0144b98282077c01984b89a970f3497c4cef99de34fa00dc6450035275e6a587b90f76275a681c3d121d533be1bc8d5499cf00146d38d6906f236f263dc00518f635b46bf837b19cd31ee681837906fa33ba4edcac5206e1edc5fb49d78d26458a4dec1d113ae26f40cd89da913331ec44c80e280fb01f45b948f980965012177c09d00660842028c2ef00a242523fdc7fb111501f647c807c9b0f04ac28f4d678cba142a28cc4d10a31353e26a8bf09a8b00146974d2b814a00e47ed4d298f5e358a5a7cc1b169e1b7460b4d27822e265a692c44f0866177c10288311cd6404a61fc3d3187d08060ab82009a47119c14f83631fca37ec0fe842520e200648df931c9a43107c2088392932f0ac44cb4d1d81824f0268cc0c923191936326938280074544001908c9a2b008c9d480789a2700448774d0f829a3f02682c3dd23c1340618c83cb05ed33f6192923e99f711a40d583dd10f5334614f8cd099ef04049944cf386c640ca61ac5df122a30d42c14ceb9e46232266fc29f066e0c4a66dc42f07a611ea66ac3df206533462369274999b1e1c6114cc9a636438417392a8998b181c31f4cbd80e20a62659c6010f95160e2198582995b17042e4861099530d1c7fc4c8f88be323a651c3d920a532862fa8c9a993b10f48034c99819e0b4a649c43923d1323e1ec887a99130cec6224c8187e24a5a63cc45d10b531d634e874498e310fc8db42d5884e0b52367c6cf0d9931be3f5861098d702549b543e387c63fea632c7d525c5318669b93ba91bb10ec46e463f820218fa62ec0af027131663f0861098a7113c9fe4c51889a11f2624c7d718910b5600282d4989311749544c47829a02bc1004b1388722c4a622c43f0909310e0808ea0987f4eec7e9934c98470fa49834bf38866505a5f6c3fb0fc644625b0c46516c12fae3f1927a9737039c3cd8d1097331eb43cf880296c31f8c96e4b5f8dda4c4a471c46f11c52cae61a847a958716ec2b849f188e20c52483c15b2821241622c93fe920710ec3f3846506ae0fc424348f788d206ac43d48ed86ae4a1a471c6ed062523862f780d1042123761ec9198904310ec41048db88e24c92469c5ef25f923161b1846b11b5226e2668e4490f311c46a2485d9fda080a410c36307b20e5a3ffc36307b2117c1df47a788c64b9a3bbc3f51b111d7622d92a88ea711ac8a147338bea506a367c8070d9d1ade23192388d4b0fbc857468391da03de41080f68cf311d479a46699e8211d4799465188da4c92323c5bb08fd18fe2368fd88c730ce48ef461d88764b8230dc349046a0b5a2c4c833116e155a245c43b0915160e228847a8adf136c31a8023093222642b145698c661c6415a868511b2238c47886b90c3a1d722b1c047023a136c03c45078092141a28cc04d0042324a285c6370d0d141e01081d300f50cc62838330801318e400444bb8c76507a25bc637195512c633584d1024e328a257c7bd1845126e5f68bf31732460456142dd8cbe049c39284ae849f012c84a40298cee1bf2004c0290011072e1cf857305d9045646b90810cba323a04dc04d003e) (ReplayFast.packedGroup 6 0x5fe75d81df1de502160bf8f5d051a392c2738f53093e3d9439282e31d22211c7b582e5010a044c09589971ced02162738f53051a392c0bf8f5d093e00dc27080610632089c125808485c70a34725817f1eba139c7a9849f1eca1c9427082e322fa349c08f88551cee21ac8a0832d05663da2273c4ed1d220a34725817f1eba15f47b59249098e139c1988f651cee197c392919a8afb13b4748828d1c9605fc7ae86650e2615f41988e77006204ac8cd8f6509ce393a2bec17f1eba0a347258061098e13548208f6489df479477944ed851a392c0bf8f5d00c2148c8ab8f64851b0a347a984d709da3d941468f530c82012c093857d19c6342c7b584ff0a0a0aac8af8f6889db0a347a986410042136416e428d8042012c0bf8f5d09da3d9431b865f051a441c8be8f6b1d22492426382dc851b008442986f920860a3491684bb098e39dc8a08f6889db05fc7ae84df0c8a19bc02584ed1d2249247b58127220e216445184c310263aec5788ef289db05fc7ae84df0cde00842618ef3161e12e63d88f4682ff089c25c817f0f620c648fd417f82fe13b42648f5289db05fc26384b9006e19142568551220644ac7b78ebb03da0df4479417f89da05fc72544ed804212e433580592246049c7b588f90cda203440590430df212ec1288f6905be23fa25ccf650c6e12e42768e4b00420b72276c17f0973133c7b2428d804218dc405884511ae01e411883290d0d094e37c91ef22fa3a420bfc66b21fa3a440bf8f650c6e32ac12988d723de39da0bfd0fd1d2205fc73b803123de04ac4228897241e3d4c27691411ed20a3431d84bb05663d1c015822f1d760de48e48f6e82ff448c7b5866b00b20cc41588f53187613b427f817f0972211442486f911ca094416f88690c2a3da225cc027063212ec9068f691ede1ca43d1828d178105fe33582531eca19b437f871f0e4e3da47b986a90f4605fc7b788452419094e39284ee839719ac02c84b910a6228412981cb2151393e8b7907b1eba0a347798e991e8d15f6093857c9c3f008474880a500ca409c6988f5309ae4d048988f5c8afb23e42be935887171c3432c812709b64d048678f5d00920e2c7794e1d9d7612e446c4e1b91320ba470bce771a563aea5e0cf471e7a3dcc2468475178138563be836b0785384e00684be9983087c10e85bb198138462b38d308023004400681c69c1b0d249574e0983f64afc2124e038fb627b2700cdcd0a9937fe2198c369bfb1ba42b54df9879a21726f9c3df1be50b1600282c48f1b11843c64c3f885e30fa100c5e304011e9e21d87a6892f012c24b4df5869e5052480c3cf1201375e32c90589b330d3c6eb4ca18fae3282651c46f1b31005e008801692ab117c65148c587be2312029c4cf00a510563f0895485ab105416a4cff8d8633fa103c439040d21c68de887091fb32ec47e4c57a3a6315a6f9c46724d937be22193dc916710bc4594ded87be42b26f5c609276537a666c93d2870300141c0417587ee05d23e7c353253519c63ef86708f1318143c487ce9bcb0dac3ab417182e235d26efc44f19f9377623287e30629350e88e8d431d4133b614f8cec9bb70ed418b4b2b965618326ebc0d320fd3756237842a9933111464c4da19b424d326e9c4c709a646847af4dcf804e41d41184db7889e4df466b41198866113c2fb847d023236da6e1c4331b85179621985e50405373641888c9119d372e3d08797073136461ed8d909b7b180c1104da191123f444848dbc8573368473a82b91cde0acc7384dc78bee41a26e0c31b08ed36fe21991f323d536f658a928b25dd36e618d8af48f871e8440142e1921221fc17087c29b6b1fb49714db38bee37fa6d7c8370bc136ae26a8ffe9b4f3df47c582b11cf917ee2fd81931a51369621b93509b430ae479082b11e710ae615c82b51e2d0efe20683be87630d741d84d9d879a45926ccc6ed0fa536566cf8ea0933326646c9c5330a62269a6c7c5371635362e4fe85371249361e4fe852b13e535ee1899383061935b629b8ad29ad3367c1894b0d961a08526aac36307ba0e5a6a9c44d06364e325ddc44f064236fc6ff4b3588a211345dd8c431669351e0c983869a8b11b4080821c90f3182443c4c598c0231626a1c0f91fb5313e21f85e924c6313c23f4c898be631323c6c3fb1911005e00b801527911e263c687890c5935062ef89149a7f4484008907a989f504c6958c4e9a7710cc059902f27e134ce1e98d2899df1f6c66d46e38fb633ba326c29f061a3fc432682d28d071a0c371485d886621742c141dd83ba20b423d4d2f83163f447df4d29889e342691d821499df114441342cf832647c2162c2c5059e10aa4dec3771379339e275864b2372426c2864539899e14e4847918699c7008c26b804b26c9332e7ec8cc1881a083a65bc05b02564562652c43b25d9325631383df06c618a43108cca92ab1e0c4aa46d58d521b52425c02b0d0e3ddc46c815b109507c602381f09923073c6aa4c8d80ce12fa63ed17d0afa497a63dce91023a392a626c5db0c19276e2a085f30aed275e0d381af1a391ee63ee83868b0f134492d458589ae48022afc65f009618dc010855f04a6161403d83cf23c6490a2c2c6372235157e32f863723150926166824889fb130425f86270b0e161428684ab2756003c27e855e8f0b012c92988f88cb7)) (q (ReplayFast.packedGroup 6 0x2fbc13883011e4e3bcc2b98e4b204241cc02481cf027e0e7c07a400f80863cf403a8f6502fe010c79e81171d76086479382b1056e392c025802b001e003401e8e770f563dbc0f68845109a1be4409825111f2460c16f811302163a42015c2191e4e01d47b282b1056e392c31b8ebb00563dbc47a81ec805701d47b28ebb0056193c2b284ad09ba3d7407082af1d210ade02182871e790ac60218f3d04360a1c725421b80ea136c7b24219808609ec79e419d80c2133c7ae417f8cbe045e1378f2c817340b47964043808615cc0ce8f5d02fe045c79380751eca440c7b7863304d63cb42678cab221242a2021c19d1eba01d47b28725099e01d47b2817f22063dbc319819d1eba197434388d70df201d47b2817f22063dbc31981171e4e13ac82384ff0ca6421c2a8819d1eba197402180b91d223aec6ac8d5d050209ac7a38f2d06f64e8c129912f1de639dc1cf81e70ad207147b4821b19cd02a60858219015109fe8558f2c833b05fc08b8f2701723a4475d85c90cfa3cb42708657191a15cc2c082811de643a47a3417f80ea3d9475d8e4b003e05fc26d8e4b1e5a012c7b28725024e489a0bfc1171e4e01d47b28ebb04d23d1c0ea84db0845045e05c8e9100ea3d9475d802b010a18dc79681171c9605fc7b4864b033a2364821922d20b639dc15585150daa0e2c7b5419d9eca067425b8f5c833b02147968f65044e0c6433e827f033a19f4032916706161aa414c83b3098a44e437e872b0f1105fe72580851e5a3d94015822706321c6425d884d2086204c46c817f1eba19f413f850b192219647798f6b2742459a13fc4c721cd05fe2698d66822f3d9408b904311b20214796863719563d7433e85c8822f48b482d84bb1cee0aac7b4851521ed02e603a8f6501723c9c31b811702fe392c2708f5d00a64424655417f822e131c05c8f2700ea3d9475d802b008e046c0f8925102fe20344098e771ed2410c46f864b0a2a416c15586d5033b3dac32c870d0a15045e05c8f27010a3cb403a8f651d7600ac08b8f690e3212ec82188d900ea3d940d086370cba1a120bfc0751eca02e47938ebb005612ec42688130e3202147968af1244a3bcc62a8f5c822f02e479380851e5a01d47b28ebb005605fc1738f6b0cee0b7c31b83190c96450473b8117014248b41588dcf109a13fc40984ab001a00dc1328e4b05322bc41da8ef282ff05fc7258047023609fc7b491411cee349c928819d0e1a134c0068f6b23423d7213fc71909760acc4a9417f810a3cb401b819d1cee05fc0d0d02d1eb9067631b81170142349c1588dcf0e3213fc8dc8f6882ff197431b91411ed21c649a384ba817301d47b28ebb02fe007c725826b017105fe0bf8e4b04d605fc72580751eca02e6796917d10b21be445388d7017201d47b28f2d0cbe194c6ac8d5d0b92018427086751ed61c34140819d0d0a375c3198f6909fa3dba0cecf471e5a01d47b28ebb1de631dc8818f6e82ff01d47b28ebb02c207547a382691e5a45f442c88130ac505860b084c70845058692f880b210231f4796902d0173014c7ae40759d76058474880751e7a02e47ae849f1c96007c9058f2d010a3c9c824806b1de62c3c1418f46817301d479e80b904f23cb404282851e4d02e675d80751e7a0584748811f1c96007c26880b91e5a1ec47a3809b055e2034309904304ee09b47a391e71e4d01d60d08ebb02c23a4408e801f008e0a2413f82731e8e3c9c796817f06ee01d4406819d20863bcc11984e30c263d74157c4d10aa506861458e4a82c30684031805b00ce01947798e4b1eba3cb40b08f27045a12c425c41a19d76068479390491eba13a490a85651ede09fc79e82850506392c7a3817f06f6161c408887d0f5a0f5c7b9422d84fe3cf20d0cebb03423cb41398f3d0056191415784e904f2392c09382771e8e05fc1bb82b70aca129c25684ff007a39dc158822d1092213440d881320f90ade75d8f4706ee392c1138f6f073232d448d804d03de138c7ae42af84e6044c79e84e904f2392c09e914124163da47ae863b056614620d0c0851e7a06847ae84df20aa49242b98f6b0cca0a247a390e9051b160477941a18056021479e828b1c9606842688113025a23e49a08e77101a3dac821830310d243247b44161810a3cf41458e4b0042191400680631de613a48959117095a3aec7b78551039e04fc0b041a1810a3cf40708f650516392c1448f470342131c2688f5d20aa492489585810ae63dac75d93951de506860708f65010a3cf41458e4b05123d1c0bf8021009601ec406880b208642049018f6f03423aec8e484df049f42ac7ae41a181c23d940428f3d05123d1c1458e4b0042012c0bf807b102221f4406904306ee31fc11982ab0c2618ec7f98f6905be1cdc0d0417f83aa44ac75d40e1810a3cf41718e77007a029409680e11ed21c5c1278e4b02fe131c143910320f632dc1468f4682ff016c0428f3d025a00f432f86370d0e236446b90430df247bc7ae84e1013a0a1c7a39073229205fa127c2e31cee021479e812d014a03847b487170c6e03a46ab8d5b0042136c2d8824f11b2235c16f90430df2416c11982b7055e21bc0f58f5d00ce430a171c0e9010a355c6ad82e31c96012c26d812314561e12171c0851e7a016c09784eb006e021479e82871e8e440c83d9159051b3dbc7798c771d75) (q (ReplayFast.packedGroup 6 0x2141448f3c80570084796804b001e3d4c01180430056216440988a700f6074c77984e3049d010e00784d71ea500ae0108f2d0096003c7a980230056225c44e9081102a01ec03c81cd03a6044c03a8ef309c63d748548573078d00ae0158f5d0086138c779404380423cb4025800f1ea6008c1d29149119a0934332849905be3dac43485051ed100ae0158f2700423cb4025800f1ea6008c6ac8d5d118631a48978ef305be0e7c03688a9102a010c03d80791d760734089803f0282213c7b7863d227a15440c28383071a018c03ac02b1e4e3a4408d822c80c7018c054810680db008413f402b80423cb4025800f1ea600ac1748ebb00da203480c904306de0aac0078f5318da13fc0108f2d010a3cf402580231132161473b8f690072457c1248f6b23fe3a42036c0211e5a012c0078f530056008c038850700f23bcc70d8c7a80570084796800f1ea6008c2668f5d09c63bcc3d481d3074a20947b74021801e3d4c13c8e4b09ae003c7a982791c96008c13b8f4704e63cf41368f2700ea20344079019208621ac63684bb06de480c27f8f6905563dbc3d1915f1ee63dac388847504e63cf41368f27001e3d4c9308e7700da3aec13c8e4b00560084173832e80eb01b475d800f1ea609e4725802304ee3d1c1398f3d04da3c9c0f885071d223bcc69583311ced01b60078f5304f2392c13b8f4704da3c9c01584d70d19010e266809a8057392c09382731e7900860078f530046190411882ab09ae126427f85851ed2457c7b580391d22483c05281131c3e0392007c00f1c9600847b2802b04f23cb2015c0211eca003c725802785160a1479e80851e4d0086013800f09d6392a007c00f004244ac7b2402180ea3cb40158f5d004e131c03880211e4e010c134806500d23d1c7488c7b1de6014c44f8c62804301d4796802b1eba197401082af1d2201940368b111e7901d60138121093a042c40586f90a760b7c03a8071001e01040708f27071209ec5df8f3d100e38348be81870ec2464474840e18242042c40586f90a760b7c40988df101a410c03a865f004e131c03880850042416c28580e11e7a0aac37f87210e2e3dcc7b484830a2a04d41ac41218216204c46f8027098e003c2508f6f0c66490a085c027098e01c40858f2711f2038463d410b80ea009c263800f0ca60e2413d8f3d092e39dc085849d1972073492d410b801e159c91540758cbe009c263800f1e8e01d42af8f3d1e4e04840858e77058e38647b78e9b11ae420426390ab09ba3d72090c65f004e131c007880b10261be446f86ab1d363bcc7b781410942386440382388217012c26380e280eb3d1c3408071063201d473b8297003a009c263802b1eba01349288f27008601940348e911de6074c0b04075821600ac03a410b86321a04038829680eb3d747a38075008601a4085407586321a0465e404380da3cf40158f5d009a197401384c7001e35646ae865304d23d1c0218f6b00ea39dc00e812126e201e47b488132706237c74d8f6f094238643a8874f0a1a0b1436487c90612043a03acf5d00ea042e77981d30cba009c263800f1c223da449b858680eb003c02081410032159c0f18075245501b60158f5d0cba01b47b5830104ce3c9c01082af1d22042c0898123218639da085d2250e2e44dc7b4406d80563d74021c04d001e159c65889190c6239dc6988f6880571374013c00f008247247b786330056009c0218e4b02163c9c0109203208623640ce92b51ed2375c7b584db21ba3d7403691a0833b159c007410b9b0a003a07ac26b1e4d010e013800f23923dbc01586330082159c13887f7242a4ad479e84ff1e4e3da438c82b306f208bc424904311ca23649a586b8804f003c8e48f6f005618cc7968567242a3c9c01393a30abe3bcc72581df0085009e0078567242a3c9c796802b23923dbc0138e4b09a600847ae92030936211477986f90d55009e796800f0ace00ac0f480431de61aac4299043004d010e020814100ba03d400c4027801e07a47968567242a3c9c0428f3d008200ac8e48f6f004e067404e402784fa04c47938e77004e480a015c00f00563614793402b9e8e003c8e48f6f0c660104021802b1e5a09bc13a8f3d1c9600842b387f7256a13fc7b484bb0e320acc424904311ca236435c86190d0d03d602087f700eb1b5c837402b9e8e021479e82870086003c0208567256a00ac7b4404380863cb40428f3d050e136c725404384ea392c26981a08057392c025865f0042003c8e48f6f0c66038438b8c7b219d003e02180f51eba00ac0078f4700ea3d9475d84c709d6392c04d881311be3a6c17d8f6f0f4a3dca021c04300ea3d9431b86331e4e319c7b7404381ea3d740078f4700ea3d9475d80431e4e41cc426881302163dbc8818e4b09a6026a085c00f1e8e01d47b28ebb00863c9c839904311b203d47ae802b099e3a6a021c0f51eba003c7a380431e7a01d47b28ebb246209f472540f5801e3d1c0218f3d00ea3d9475d84dd01ea3c9c13392151e5a15947b78c77165e3bca07ac4dd0056003c7a380431e7a01d47b28ebb0c6e41cc82188d901ea392c8818f6f0d0a042c7798c7703db09c4796410b898619d43858f6a81eb003c7a380751eca03d4796821b0abd03d626e902c8057003c7a380431e7a01d47b28ebb0cba197c32c8f5d1e5a3dac26e826718aa) (ReplayFast.packedGroup 6 0x231a1c5c5e90fd10e263b78c8f274a2552052c469017602948b9438388be0f8462243798d2e1b1c3a3437790ea41a21b7c45106463f1464d4331876e0cbe0a3832d80d2071a18bc6e706250c260868e9285f711743da81f51fa224241d5887e85d30d8c1ed904484c70a7c2338fe51f9e354416a826325910b9e20c903285cb1fbc94842e388be0f6467942dd846a4b42168c6990e8d0b363b48820858f1ecc34b8de50c590ade3af87b30d2e42dc31642b1854a4992157c2531fb109ee231860704f61ada146d26504390a26303933304490a0e3b7929884ff031406b8018845f11c46a141ad91a603442f7847902c608ba03fc07f264e05b40b18252814f181c2a185ed03ee087c7ec8ccb26661074053407f835a4c94993807f082e103407e847f271e346213dcd2b0441077e23287e703bd09de2a581b502ce39b2137c6e90cb506be0d78267812a07ba0d7c1a7035e346212fc253198108be107840d04a6087466581a9045e3a32129c0fd235d09469948249235d093e2368d9f0439093612484690bda08747ec81b30b8e34640708230849303f4991423983423a82118d027229908be2e380e0834303f40d0422da4ca0bb210dc06127ca421210cc7ed0f4d07c6231807b207507b63ed847a83c310fc23187ce83bf0d5c80f41cb89f218b20d1cea1249237aa0d0c0f9204e234a0cec40d24c5065e25e84bf0c42003425541878fc2039a0bfc43307a615b4645416187a236fa095c1951165048e2f181570b1247aa090c36321e1012e2f3804a8237180c2f48610822f2024629411584aa0fa423391b305f20c5a085cb5101de2b4a083cd9f044903d62338255061e368420f83cb2089038e233930481c3346478a80ac81bf0ccc40c40bb8c06499411040b988be0cec4b3930704aa107c3b781a3061d02a62fa85f715b5026e222820e810b0404188405580aa44ca03fc2090416103403dc5bb044101e63c08d1080eb110c39a406da0d23f4c7dd4063885e36da02bc41b0b961f42024c9091fa217f4024821480a705242eb404b8c0631ba024d2b312d9010e3ed89b4805f09046be402b820a040c00c926521d9008e34f833f0043508414b400f87760edc2154009809e028440f400180423d940078f5309aa003c7a980211eca0004725802300123cf4015880d1026406446f881d03c23a5c17d84ff1ed239dc7b982cd0e721b4a015c021001e000402184f11ea6392c0118f650ac63a44033802f00963cb433e802a805f008400780011c9600bc7a38f531eca01fc77980230ac63a4403d80e303aa385a017c021001e00040048f3d1ea6392c0118f6500ae018c01788d911be4064409881d03c23a5c03c84ff1ed239dc29780e118f500be010800f00123cf402b8f531d2a3d92004c0091e5a0004725800f1ea6008c02488df102607c474880650086008427881270cfa00ba028c647044101260108f650e4a00843458f64805f01e4015c049051a1312004c0011c96003c7a9802300423d9431a82dc800300047b4802b1e7a00bc79680851e4e00d40108f650cbe003c7a98725032e01b42918e771eba3a4409580a50a220b4403090f721ae145c6f7400180423d940178f2d0cbe00ac79e800f1ea618d438c8687283a2364748901900b6002473b812b014a3e040009147212900be0108f65008600bc32e84e51eb900be0158f3d00423d94392802f0086003c7a980211eca18d43438fff11ae13fc8408505032e3da473b84e51eba014c748919b21ee0b44793402f801e3d4c01780f48057003c7a980211eca18d40158f690e2e14140288dab005e09f4793405180423d9432f81ec805709f479380511ed609c4796802b00423d94396800f1ea6010c03a8f6f01763aec2728f5d00a6072c748812f06063214087860920d901d639686a9001e3d4c32490090d9a0aac27f80de80a3003c7a9827d1e4e00847b286350cb201d40cb8e7723363a4402881ec80eb00843858f64808701d40548f5d0136003c7a980431c96008c0108f650c6a236446f90191026207427f80b91cee3e042b18f691d2249247b586590e16038479e82dd07163cb2070c00f1ea600847b2863500c6097c124857f1e4e00e44258eba817300847b2800f27323d4a054c00f1ea6010c725802127aa3d9204dcf470086392c0078f5300423d9403a88df102601fc7798115165e3d7203ac00f1ea600847b2863521ba1a247ae80211eca197c05c40638096045a02bc02102fe3d92021c0211eca018c7ae865d00863cb40078f5304d609d47938f4700ae50648eb8e1c80af3bcc02b80211eca003c6538f5280c702e4021c0431e4e09f479e80631eba01b60108f650cbe003c7a9863519561c9446b819704a639da031c0431e4e09f479e806d00c63a42036c00f1ea600842918f6480c7010c793827d1e7a00847b2800f1ea618d49248f6b12160154277404380423d9403188d90085018e0078f53005e00847b290192086207482d84ff0556018c03686d31ed101b60108f65001e3d4c01790191f01018e0108f65001e3d4c017901900c63e047b440638dfe021479e80211eca197c0078f530c6a1cb47b58c3d00a239dc8cd8e908087003c7a98635248500ae0078f5300423d9431a88a72489009e0f38d3e804300ac7258021004e3cb2015c02b1e8e010c1418f2680870084796802b1e8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ab62188a0e920f17dc4834a9b9fa241a45d54a95971a4c7c2a64a598a562ee252acc8b16c928ae2958ad293f31ad453e49d398e62ca24e7c52b14d50afe63980b7057d20de0f98837263126664188c92932f323c0c1498381de2b524bccc73163925a62928bf0917b313445e8c9292cf14b44d449618bea2b5a4adcafd28022732288c5110e81254e1a89292928b0f0c2078488926f2834a008bbc8ed70d4493742478ed605f4123493586a23f2a494ca5118e62c12348c6910e89206e295852d12511efe0e88cea8aa7154c4c64681903626aa27ec44509f907b622881ec86df1f641b743298652044c3df46338d02266230cc6330cf90e361c686188973119c25c44ed867e13b205dc4690175249e3ed8c3483131fcc0c4479d889e1e72270c6b91831086e270821a84df1f7c137436b88760daa06fc29f01bd24662338d909217119c64a48d5889e2c32332c66511a923fe16a8d1691fb0cfc47e47b9889e1ee247cc4411a4523d60fb8c5691e710cc66448e5889a11442278a9a91bf11342288970919b112c59a48c397fa14942cb8bf0916714ac61048a9a8022ea22c2c5851355229e2ef8433165522861a78746913f50045ca4801900222a244ec84907ea1eca3c8c3d3085e370235dc86f151906fe1218fc682ef07dc23587910c0a1aec3db83631ef205dc0b38fe3216619dc0df83c891370f446dc48998636273a42ac29d10a920561a48814912f2bb459b887588624362437c44d063648fa435cc4d117a47aa2f6d1eb181d16de1918fba814f17b430380a70192332a12fc60704ee097c06480bd04a64ccc10f425f8c0e09dc427825f2666094c2db4855887207cc1ae8dae909f110c0bb8208909b269c4b486dd13550ca6583831d06522cfa425c6dd179d16de7ec84190b6e332a424c77b0ece18b23dfc32b12b60c9457544ab9d1e12ac871475da66a08123aacf19177e3d0203bc077109210922fec5fd0f651a1636e875c8a471d5429141279362252497889b4823f1a14093811f1c49031e14f935f053e225412b8d0d0f7e031a424c6b32051211e2dd9110908b107c0a590b2904b459c14b481f9a423faa40ec0ef16a5206e56b80ef16a9205e0fd903e902b49c416b4811846a368c7f5480f8bba27e2406c9d301de2702405c261037e4552255c43714ad0ffe34f83ff09551fa622787e88ffb1f6c61247e986421fa23f9c7f30fba1f6c61c47f78fba30823f9cbe70fae2f8a3f4cd371b651a963528e928fa314dc5e746a58d4a2ada0d8c3630f0e119c1ef81b110f60e5c95d906e8f9b112c22689608f93260429289828f331b243cc479d88a2112c55a478988962ab23c2c44d16a91d8684e93d88eaf112c5d647518a6e30823a7c44b089a2cc2394c3d117511b561b1878708ce0f7c7bd46cf8642314235cc5970d711b0e3f988168d731a244d446b78bbe295a355c5df14d91aa62ef85db14a91a960778b3a8d332f645b7930914b11a365c68c2f26122a02344c53317e11a1e3ef89f08d03364c34046859d4a047472a45d1926a4c244ba44cb8ba21a14265889a8d0b3d5c26c8e428ba33d2c7a684d31c81031e2e880c700310a4e149893b124e05544bc46818a6e2fd233ec9a70a56267a335c7b7053e375232cc20905b20b5c01f90b28c9306446944647846a0d2c7e346418bee2b22134c2d705b209a481c463d88a2231c4688945101207b2090c3df0241161e2c389a88c77090c6d18dd887930d8c1e446398d961b0c31645d18ba2006231bc5db135918d62288cee8ac3146c2b0851e8c6714dc2968bfa8c631e943d783968c3f1e543ce83968c3300148bd461588a2116c5964245848a0b5a083c46d020d184e1e883d316c917f6310876c8bc7176c60845d1a16642422e4c5330a5a2fa22dbc5bf015916c614f83330b6115262a487568b63111487a41b183623412043c3f3066608d404385b68b1310bc6a54587900e16022c2c52d17fd16062968bfc8aff14b44f9457d9f762eaa2b4c3d31655159614f833905a5158e20c91bd2165157e303846d1fb208840da8d9e8aa714b45e2454b8a5a2b22297c6ed1b05148e859842a8a3328343eb8a088087010c4c94517802a00340c245159e3a305225cc25507ce4d5a197c6e70e8508ae197830c845308a411584b88a1b1de4686450ba51a4992283c15b03b114161ef91e089fb0f6c11a836319ba348487f914f0ba113be5a186ed08de1a7c3ef8ce50f9a1de496444ed84ae021c9b544e988da0a7c22284bb00a2093c6cf8e8d23b23f62028c1a502c60142273c7ed25b90da61b4901689c710dc10244df8c4a46d226ac43d1951130e0d58783184512ee22292ac877301943d683b905290d0e1a192a0866b0cd435244b98ffa187a25bc6ed08de0ce414f92b10c7112c62fb8ad089570d2c9b644a18dee344224fc45108962eda24ec2a124c9126e1e88ba68933113c2268a94892f468c0e1448388764b6223fc15502ae2e0a211c46d03f21b24220829f067232ec31c8d5105aa03643738dfb1ad1107632186ce87af48dc3fb914a878f0ce467643b188a60ec21dbcd9f2519036e06d907e876b114469d434d8fda0d3424543b38bbe29e21d5c3d11a910466692812502310da6484896d0ede3f44952818b078a0984819836904fd0dae23287e325cd0b167f882d30c9a0dac16243a585ee) (ReplayFast.packedGroup 6 0x26a211fc23f1a19198e0f686138fc64b8a23fc47f148a056c53845e5a23e3a8400891bb0411170619b87b708de37ec14f844111c64aac07d8e09257e4dec9ce4405974a2afa100c1f30a8247a410081570809100e3f1918483db14b40f643c38a6e30e2158cd9f1af5092e2c48bac846f239466d41ed846e07b461e85dd1186092c1588403183617cc30688c7119623447e8882b10124eec2e085e50786257c43a898a878711b4080821d1fb2062c2dd8cbf029a0f0c0ec45e5951e21d455a45c18be61834468880927e617941e885c08bcb2c144378b388b8317cc59584311651100e20186130bba306c2f9849f8eae2caa24ec5f31655100e218842f15f50ac62ee82b1136a111406789372362316c10485bb02ce094c1a48c508563100c30982b08807112422593f30f3a262c14f83370202033c1868bb716690ac62ee8c330be62cac2178b8c849708dc0f68c3d0bba230c158824b183617cc30688c71fa24eec4da8ae7020218fc1248d450b76171c0d980e11bdd092e12585dd183617cc30688d110122d744378b288563230c61e81ed046e092c2ee8c1b0be6183446388d11fa220249dd82b1080625c44a5897f12be0f4c2008327004626ca201c40315ce040419e8c4488072d54158c44d10de336c57d424b8bba111460d85f30c1a232445a82b1049633644d783af86c60f6c11a83932446320a04dc0cf088a46c404d8209049217040b390b319b90ac660d85dd0be618344638fd127760ac44da82c502022b9a158cc1b0bba17cc30688d110122e043c28cda8497033c1a483db046a3fac69082a11b92020c12d92bc846f14b40f68a8103da30f44618237183617742f9860d119220c40f689d2846f17741588237186617cc30688c711a23f44439880927760ebc2018941144228f4528829f08da040419b83d10896065418692f904964b92201c4330eae1834468880909390ebe2f9860d11a220244638873089a127c201843314a20f440ca8fbb075e0c8c1258e0714fd127e30688d11012113424ec47b07870f445de42378c2608dc2f9860d119220c41e1844b14aa29421e1c60d11a2202466d8b2b0866292a11bc49f046d0ac61588c1b0bba17cc30688c71fa24eec1e18ae703f237b45ae43c386c61134540860d119220c422084331f822cac0a683cb25850ac660d8a6f0bba17cc54a42379712369453d41ed8a5a0ac461e85dd046e315448a81ed188e177448a88d110121b8c3b7895710de24644b741ed987a177462a891511a2202422892a90db21b8c3b98c35046e0ac41e181ed093a21bc91f83191566225c6b9846d020218fc99785bb1bdd12762ee86e30ee62bf20f6c2b1187a08dc62a83c30bba245446888090dc61dbc61a8451093a21bc218923f03da0c641e5891906c62a649268c6c893b08dc58e43c38bba245446488310dc61dcc1e18afd18e6293a24dc41f08220e5a1e1c5dd122a234440488c910621b8c3b78b1d10de31cc48c8a3a846f30f446183c3046e177462b86e30ee6296211bc3c3046e14ac4d8423785620d8c61e83c3088217744618c19186a1b8c3b78237019e0f7c74f914f102a11041b880051686337424e8cc2846f0d242ee891511a22024464883108a24aa436c8c3506c6110411b8c67079608d49a983931a1e28ea11bc915119220c446389090dc61dbc61a83630882328453e8ae3086608140fc846907be3a7c0578eb30d9a08da1e1c2b1187a1774461849b0dc61dcc2f28989069e198c2ee8915119220c43718773149e0f0c1fa88110ed22ec22f2c9a90cc61792636ccc30366094c6224c678b0628ec6688a1e8bcb0d8c2ee8915119220c422083df046a0e4c0a685e514d9126e4d28c670bba126c634c891110e245224dc6630936160c53c4c678bba198c63388c91229319e4188363088208d41ed8393029a3f0453c48b186320f2c07142b1987a177448a88d1101218d45bf402387d20cfc12a802300562064158921e8a0322dc28040df8b6200ac06f44058aae1014458434d88c60d3261ecc3d12cd318e21f87ed25222612623c8c7121225944c448838ee64b12281c23d198d0f0e45a88310bba15040ab82011106140c2ab423785b20b5c20f82a1046e49941e14c3d987a22ca1c1c3510705204611a8811188e0e6249bc93715cd315e2958c1698ab230c60c4c51843e0bb40994c4588d23f6410e85bb049209340d98d191fba04cc019820a987b36d45e84c3b9aa21b9a61ac45d1a8d308e2f98c1a974b11646a34ad19bda10a4568480b88a2112c5d241b78f0e119c0fb844307be242c1b1877b0a0a202c84b862d036e37cc90b8f7500320e5460ac2a507192ffe22783aa8f7f10cc2ef85f7089e183459587bf070d2fa6227843107552f063ea89f103112e0e19f902492532e0c5944507879e141a15fc6b5064e0afa0dec1bd19990f8611d829881730f8405c4407906224a215fc431271a101c15f4bb784d604ca5c1c7db16151bae19f86eb24e52dbe22893fc96cb095414a4b5188ce429a348c6eb0d212cfe22280cf066e3fc459f86cc968708d45534b3f888a0a7c0679374966b0a7c64c4b2d81f603fc00c42c588ce07dc222829f019e0cdc1628cde962316446084b0f961e1f6c3ee8ae4961f2af43eb8ac0961b2afc3ed8ae695d71ff45e84adb98a6289a568c3df11f12b265128c53148d)) (q (ReplayFast.packedGroup 6 0x5b412848178d8a1fda408c3e90d3e1f4c4b187b29003034498747fb9df61fe689c86212011069e235878307d6069c9a740a78342029a3fbc51d20ae128c0e54739881e3b9a183c40f0295070618381c08b7b04bc750432b8e5a1ce4073406b80d6070a150c1412145067e19588bb033d090616b82d9048210641508e8d044208742e280fd02e62112173ce8d0b7a16ec110821f082e03f41298d9b029501267e882e700922c5412d80e91a3a424400c47d791021fe2195c5f906551f4e1aa91f8877f103c1df478f977e1472146c46905191d3e04c81368c930ab443f408582020cf412a864923660214153900486ff34743a742bd853a21bc44782bc819f0f4c1bf80ce86cf107c1b38d7a8eeb0d1404a869f26751d5e1aa8c6a844f089c96844b9829a420a1f3c33d07cd082e0b6820a801721f4005437388a20dca0b2c16503dd0b9e20f82e687db11ac9b3428f8102006211fc3eb0f064e2c04a833d236609541f6828f0972038c07d823f00311d3e04a833d026505ce0b2817300310f9e1f3921e87e70d2411a83f3103d1d269818c5286c30d8400546af8d5e22644f546af86460c7c4e446758fbe486a131c44104c5199e9c094068c3f187c25e4663889a0f341ae87fb02b1018e18d80628c930cf440c461f991a19d481683108bcb335c4d245b780d20a522beca07141a46044f3452586a2407a25ac69707ea08f41aa90be88ef16dc64544578c1211c488f91bd2199100e22187b708e218242f2911f237a3a8468d80111afa4e7c6e4830701ce187c6884249a23e092475081b31a32213c12942f987b21f8c3c184030ad60be43578810856f1f7c15b42f38f0634443a9867706c607e423587b71fc507b62fa84570ee600fc2d7882682ff44d4649403f92ca0654441402f97fa001e01f80070fee00ba079c3d10c91033e1e9842f08ed007e18d817e800f00bc01f87d51186182c33180f3000e039c401900b0db2259c5a9844d019e3a8458e801f01d20c6c444886121b5076e1e88158800f2b54461802f0faa00fc07980071832182c9dd8fd11112259c4b4801f0afa2d4a00fcb1d02b20f4c1e88b7f056e2eaa003cc1915aa14b429287db0faa113c9dd8193108220fc432882b100a13bc5a9896712d20d3c34e8c750e8e1b6437492c90e92167c60882cf13b6199c00388a511561dd41cf83d1003e07b20acc431089a3702079c02f0ffa00fa00fc15903b5001e25a90ab000e03cc00f847505e5198e017803f0faa230c3fe8663201643e4338875714da2d4c58e874f11362eaa3abc6970d8e22844b34663983229b42928bf115aa4eec41e883123d6167c6084659887e4a1201fc03f116516de0aa8fcc8b6330843eb8c24819f11c430491bd223e0d3c2f280cf088a06cc3c78658829f3a1c026c0ef1351007e0ec81db003e053c0268801096915f6376834518e914060ca819315550ade3c18e0b1af20f7c37286e9056e16b227ec35711b910065b4890516750cae0ca87731fcd0936124824d01f228b41189027081e032468c9265254d05660ac908c8403098486841eda692255c0ec409b905e20cc28085b8807f00bc94a8bd0805f17744618951118607b4331802f013600fc30482010c7e1862162c5371311080606f852b16b5037e4378b1c807f230c0f68663005e026c2ee80df1296231c7e8803e81bf026c6188b2518a62b7a04dc5dd12a21f7c04d90f9110a225c226886f19b62c0c8698af8813717744a885dd0136252c4638fd127762b5204dc09b0dda2c94705843121b22ed204dcb2510de2d62017c5dd1186254446181ed0cc6080401782c50bba30642f9860d119620ac04d84fd01be10042be89a9065630822bec44503ee19ac14f84710f6e3eec5b18dfb0b620ccc6cf837888030f4c2c4840117520cac4c444fd89fa2d6c29b896e89fb113466d8b7f09fa15f41918321136113f63db84fc8137111488f80cf0bca062c104809b029a07641e98b7e858b177444287df100643e43b78c190be6183446388d110e620241628943166d0b162268bab07a224da017c2010cc607b44618817058a00bc30c42c591123f4462b803fa77628aa017c44503ee177460c85f30c1a231c7e893bb058a2a643358337167e2cd43778d65007e03fc07d802f154e162455942c58bba17cc30688c71fa24eec46488b5089a336c3ab8ab30b6e2b8a01fc3370f6e11ac3c182c501fe1f4c2dd803e902f080433181ed0bba230c2778c190be618344638fd127762a642f9860d118e3f449dd88d110121f7c2268817038a3bd44abc1951565254644888871832252e2f9860c902f17cc30688c9116a336c3abc757154d0ca619489508bcb111406785e4807f0a7c22280cf166a03ec108803f102e00623abc44507b61d5a4a1c3d1089624de0ca8ff721b108061008a6c902b0c8c51842018402230c60c88cf102a2322472c2550ea52056418897886f311c411585c2865b11c40fc87b7053e37ec19b81011fca170c196830c840322cc46181ed0cc6306410088150ce21f7c1bc42018bba17cc30688c71fa24eec46488b51062287c1008fc119162b640a68aa710eb1da43bb4815869e1e7225bc5c1096d204689286f70cee25523cec7df110a347a1d8c1950761198e29686628f0b04347074757846a0d8c1d7839302f62b62366c1950326250a331cbd10cc6) (ReplayFast.packedGroup 6 0x6b468e813d06ae0922126c3511ff1082612681a102d208748908134828707e425d844500a2224c8de92570ac6148c104842b1a22050c312867121bd15e636e8b7c8a2b4c8457c43f3a18e145c8d240c38c16030c2f9851484f7508c14b403f807e2dfa116c22d23123dfa11ec29100424e1a10cc23d277100fe30d836b007d030e6c7932110c100fe01f83f3007e09ec061861b135214dc26a846325ea1f545b88c1904320d362f993211635030e5e880c30af10cae430893e8187118c97a83ef1fc2030c2dd877723f909ee01f832b04f60d344f4802f00ea294a13dc32b007e09ec3ea87a70c3700fc5e8427b84f62f422e9c5db19b22f5a13dc9ff087600bc6128579043233641078d71183209ec2e9884d130a067c4d145d383da14dc5d44579927210ec23187cf10c10f6610788c284f7118c1ec91bf2645083e2f7903b04f6083a154c5d3055114fe6498b28893b25944ef432b865600fc1f9cbd1069b118c49a434ba65a2f32195c03f065616c410c8bd0865700fc1958c25135217d42ef860d11920d2c1a68bd0869720c40ff862a8657309422d85df10f24aa2179cc190be6233c99088c9135a2664495422f81a2234c1178033008204f4195940884931f7c124825f888e0702124c0d3261d058601789d8807f00fc5bf40db81a61b249eb8d98807f00fc5a940bd939e297a01fc03f017a036c88f8ea101f23a340458dd11b5a0fdc5cc8fd681b70fcc06d816111860bcc22083f50695058606d83f3100e29b417980d308e2058412487d501ce200c6c686730c72186a124c44d0492282450383230be612e2124c4330bbe113412483230c7509265dc8c3107a212720b0c2f30b2227fc3058473178211340b083231b86055c60841619772058461540db87e6036c461824904be00bc201c7dd1411097e017886d13710926124840281b71824226847303f2182c03a8e8f04be1f543ee8bc1108a039c4018a09177230c44358a7d0ede0f440ca85f301b6505c29f8c2b0bd61ab212fc0750ffa097c226881514f217cc2bc823914d9097e3fe825f14d9205618d88148ffb1ff4435863b8c76113425c486b86360c8c59347fd8b2204842268bab182205844ff44b5982221ac4ff43f390be19c43ef84b510050b760d98e9c854710c418d9208819332845d4896514ed02f601f8473019202f43ea87db0fe60a8c16e887685470d3c22086c9190e09066fa874705461a3c37e40bd819200fc3fe8c25048202f453680bd276e1664439890d10623f049ec814d015e0fca439c7330ede21ca120c4730c1609043f88c25021e21f67b688798dba3082120c0d308821b241a7824090ef00bc50647fd8ffa3092431c16b0c611ff601f87fd14da01d440847fd819200fc3fe8811805e27fa3fec5f508660dbc0698c210d92186a064c7fd01910b9e3ea83d110222ef2064c03f10c621dc05ecfe125d6032405e82e690ef2c74612831b089a29b42fa84b890e730644b283f711ee2eaa431c03f10c6110c66c8735005e27340179391141a31a4437486390c629b2436c9cd1aa627ca431cb1d13fe218c4378891110e233c226831b1b86055c60d85911825218e4378891110e3502430c53714d5214629b852d13ed18ae4288b1c89431dcc4b288bb192d02ae88f81a51d42236c30487b703f217bc2d188790156175c2a786250c5218ac3bc867109410ed62ef87db076900fe01f87658a6e26a231dc5f3183108365408b29265626d201fc03f16a5035622083f703f211a41b188f71d3e3acc663403f96fe18ec4d8863b007e08341fb80c301aa11cc02193f709c211344da88270ede1dcc47b89888c7700fc106863b184203543fe463b807e08341fb80c310c2138206ac60907ee19c43b392570c75030e0b792eb197e035406185bb1d1a087c3b281ee90c30c842f9844d074312e4536420d93522dfc190844d007e11cc30583f7041a21841ac88630faa21140738dad17722c9c36c8431053a3a8469c8d351e623cac07483a090c70fdc19088631e7e3a843bbc7a50eed218e4308e8f0d9e222c4188b1b265629aa430c3f706421134338886d0ece1b6475080e90eee2c7486d8863106221469958a6c8eef474c89692ea8af33a3c9d88c36841b00fc61283f70b3230642bc8777088608349c88b170fb617d4190844d086230da3bbc7db1d1e1b3c444852d12122594399876f11ee2e8a2bcc7db07ee474c74786cf11122244484888712ca1ccc644876f11ee15e42d18afe8af31b3c44588312656474c536417b8ed205ec3bb4457886227421a5c23508ad00fe4d4853713fe26a401f834b184112e62ef8dfe86970d2c3ed885f18490d2e5bf812118322d4c25c88c911a222d440486cf10de10b4219834a875f1b2484c434b86962c742ed83ae89733224467834b98223364536403f935230845a9803f0f3a1ff206dc3d1032a15e445f880910ee214201fc02f16fe0c84270803f11a220247dd86cf10de10cc58182350696036c527403f8be6252c64485330b5e21841e88fbb007e0654446882b10e6076425c867090e72fdc2cf8c2e90c32e742cf8bb0909f1b243e9478b889e31820a3c25508ce0fa43c1878b23664c1c071933d1a1a03ec07f81470d3600640468296908b1f5487c8188838307e43db847101ce200c75081c1223d207e068813884a302540d581ef02c6))) (q (q (ReplayFast.packedGroup 6 0x9de19b829f08824dea12ec2a5212105fe23682771be2367c9468288829f1894310879280db01b44ff40c9901a2492036c06d087603243ea929100da03240a788ed02fd053e01f8b5302162b540c98573038a04340a7417f86d616c2064c10b00da2d4c01f82c5174a176c064845f02fe0b3460840c988b22e9442d88431222176c2ef836b05e2032412e8a4f03da2a02064c57319b2032454042f1985e46045d842c580da00fc5a9843b058a4b7c30582e705e2264443c888085e3182c173867311010b9e21d87b7056e0be2162c06d007e042c1b5820c84bb0fc421d84bb2441083655981ed15cd07661628bb880db27fc12e810b16a600fc017806d17a207643b48799007e2d4c085825d00da2f440ec802f19b21da43ed844d0faa101442d883d1fa220c444482f112520834173815885e3042c5a9844d10b63f44444883d1062064c01787690aa21bfc2b9803f0c160adc0e284fd1de2177c7e093d90c2e053405788f123a22364251855b05e21afc36880011b2e1b1434783c11dd910163058573161a0adc0e28ab3032a0f441fa8ee883b31f6c226802f0faa15cc30581d90326216c41e8fd11062222420285010ab22a048f58c2e8ab31b2415b81c50b5a1a746f39067069e32140a745018a7e0adc27e91eb1762076c59044fd9466076c5274405889a07643ed802f0faa473c0a685fb07a2182c20284578bb60b3a202cc2f056e2ec2167c85b107e20ac41e88b5059d0766017860b161a2b6415b8ab3032a0f440ec8bf3143d07668e78807029a2a340ec83af905a0562178d05709f2173477d87690da21f2c6cb86e90fed0b3e167829b8ede15cc30593490ab20f2c3ac87b30d3a16b2036c02f0be61014226845703262e9442d87bf0b5e210441f8fd110ca2014444857710de0ebc66c88990d9208d43238d99053624fc190853301de01b447482f0875f2e9427e83af2761115e202802f0a02336443c894b11922344418880908ae1b243b08a1e8a03101401786731296232446888311012115c4038ad923d6287a22bc6bb080b2adc5d285d30d6d0b8e0e285011de909760858b53007e0b8c12e840313d21014504844d0be60c8c25c89ba880b27a42018cd9138a282450185db0f721a140c5819b141a23144f3425d805e101418f845910b620f44188bd10fba097453e8fc123d6053443a8c2a84bb1f7418f84590fe609743614405880a115c35787bf14d91abe2f98ae3089a0c8c2b5c4b9143d101622b86b70809115e403802e85c7042c5a9803f13fe115c01782e30faa0c7c3f9845910b620f47e8883111121abc3ee8e8f164e29f40ac85df040a0f440578bb924361fec2b546af94ae4cd48f48bd70b3e123e5e1853117c50b8e17185df10f21adc519886b08b24f2c9dd42e3974a0b8a22bc48f08ae1ff466c87f309f9115e22b8403880627b222bc6af091e11644f6845719b2280a22bc5f30bb6115c61b47fd891e11640178cd909fa09745e887dd0d871ff45d4425d8faa110c0fb87531ef215ac12e916089fb116442d8fd1118e22245d28c89279e21bc590448f863e0b8c66c8672863f2b8c3ee8abe85c70c7c4a588d110124e4c55f4215961e0c7c4368215089a21ca120c9e1230227ea10acabd15721b0c560417f829a11642f98573174a064c2d78d09091e0f2c3b7887b274a414a085cc190b32042a0bbc8c91062231c7e88439042a080a085c1771186223408592db11360b8c3ea84fd12061f5446182410b2227fc5368c1117562c740bf8dc68a7f30bc29f8a8085c705dc44688c302164b6c6ee8591276227fc2fb860d118e50045d582e31849226e5a9889b1bba16c244ec5f727621834464883128022ec45818c93149d226e6ee88c325b63084612889b14d9042e0bb8b53007e48d46ee85b11bba16442f18459272e4d740858681109a312239bc53115c51cc634787310e6e1ac431646dd8dba2b5a3a1c7430e8a1a3c362489b8bbe1a12440cae30d0a2b9a36ec6dd15a500b60168a3682ef05dc60c465b805e27d20bbc8c3183205dc4408bd10fb61f5432d8c24904b20943a2489993a21efc519488182ee22042c88bd1111a2d4c2f180de9103164444084e081bf17dc30688d11012037a120c44109c21b24643834f0481225e2fb860d11a220244378459145e23cc58f465b8ef61e04137865b0dca18b434b889c883310642068c8709c1223601f8ad491071b143e948818b2e036a43cc5df143d21ce61b84b9155921b62ef85db143505de0bb88618f9e30823fec5f714120f440c888e71a123f440a688891aea056459347cf8fba2f423bbc02f140905de0bb8c188d87176c342417782ee308225ac5db1855042e08589a682ef2d4c01f8bd11186166456a81771622176c3428c2482ef164419186c30bee05dc25a8a6c82ef11042fb83231aea05dc4ff806d17551b0e2f18b1d0d5b10c487046738bb62b6231dcb0b13da2f5c45e8a5685af034c16b431f863e0c8c18d8a8a863f2af418f8a848c3735b44a3460588622eea04bc097027908560a6821485f32314998875305f2172c00741af82de06bc9754563a78a23121f7c6c3193d08561f782150316099a291c6050ce912ee20b87ce856f1f7c83582b680931174024435788620c9c2ed90e08493288c1938a38807f00fc5a9408ba23e3a8407c8e8d011606943048471237a) (ReplayFast.packedGroup 6 0x1a44e593c880d3110414f93df26f601a202cc3f5118607e46f6876900b1020e1b8806d0042000c21182c5056101a6220829f08da07e402c8103020a367c9ce8e9d000a431202cc46d043a08ac641402187ea06e41b8806d067e0084017837100da0164080855880b301641b8806d004606e202cc0210372000c66c8c5506e201b430e888508da016411285c50b7617cc017880f0ed2167c30693c3118e23240a68909106212747e089ba80b30dc403681b90dd61a7c0018769073a008402c8cd9118611b468d822b046a03941868069038e05ac5db8398804306e41b8806d067e0fd4010406f8bd612940be901d0ae200448d6402183720dc403680030ed20e742c881210202008430f82591d3a0974041825700dd096608086eb0d3e008c3b4846d045608d41868069038e05ac1cc826b027508d63b484110a020e5c7f482ed046904861b8806d00061da41ce859103721a7c0118059020604146cf93c91d3a05ac2cf9083004e09ec0168121104901661b8806d08da08741b8806d00061da41ce85910372008c2368d1b045636ec06e8058846b23bc14b405986e201b423680030ed2008c1158fd90b8a306434f88850b3e009c13d8cd3046a388c034831300b21b9c3e28e4d1ba63d9a0dcc1b91021091e97b88c883730dc403682cb067a06e210cc7af0f8506e61fa81b8837717d461141b986e201b400182cb0b2204043b4846d0c16091c0dc82590b860de468d81bb01ce363468682192106317c16441bb8c121edc23687690202091c2c881f904da0064431854702d610449b081bb026d09b662f8d73043234343e38fe884b311b43b48101048e06e42c882f10fe2096420f836504560c3411282570b8e006468e80ac84b311b43b48101048e06e42c8825902d60e641cb8411061a0c4c13682d084b3040412c8c5f04b9096623681f9212e0e5c1ca838d054a00640418258837304041b182dd0372097612e8018848f17ac252817d048e174c14485710a8a35ea178c3f119490b4679287b28597000c158c59f0c650a26252817d24ba4a8a12ccd73005a1bca0dac767036908ee36088fc846b104420f83970ba60a94213846d052e0bc412b88350031000e0018810837711b418688190b8609ac1768398836b0be468680e6823f1f8c241402d84b21a4c14b400386e201b4305802d0006040404cc3450d3e0fd41f081b50b5a00861fa83450d3e0f843a780990182334c14b802104ae4cfc00c82cb0fa61d043cd836d0dcd00861a287630f4a0b42001c00306e201b4016860b023e16b419f83f50d3e11b4303877b0abe3f6401085af06160c1412c88490d8a1ac208fc37100da00b4001833f07ea1a7c14c8297242a40b4044c4cb17e102163b1838f0aed000e1b8806d005a000c0448d710109024e00b83b7279102161b8806d005a000c0498089098e0cfc34f86ff09fe157c04286911ece131434584eb1ebe235c7aa865d2102403c8c34085805a0dc403680030126022419f869f0046108c27284eb0f361e9404290d71b3e14741b6872b26721b12042c55f07ea11b410e85cd0109000e19f83f50d3e11b40fc934319a60f0414c8257000a08ec001844305e24a346be93c90ec635ba001c69f0b2e0cfc1fa9343267e0a6411d82570782334c263802305be04844128e4d1ece3d7c08f8e930cba000a090c4230f361e940428d9f06160db43628740810b11b410e8fd91a3615fc0e380dd08220db46bd8efa80b3260449081ed133900b6187802d06e201b42368d8d01ce343434d860925ae447c47a85cc805b0c3c1b8806d005a0d8c09083df121606e42628f5f010a0e7c1b8806d0c66131c12a89190d463cbc3cb8f6700b2472c7b840c3a12e37ca016c3f5061e358c1b8806d05be06ec06180751ae218cc08282570112131c3518f2f1c9a4d0c0168f670cbe14ec7b886f911ae3a6a0ddc46d03f20a7c2208333046a4d7c44a8dfb1aa20ac46c040c38c16030c0808cc5067a4eb42d640c38c66165c60c80c305e5011e3d48398805b4a343b187671be201d40bf84430c161e5c2d6804704b200b2023c44308da07e4397862d0f76425c9cf83851b5100b630585ad09fe11b43139289005a13f4275856e805b195c263846d03f20a540029035072210ac17e867f09ba011c01641b5820211b490381bb036a0a2412ecd1d04b90f8604683e08ba7107c20892ba861f0fd42e98b990ba60dc40368ea1061e0c0c5cd430f86e201b417c8ea10206182445688f5223e11b42e686170b5e36547ed8d7d07320e5c1358411061e1f1c1b68d0c8c2f0dc40368ea1052e0c2c5cd42f98ece1d8c3ca82f88ba70dc4036860b19021fc22e6c3f52106334c019906e85971a8c04c82cb0e9d127624e89ee8b5f08ec88242f38ae60bcc49f457f84560b241cb4577a06a35ba2b7c8470449156e23681f9053e32ec2208c3b19a10b4634886c505a20cba2acc57f1249140620f82190e5d0bce179895c89fb09f4143913e805b399c7178e691cc21c5c0164047808e3a9c7d2856f1f41011e2808e85008e13f4772450183aa362a27ececd1d86473476f44bb8872177c10143db87b6487a202c81b10a2248a1bcc41f06c60de21e0c2590d2a0a5a115c41f04550be66868d1085e30414081846d03f20a6414b830504764e72162c10108da07e419b829f088233440698d510c99)) (q (ReplayFast.packedGroup 6 0x1f541b8806d00b202fc3ed8c19277620f441881170a7d02fe1b8806d00d203fc09080590c3a1f540b5811703264ec42fb87d5017e24a45eb8157192620bc41988b9105622dc14d8fe682d70dc4036861d17b9016630e85730a5e24a402c87db0a7e20bc7e88dc71f7e1b5411540598faa187429780bf0ef62f5c649882f1fa2371c5ca83df121601643c386c503621ecc20886970e620cba090c00300d20dc4036861d01fe1f54586811788de1bb40b540ff81fe06e43df85f7022e01a41b8806d0c1605fc1128cd9239e08d42ed8c2f056e048211ac5f70f7e089422794012636351c1c380e903164a346e4822b06c60f7c965422b977a14bc5da4225889e3a3c1d58a4f25aa2a020bfc1b901fe045c1b8806d044a33640bf82e9024105fe1b8806d00d203fc0dc8225239e113c2fb94010c1a1b8c98d8387255223443b780e903161b64404928d1b9205fc4ad8ddf1312095c2e742258f7e3a3c68182e9149d06e607f811700d2182c0dc8be7056e08945ca8cd9279e5002112c6b7113d06e607f8117044a33649e794010371089608b86b701fe117408b837100da500441383870ede062c2828b948373473c0b38df108ba0dc4036838726ba209c0c580e90ede4a3400c8b8f02ff119c13083c882d71bd46c6877f0d8a2e0a08bc06906e2187403640e599ae2ea2034c0691021030601789c480d3000c1b8806d018201a43ea80e5022e1fcc66c91cf261605341b8806d08061f3c5f18c311856113c2fd819323e20f443b789191751045e03480c10faa110c1b892e900d903963ea844325b20c7a034c9ff02d6030408b91cf02ce336407f8df1088607dc034812101ca22a2034c37100da119c1b183df212e37cc0348395054a00641308503090903960909401172a03945d8416b8182045c66c80ff06e201b40db85f702d62f8c5dc8be9164d05ae0909401172a2c0c19386ac824317dc2ed93cf16422fa45d8411793fe03fc06081171832048496d89b102d612d42cf853317e905ae3058c35280230e41738ba88243030408b8c1925b603fc090859f0a6e14c44cd4121824214dc31b412183260dc40368461088607dc001860b186a252ca0088c7117204841b182e7212e30bc6f98c9707122082090c11f1779045e06080ff06e201b42c881b70bc650045d540c186e201b406087d509062182060c0c11412030408b812114fa1efc5f1412180062b4a060c9ff02fe048408b816b0372295c53c80c1146506e61b8806d022e177c3df8be7280223945ca416b88ba05ac0dc8a57018229e20dcc5df0f7e30d45ee417f822e0484001837100da2b7c50f8a8d157e17cc19384b908a2112c57388e51565048607f85f7024205fc44c8e8f0f7e113c1d58c531502293c4448d2f118905fe08b85910c75048607f85f7022e0dc4036845d0242295c5198e8f0756314c527888908ce0d8c66a412181fe045c3df8bd0822f0dac4ff80ff022e0484594845d02d72c9451985df1a8d048608b80ff024205fc5408c330bbe252ca0088c9177a20c40b582cc82ff2a046198dcd0a7d048608b80ff06e201b484f81210bbe0ecc0f68a4e82431174090416b829a12ea090cd471831045e07f837100da045c2c8889c822f1e1c48c40ff80062b5207dc02f1186090432d40e5889e17dc2ed8c4d1a8e234408b8b0081834eec7e98c52815b0a9407d84fb018202b204cc0ff06cd020e53c8cd7149d01be2f984b080473ef43794021a1164e22001c37100da000c01091150046221421180ca80470084001837100da020c162846d222a1fcc3db8dfb03f20a7c2208d51036a37b435c802300de3652041c37100da008488a80930005008e23681f9053e11046a891150faa1fcc3db860901ce424c6fd86cb04861a6c2a793e70a260b6a010c00306e201b4010802f0046221430e804280471f5423682bb08050086001837100da0084442861d15d500861b8806d00061f5401092d70105008601085eb00061f543b4837100da11b4305848b0fe621140738d8d1a1a01bc2518ea11b3e151c9df402180060dc4036802105e2008c04c8885019700bc021409985e2024e017840280470dc403680210202000c3058099004501a61b18b51000a0e52011c2f118861fca010c0030faa0dc4036802306e201b401081051ae2000c3ea837100da01a4575879d25ae024a05fca810fb6295a049c0030faa0dc4036846d0fe6447c07386ef0de23634316869b0b9901a600187d506e201b4010846d0c3a10ec1f884870606039c04140238f4e01a2010c02106e201b419f80030046000c3ea837100da11b415d40838b62000a010c0030faa0dc4036846d09160084034c02f1c06100c44288768087380c500402187ea000c1b8806d08da182c010817f1be2010c03480930d3e095c966829680d31d9c3b186e706261bac39740438faa11b424580239d421fca010c0030faa0dc4036846d09163a8410e8fd90fe6010c30380230041016648587670ec637cc39786c50dce1ac2010c0111a3603746b5400386e201b4001802101060ccc461846d03f2110414f8d5100b20404196855b19a20c343268677019602fc034903111fd01a614f846d061a1da464182571af9016646181f91bda110414f876908da0164081810500d20e0416980e513960e6a072d0b902fa004401e82210b8a2b0a034c1050206) (q (ReplayFast.packedGroup 6 0x25407fd3c503dd03ee0828bdc81e71f7c97f408380160dc40018ef9001603ec1b8800307f2030c1fb80ff1832020c0b78005067e13b40798105022e10c42fb860d21c20c94623898a820b2e5422a810481e7110c3ef80f325fe42d46e24117889e04160cd838681f70dc4001800b018603fc07d8c19010602642ed84b50e922ec204cc431089e0e1c870819b0131020e0058371000603ec06180ff1832020c2278103870e066c58140c382de110c0fb836308ce030c6aa40ff86e2166400140fb99022f42072c3dd035d02c622784310bee18348708b2b0162340446340b1886217dc30690e10c7a02661938ba88107176c5904059864e01ea005cb1d0016016203dc5f508a221ca005c07b2762026400585f70c1a231c7e88371000624fc7e4834514ae10c498d8fbf01d2062c1ed8083149e18f42978a80812317dc30688c703ea0e1c9ae887f009e0d82005d3b10bee1834464883127c605349f880b1016a10e404c88c71fa20dc400181cd01ca0d141fb8091089e4c6c4538fbf01d2013c09f80f301f6002c1ea40fb918e3f4431e8cd70b3230ca079c7df11c61bd420f8411054e485c36840e5a76217dc30684390132231c7e8807b06e2000c30e899321c24c6c7df831901d2062c1ed85990bca262204cd3b10bee1834468880900f60dc40018099127e29f47e48c5314ad02669d885f70c1a234440488c91062231c7e8807b05be4fc49f180b5013226b44d8815318a6264c004811f136902662fb860d11a220241b880031f9202645eb80dd98a630aa04cc5f70c1a232441893e302a60dc40018fc927e202d421c88d11012231c7e882df07ee026406e90e118a60c641568c3905ee0bec5dc40dd80122f9a04cc5f70c1a234440488c71fa20dc4001859901223efc629818b18622314072409186e2000c7e48bd0810b40cc594407b94da016403d861d0ea101ee08c8bd080b3001456a4009a54a002458a403583362352016c5f712c10016002837100060404988400586e2000c002802d000a00d4750403b8ec606d201ac00506e2000c1fb8b9917360c0c1858296805b079c88f400588da0dc4001800523a64bac7f093250b7601ec7ec90c1007638fc1fb912d0f4a1ea42d58f551e523d9c77e8caf1ebd00161b88003000a0d8c0d58cfb07ba477444993290b8a040c0b981ef0296093c01a8dca800b00141b8800308da07a40f3821d0442040c08285c501220164127400586e2000c64083f70c1616ac0029063010a078c597802d1ee23d2472686331d7a3d7c34f92331ecd00b60f19083005a1fc2042c165049d00b683183f708da06940f18d9f093602647ec400586e2000c2369325183216ac1fb81bb0c161d9c3b180050f520374319833f199e00b436240058ed21d9c23681f91afe1e8c0168299000a021206ed3b706e2000c2d5860d118e24242c285c912ca1f2204cc0990b8a4fa205fcbb112ca30ba04cc33f062d01666be814a80af176c64485410aa9000e036805701b201a4001911508061704021400380ae0dc40368069066e2b44034805706e201b404c85c100060a7c2208c871186036402c409980ae0dc4036806901b202fc04c8d86817f036400180dd00ae0dc40368069066e0a7c05f40dd81ba03fc07d80f3230214ac50540ff937e14ac4e140dd918627d4295877680d301a406c805706e201b49ad840309de010a034c05706e201b4305911500d237b456885cb1abe0ce43f8875306020fb2034c0d900ae03741b8806d09de1ae403440dd81b2037420240f38a56279206ec37100da015c88a80d90006201c06e80f3123e14dc4f540f3925604644dd40dd938614dc48b40d980ae0dc403680dd0faa045c01780f301b237b456885cb0672486c3f940f388820a7c64380990fe5036601780030d72071402b837100da0a7c07980dd0faa015c08b800309c20dc403687f3063e11bc6c681931a0e0ccc23787b71bf60a7c80880d90fea1bc407f9092822f03743ea805706e24a0c03640dd80ae0dc4036802f01ba026435c87b70882000c08b83631fca357c4628753040218c208bc37100da015c01780dd0132201c08b40998f6e11bc6fd8441066e034c04c84250cd5045e1b8806d00ae0ccc00180570d720714270837100da445406e87b708de37ec0178441053e404405780d90fea1bc408b81931a0e3bd46a890930f4a1ebc31c874c822f21e44a588c910622afc9ec8a1e8133110414f833701a602b413b82d926ea026400c40ff8c7206fa06ec02f00ae0dc4036829f01ba03ce364864681bb015c1b8806d222a182c3f88f830c160dc40368057222a1fc400180f301ba15cc0c981c51de903ce001820d01bb0dc40368057005e0a7c2708337017f034c7f54069800601662be89c480af20444ff806901fe1f54001837100da187402b8cd9239e053408b8b0d00b202fc3ed844f185e115c60c40bf86e201b4001861d19b2473c0a687d5022e2c3402c8bd717ba4f3c167845d17cd01662fb877b036e01643ed80f3177901662fb861d0faa2e5422a81911b8e342441f83cb1056075c19f869f00e21d0c3a3829719a64e0a02bc06906e201b407f87d500b202fc3b485eb08de1bb497f86f500ae36342e285c70efe1b1467486d10d2e128c39f85710a4219541a2817d182a037205fc06906e201b430e8aeb01fd0166090806901fe) (ReplayFast.packedGroup 6 0x5b412940bd963a022c03f8c190166006401f80bd17560c6c2178153184902f600c8b5281670fac12840198c7e351408085bb0b8e06a40d28d1901c2082c00c408b811617cc04dc5991831022e04d8b21011602cc04d80bd007e03940739321013629d2073c9591276263c21a81f31ba21f8c4c38d6106ba039a072c599017a026c0458c191632039453385df09022d32072c93b12d621bc4488887119d02f62cc8c19011602cc04d89a3110a29d429b834c8137166405984710c12022c04d80e5183217cc64488c7119222e44189309017a045a072c0b308e2182407282211832062c07d8c8881cb294c04dc09b016630642f98c89119220c40729309264200fc00288850a6e2bda072cc1919122344404809b01ca00fc21786cf1475039660c8c8911a2202407285890166130c52640e5983232244688809013602cc0028a2519fa112c2618a3e813702cc2388609011600144d28c89118e232445c88310136174405ec2210316039204dc08b134a32244688809119220c405e803f2612026a05ec08b134a32244688809119220c40598005127e4c244a780bd098625ca05ec44b27fa22144bd40b381662dc408280bd023e304c0b58bca8167041405e817302ea00fc08f817718262c643da85df016614dc5a68c0f08b60a7418e83fd0fda081c7a44177807e10dc2ef8bd9167a2c245ef87b508b60a749958837105e0d6c1ae890917221f040d5846907d649aa0bac173017a047c5e585370686303a0b9c105017a047c609816b876a2c6208fc0bd0116268a082ca67017b022c5368105017a4c2441888c9191230645b88bd0817b02f400289770bea001428a4117800a25d49908aee817b02f45b88bd2817b00140b580bc820b29b42ed808b020a00fc98488311192245401f93091062222c0af8433022e1b3c5aa411788e6237c4ca8dc2820b29b4045811f035605cc08b9309105e24240828732822f001408b83b515e505ce00280bd1062232464481bd1831047e2ed811f02e6057c42e83cd175505ce22885db000a045c69d8af282df11443da843303e6231c46488d1121220c44048733040a160c91f83a30c91047e00280bd1062222c125811e817b4c244bf894d15f5026e496886f125d022e04d8beb013605bc46d8c0d02e605bc04d8bcb188600fc6e8808b017a2c646a98bf8817b2ba459980bd168d022e2f98c43007e3744002808b169a11340ba8323097105d622685f3175e0f34453417394ce05be04d8c43007e236c536930902d720c44648c891831026e04d8c10824325947e18588817b112c1e68a5a8137026c5368599007e4c2441888c90bb606ec306409b812a040404d83410275026e05e8d45034a06a432881bb19ee040404a85db000a0dfc04d816f02d604849848831111616245d3416b991205ac46484510896101a0b7c5db101605ac6038b771742057c6fc416b8866176c6448c3711920c6441893db026502f66a281a50352040404a837f017905960028a4082a70f341b9414ba5f6315a090c00516f5047e0028b8c8137026c5e981210696001408f8bc5160e18543da8b8f10aa2cea090c6511799047e01f865116d5026e5f3800516d2057c3da85410be607cc5e28b070136178205ec0bd068a04ea073cdd1130e3a8407487e3253a039c18c92d70db20bd44b54117800a25da082c76f07d64c1a081cc9b184103ee46388b901cb0a0c64b40cd977e4b42048c8150491023e066808f026902160cd84a0800b02440428371000a00fc0018acd23a621e2048c0e506e200145a98091010a042c2f9803f0c1a2344404886f157d03960428371000a00fc5a9800301ca4bec1b5888081cb02141b88005007e000c1fc861a81230dc40028085007e2a32042c3710006021477c810301220dc40018085000a2d4c08585f30ae64e5c30688d1101221bc4c980e501f5040e1b88003010a05bc0028b5308b20fdc9cb83870316099c4ae409186e2000c042816f000a2d4c22c83f702160fe45b080ff012211641c3819b17521a145de409182de110c638827d1e3d02161b88003010a168c9d84085820602440428371000a2d4c22c810b0be60e1c306818b03362344462810482070dc40019205012302141b8800516a6042c0818117073e17cc30688d1101221bc52b85f30c1a2344404886f119220c414e93350eba02d45f38459070e06649ae80f10f6a02449f7411786e200145a9810b010a040c22c85f3070e18340cd88d1020b20244378b9482070014081845f06c610ec1b88b5300060fdc08585f3272e1834463903312a626d2081c371000a2d4c22c810b00064e5c1c3819b02064bec4c4410386e2001408585f30c1a2d4c22c83870336021400181d902ee293a042c00516a611640818563020602140028b53112e2c2a042c36306e2000c1fb8005021610ec0ba808519122c82042c45f06c60214463410386e200145a9810b08b2040a079c86f111e0a8a061c5d5055102463b88090810711641c3819b130900161b880030b460012005ccd71755001600283710006002c04180c30ce63f842cc85bb020a03cc9f6860d118e24245598ae712ca2b7a082c00501060dc4001800b018616640828a8d0ce6045c037860c822f23444048ae30f124ff2082c0050106320455f408386e2000c005816f01063f247f085d901ca0fdc2cc80fb089e))))) (q (q (q (ReplayFast.packedGroup 6 0x16845f840df80b200946ef8891110e322460840dd889e17dc218863721c22cac1c3931b06320c6c1e583cd031603a44b7921f131102f622790e11992245418c83a512dd009601289a881471ed422785f703ea176c6448541118e4c6c06f8387255216e402780a30d4e03dc27b409788a22caa040c40f042100965e880250e6a104421688d302c611e406888eb0bde014402c85f7089e02f40748b2d042e3f44444847d0632025c09e80812572044205ed091051e04d2048c6dd152100965e88091004a016407485df2635024601280e9000a024408285f7089e085c7e888431112244405e80e5125a2894217858908fa289c18c8a2901ba4b5451a40e5889e10c46ef886f247e4d34498892f06320f3449980dd25aa250205ec44f042e3f444448ac9085e11f405e892d1faa28c205ec325064e24f2048c025020a02442fb80e9089e085c7e88889017a03a42fb844f042e3f444448005149216243ba8a4e812317dc01280e9089e085c42189111fa222240028ac9085e162423e809101ca039c629823f144d039e11f8ba881cb113c23e80910632293406e8a3518a629fa06ed2ef0db203d205ac7df068a1bb437a87790e8500960128bd0816701444a44025804a02cc02c8119135102ce0828a2f1272377c44588310c5500262fb85df0c1a1a144638fd1254a232441885df09764fc405a813f1fa20022054c6d90ede22c2012c5a3004902863ba8bb0806b0f3401a407f844e0c6c0798509057901ee2268a9080b3014456a402580a200140128a6100b201ec05085f70c1a2324418807e81432a7c07d8831119216644678aba80ff01fc584930915dd01fe63984bb178e057c5b3407b94a601660128a6100b201ec2fb860d1192234441888090142162405480b326120374590807f18e62d1a06ec6ed0b9e09545d840b3816602f651d886f145d02ce96a8a4e815302842278a610bee10bc59590e10c1a23444048589119220c444381f501524c24101820506ea02cc57f8b230eea332457440b398e60ab460187b5081502a6050844f14c217dc30688d1101216241c3818b112e293c1f38a3a814329842fb800502ca2bcc30688c9106231cc5bc407b80b2009453080510166047c530805100f602840548acb0c1a234441c8c731511028698488311192233c6a0859915c101660128a6100b217dc227860d119220c405080e72612037459040a194c21834464883100a2052c25c93d9063202bc04a813680b30094530805100b2028408281170c1a28ac32040a1800a2a940a58a83057e2a8202cc05100b2054a012c0250d52014455b85f70c1a232441880a101c202f2050ca53004b0394012816d0bee113c050816b02ba0544517415d8bee4ec4306415191a220242c4886f0fbe28ec9698a4e8143113c2fb84ff02e6177c25c931b0c1a0e1c464804f10623f049ec930902ba054405083ef01bb17dc2ef860d11a2202406e416d81ca05b4012411f94322a1c08f88c911a220c440493090b1221bc5578b5f152505b6028886d020a045c08fc60d0b3201ba08bc8c911a220c440493090b122abc544886f047e2a4a082c051143d009608293c7089e17dc27f8051000a052c2ef84b9263618341c388c9009e20c47e093d9027e009405083ef0bee177c30688d11012314c5c5410580a202ca072c051020a1aa498b860d119220c407280bc820b05b408281170bee113c08f816d020a045c9d7844f0bee10bc00290e116560e1c18c83cd0316025409b816f25521b64968869f0a2105be5288a3507ce0c6c51d411780a221b403d8ae7122a2324418930915b101ee2178051141e28842fa845100f62cac18d83cd14221dd450a410580a204142fb844f022e05ae2ef816b0971045e22785f7000a290c5128a4b0bb63134218863d19922cac463811721c104160028a1310da2a0c55485f5122a114403f816f020a4aa20b6c11300a200140b681750d524c5c30688c711923f44418869901f6294c98493f509c62f5401281510d0a00220bac0590bee113c0b9811f8bbe12e43068319119220c408f4173a75e039e22785f7085e43843068387165623440c583cd1012039a02cc05110da01640b985f508a21b8c954807b124e08543b786d906321c4c1e583cd152e038c558417395ca14c42d58ac680b3283c5108059143905b60028b6900a2052c2ef843302a617dc870816b8c1a0c64464883118ba4f620a9c005154a2a0c02c8aa8829700145238a43144a0d5c5094121812a0d5409b411f98ba138a08bcb5306320f2c17b8a3e820b2d4c54e86d9262503ee50b93091571039e04883e715b62ea2072ca5301c34c245e540bd800a2db2059c005154d022e4c98121131101fe226831b097101462d1808b00a201fc055cbfd0b5625a203fc1ad016602aa028cc1100fe01442c089a880a316640458c2500fe02cc23c85ef000a02f45e8843f202e118c1fe92dd20760144062827f1b623a3411683b91efd02f605985f50bb6001422881c9135230dc192832115d902ce23c80b3034a0edc74640b388da093c110816300a21714183407f811602f403f81ad180214ac61592fb17ad01fe05e808b00fe06b40598bdd02963012059c0bd011602cc07080e5171e10fc12640e58bb630943b993ee81c3022c0598019166202f40458019167610fc231805116aa12840c581f11efe) (ReplayFast.packedGroup 6 0x2ac00c87d501ba2f4400583eb08d6168c70586750f0637f437285c50b76171c163804313ae146c28f86c51b1a0332021c87b1c2a1db4362864f108d002e02180dd016a1aac0058fd1111220f44188a6d163a2d4c3ae8159015e0f2c0314043816a010a031c09506aa1a7c412812080872b5401f80a306e2097a00cc0190be6182c021806300ae024c96d81890806032c11c831f0f9e064c5ad8be3171604441e9842f029a1e2c6ba886a8197018c021809325b6100c30581890032015c2f985730faa032c18f81930f9e30ac5c5815b02232f8c6998b8a8197447c87c88d30022431a049c0630086024c01785188127010c03180930faa1194292406380861f54031927b0fe5018e5b088610087018c02192db15d5010e031802f019636d402140cba5f62bac031c0cb045e034400c87d50266213c09b811f0b3e044402b85f30272113c031885b03263f44444813f16c62d4c0ed8af8827f0f4c694815b16ae0564590413980ae271454c8ad915662a9c54681950a0e0f441d7411f8266032c06885730c1604fc06587d5003204cc11780d1023e04e2031c9e713aa277403189d08273015c56a89ff175630444838b7e826f032c00c8133045e03440a3859f026e044670586751df61cb402dc0d10dae04e402d8110828f04cc06580d10ae6182c09b813f81f616b209bc0cb01a21f5409b811f8e6a103c2068411023e42943af9065102d04de00c813300ae032c11781df13d22e3c5b48bcb120e2ada099c8010195047e3bf91f4819702ac4084019823e1f74610811f0196006409981358faa1bd43b780b525aa00bc4f389c51b3a000c0b0413381961f5497f85bb0dea1dbc08f80191fc22b545bf92d51b3a2eaa093c02f13d1047e3ea865917a1032e3ea865915d500663ea86590c16006462180cb18861f5432c80f50311045e056873501a2317c118410581da01c407ec06d16fd03de39a840d11a60344104407181da037c038810501a2077c11787df016a213c5e885f307a610bc61f8a99151a113459585b30b6a19cc33180fb156501c607680df020a4b6c03880f501fa037c08292db17a203b40f680df020a01c407a8371187e03dc559407181be041496d8bd101da01c461f8ad480e3037c08292db01a203b42f988d30e6a0534216811717ce2d741e9844d165607742ed8071185e068409a4117820a037c96d80ed17a2042e06f8735085a234c0a680d107a6013c22885db03ba01c409a81a11821041607680ff9c0229b207ecbe7187e2b9a07dc7df1c1619d43c18dfd0dca3bec3af8f1b0d8903de1e383450d3e09541f48291047a2efca0440f5868a040440f40f3800a276202dc0d1103e016c09e40ed81b627fa075c42f06dd039e06d89ec81cb18241f640df81b6204206ec6c90fbe1f4a06dc5ab0b4602ac00480db17e214c461040d990962f4a063c6151682114c5cb40b386ea02ca05ec84b167502ce22d87b505c102c61ee88f881470d3c3388ea1223e03f407c86c7034a3a3495f824481430c6c15e4099867a051a04bc43f07b1021621f820e80db073406c405786e201b2001c371000501461b8810a800f13fc003402f839a00ba012c30b018d00262d18b1d182216ac01283f90b320024042802516c20ff42ed8051000a30649f6809700ae0264050939701461e345a240a3804a0ff45b085db00ae02649cb8c89118e3f440fa89090a82124c24a878d16b62d743da8b15254a4bbc8bf80eb01da066436d87d68143014439b8ac4813332244638909004a01444a4899b024e26d4249896f188e26842308368812f2a9c4be93970f1a2d4a042c08507f20092042c00900a2021421a8a6d0bb6057c02c861a810b00242cc8005183217cc524932112f901662fb82470c1900262cc802525f600940048b6100b200940048097187230c4615808507062ea202cc52b00b1025e02c80511455016602c802525b62ff202cc02525f60026012800500b2025c5f585f72762044c04c860d119220c4984868d001230aa04cca7d0b5614c452e4097804a2fac02c8113000a29245c580091719015e64488c9116a150400280570aae0dec1be8754804b2f4458e85990049013e2fa8096804b168c02c804f004a30642ee852b000a028404c844f0bee10c498d90e1070e2cac0748319064a0c6c0cd83cb01ba2d6c59b80950eae069c07f813304b6457204cc00501421774218844f21c20e1c192819b01ba026496a8baa813308fc04c40a18bba113c2fb843101422d4c18d8c3681431774295844f070e2e2c0cd92d516c5009602c8025180a00949c8844f0bee10c498d90e1070e2cac07483190636062c0cd83cb1696487c5d1404f809e00942c0407f99122fe2027c04f183202cc01293b5136a01fc1f58431017901fe002808b12f9013e2d1805127da009402c80b1009e301460d8431014201fc5ac40a1a7220d14227860d1656231c31e83cb05ee2ed2027d3910dfe10c405180df2302013c07280a116ad039622784311991013e3da844f03ea32242a088c70b72332498d92a90dc60e1c27984f5009e198434140df889e10c40028b8d26364384595838701d20c6c1e6818b16ba0f9c5de40a39816028c60040b180b201449f680252722113c21880df0a5630e466480b116b5037e30688d11012314c4378c0901622d22012cbd1163a026c01280df0a66)) (q (ReplayFast.packedGroup 6 0x21e5be853116e5020e60b80eb16f501ee00580db00ae30fc0c98579206d01be060806f00f6163c247407b81822f32037c06f001603040c9884b206d014600584590bee013406d805700f601e42f18b7f085e014203dc0c117a101c600585f701b627f407589d880df002c06080e6809b013456a4069801604fa026c04d1352019e2cf8688809b01345a94051801615a2026c9a9182236cc7e888c7001604aa021c42f0d9d00ee00f8c24806b007c53740259356007e00f8035004a002c026800500a2000c06d84e10be6110400f87b7007611bc37684b719760a7c19c80670d921b049588d6500ee35dc2b280e90cf60e3465185bb04224edc30688c71fa204e46788552807701bc01d8b5300d20c8402680430016001400180db100e113427085f30ad501be034800b009a000c06d801f16a603bc3c24069809a002c00180db1292002c02680050006036c021880727ee2d4c01d844d09c2158c041404396a600ec0218ad500160134002800301b613842968db31fa2231c64480708087002c026800301b626a201dc0510016013400180db003e1f7c0794025910a00fa00fc01f009a002c00280030076002c026800301b6007c002829f088211bc04383331fd64ac485a8619004a0c3201dc3f70076010a00fc00b003e036c02b804d806a2dfa00fc035007e01340368aa300a200d4026806d16a6007c00585f700d2438c5dd897c809b00d401f8ad5006a2d4c00f800b009a1384034806f023236cc2968fd1118e32240388807065501c6005811914ca05ec600406f936200d45a9801f009a19f440383230bee113400584b9065501a600f8035001625dc08c852d1492201c5bc404d8bee002c0028009138e181448d401f806a0144005801f01b6015c5b4401f806a014400f8051006a00fc0658069009a2ada034c0cd13d901365a9800b272e048201ac04d0fbe002c01a806907a601bc37a87a11e9101a602687df001600d40e6805100d214bc44292d505c63062034c035009a07340288069024e1a1c2918591012501a602687df001600d40e680510f3a03ca026c00b006a01342a68831111603fc2c4806900de02645d5406f809a00d400585df01fe36942268b5280d300d407f83d300e2447c0c5804d0bbe11da01ac9ff006a002c00480690ce2217c4428dad07fd01a6610800b01b61d92026c06f14d900d600580ed00f61f7c07f806f009a01a429784ef25aa306401a80a2809b1f7c005800909de0434749804d1292260c54c404d80161f7c00484ef021a3a4c40e804c80f701c403cc00b01d900d62f9842f001600d44db8119123901c603780ff15aa002c038811914d901c63b289b080df047c005809b01be01e405a8071045e034407f842f00f6164407d806f15be2ffc5da40798016026c06f80ff023e01e411c8591019d01e6005809b01be036c1b88135223e234c863804101ca306430488070c7e050c03c40e58016037c469911f0282182423891bd100e18fc06d8573038e03940a1c7f9281104d607f811f07a610bc2f18ad50bee002c2278b2a80f7002c03d8cdb1122221c0058ad5182204ae2fb8c4c823f002c076809b8256047c07f8135110a1f7c343885f100630643b7800b013624ac3e6896f1312336c99b83b0827f40ac00441398a96252209bc591183104d63b28c2082571ae409541339122221c6268c10825703fc00585870012002c06789fe824f002c028807117990486028898c823f11c430483710f6e002c00484e9028503ce08680f28223002c403800881ff01445e840f38d4a263206ec145030901ee227807a819f2b5461f8c18819b2f249e781710d6d032e005800901e5032600580fe80a3184c3b280511841030600580c080d3002c03440c1a5b6037a051c00b00122702034c0c9061101463f3890e808737dc9fd400b8146002c028804300d101465bf80c100a216c2060c051252a2baa026c04d12dd0146051853700a23082055c05d0385028e00589a8812b14b45cf4051a52a0144005879d0129026e4ff8b5317560c84095409597a2002c4d4805101364b5404a409b80a21f5404d930b0dea01bc3b789ff15aa0ddc5d5409b80a2025621789ff15aa2d4c1e987e880cf0ce48014063897a4a3c31485fc80a3002c4d480438b561a22005cc6510c22bac3ea804300164c2c60c40438086002c02887d500ce2d4c0318b870bee230c291884f16d227fc5b18af907a2026a033c0430faa019c46189f10f0209bc2918315109e105c2248591012602542fb89ff07a6028c04d8b37120e2d5a051cb21120e2c0a04dc1591536222204ac42f0faa230c42789c5151a2a645598ad906360d740ad80cf0eb215244414093957e27a45c789071795019e0058c188087002c04d401f80da2db2005cc6510c231940054019897e3bf4033821c80172bac0058019003e084c00187d50086113c09a80ab109e12ac4ff93bb107a3f4441888890126177c9ff91e90eba2d4c57c8b85015e056407d83d116c5024e51d8a490f2228ca021c0030d6e049c05a8a53080227a200fc095001600643ea809300ae018c02185df0156213c22380a3138a2a64546844d003d02ae0058810808726ec50f8043005d025600c800b0126015c3ea8095109e111c55b80a3909e070204ac00b024d024e3ea900b016a0302031c03f154d010e427825e8017) (q (ReplayFast.packedGroup 6 0xb450f800b001200140038339000600fc0129181005e1b2416a80b1149d00be0058009000600fc8c08005000e0ce406d802500ee010c527402d804a287c015800b001200140018007066a0094305803f003e46043f88f83149d00ae01a800b0012000c06d8005000e0cd400f89b515ce04645f3400996fe002c004802b00160024003801f006a177c017854d1062232430685f10c7e00b2017c079001100ae2fa80510bbe183400588c91062153407640098016002401585a3007617d402885df0c1a2324418854d0bea002c2ef860d118e242401789e6809b0094526402b809a00ac028803b0bbe002c2fa860d119220c42a683e5000e24ac9908ffb13a100ae015804d800e002c02785f5009a01442ef805708a2249c37184b901524aa202bc5df0bea002c30688c9106215344f44051804a29b2027c035009a138400f800b1c022832026c5a30013009400f800b2762002401d85f50c1a231c4648909106201342709309017d0136012803b0012293c01293b1001617d430688c7121200be4b284e0801300949d8800b007617d430688c9106201342a68059004a4ec4005803b000e0024015802f001600949d8803b0bea1834464883101c201360268c19004a4ec401d804f000e295c84f81bd143d013601293b10076013c53a857300a200949d8800b0bea18344648831118e22e44848fd1000e150402c8a5718f2013405c90790811014601293b1000e002c0048051005f1144017405180160024012800707c6295a01ac0250069013e228842f0bea001c00586e3009e4aa40548c36805f4de4954402b8016001c1f18008804b00ac07e8024805701440338025000e00bc02b802b01ea26a202bc06915a90146012800b00a201bc01d402b800e00940178057022e015c0158765136214cc2c78bf48057002c0288c19009217cc012863511122424963876f1202015c017800700da01c40158ba880e300bc29b802b130901b6034861a80af01a40288025000e002c03880570bea18d44488887189a01b46628ace80db002c02880570bea00941e9842f19f21b64038847300da007c01781cd000e182c3f8807b08da040410e873511a63d240a084110a2e376c0e3407b8016009402b85f500a218d44488887189a01a456c405780e201a400f800700ae331456b4057803e30bc00f802500e201a4028842f07a6002c2ed8c3315ce17cc02b849e80e30144012800b009201be2fa81330c69012600f8049136901a60058051004a0f4c217934d111224242fb8069258e1dbc67c86d9089e4e6c07488d503162ffc0038ff5175501a6005802500a20f4c21785f711aa062c5ff8c3f003e30645d68ccd000d01460288bd08057119c2f7825500564cf406b81790101015e0128573005e0734003860b015a0404146808f0b5901463c68006804b00944ff402b87d200ac2859306804b00940288111000e002c00484e90a950146088802500ae00fc028800b2302025202bc051000e002c9aa800880a3044c00f85848093007c1e14025801603b44928007001600242748949007e002c0129181000e07dc0048c9d009225f46f689888093002c003800909d200944a4803f0016002400393550115010e19c8262807f002c06d84e0800f2d4c0038043009200ec01f8051019204da028c5f50016178c028860c800f001c02481e100ad001e3a8800680af015c033800680af00ec00580430bea012401f85e300d21832003c0570076002c2fa88af000e29b202bc043009200fc003805180ae2322003c00700860144024802f007600fc005808525b626944808c6280a3010c01d8049007e01445e886351116015e418854d14d90146021802f039a0124028805713510146021803b009200fc02880690092010c01d85f5007e002c306810b279d01a646888090c6a2f42028c5f50016014462689a280a301a44684007808600ec2fa8049007e002c0038a6d0a9a20bc4848102800f0124037801f021e010c0e68007005e00fc1b885ef010a4b6c21f903b202a014442688c1217a03142a8827f045a0114724807d1ea2364c68a406f803e043c01d800b0c161fc443e4069901218d44c64043808627fa02cc06f1375010e0058009008613540244043808601645e8800b007617d422d832107410166021806900b227fa037d30914050166024803f0076002c06d84e127ee17d449f8059119d01a64f4800b01b6263202cc1f3085e116c46388c911a220c440493f508fa02cc23d404380d2016402189ff0092025c60c803b001617d4620806f118e242423184e70205010e0218069822227fa021c05913fe230c60c800b009200fc034806f11a220240218bd080df002c296807e80b3002c07689a880af029c07b405188c617bc21f9017207623041f9404d8016287c7008ade80932b545a9800b009a036c02b80490bbe01e45bf843702aa0162024ca6d08b217dc0fa800b009a036c02b80df003e0304068803b0f6a0144037810517a201e460c8b7f0a86163c217823707a6340c44488d519f24e6c5d589090316063c0c686e10dbe03c4175896d10fe1dbc1af8049163a08a405086b328123bec2c58567205a1ce44704049801624244b6876f020a037c06886c9088a35d44e5834f083205a4134804880df0144005803b0bee013406d805700de01c403d80830b1e021c217836f1841) (ReplayFast.packedGroup 6 0x3c01281cd1dde344c8bb906f0099009604181cd001e00140128de902ce3bbc035801880a300142d2859b069202f407c86d3026236248ad80511e9e353c1458f6080a303e406580b701060d2408b805700a24eec58e883d1fa220c44448c7301822fea07cc349017a032c03a8083016e0c6408b93bb1d1e3f4444493bd01d2309202cc5a50a3a406c02c84df09f212f407e862c808f1ec402340cb800a18043f09127022e0d2436980f90ae6003c04181cd000a10540e280b1016e064c18c80cb1ddd03e600285e918b1032e9dd883d10623a3c028878b23d60f445d840c3a28a001205ec083016e0d441a4800506322f440e493bb0f163f441e883d311122d8c5be8af9082a03045c640b7801e2b5204fc7d915cd020e00285a913fd01e646980d101fd019e03380c9019e3982033ce6501ae3eaa00cce471e9e032c7ac400f86aa019c002800f0b5227f2007c01900ce003c5fd809f063203ec08b88cd0e522bd200cc067001e2fec04f800506924cb42348b1b22e602dc097812d0b4a006473980cf1c41003e04f81ff00ce001430180a103f20d441a483190bce449c3ea8119009631642d285930b361eb43d787a50b5200a44fe807908d245cc1108019025e04b407c8089017648549e68295088e0cc400780c30586147a03cc439017a020c5c9807917aa2f6c0cf8be48107020c23e4119800a180c89387eb01f7019c1a48b1a813f001430181f9024e03ec2f391270faa00a4095812511a601d40688b2f013e158408c940909f21cec20e412b800a03ec033804b14d503ee093835501f6019c53540fb800a180c2f4811b024a166c3d683d7165e022409781311995019e00280a10dfe019c2de911f024e00240d18187016a10545cc80fa824f16940024067800a045c6128067069216942c980a9024e046c09287ad165e2ff408cc125000a1cd446980750232088a093ce8f06de17e460c4125800a470c6de812d033904867248f5b01aa032c7b18f510b364f4207dc867002203ea08fc0a917890466097809f011101460288a2f0d6a299208bc35117a1044653a8155021b2e140ab8a4882173d540648f5e820b48dc6c4813c82071ffc8b88954820304047a680c91ead04066a780cd1e9503fe2f3861100ee3bec80d804101c9025638f809481fb190c04440fb8112166c25640f79cbe032473140b3852e0a645f780b281eb15d472140f3801a12b2078d1c7191a04ea070cf551a9e03240708f6681db3c4438d8f0c81d73c443878f0e81d31f6461040e798662f743ec8c3081cb166c2d292b48027344c009849681c34fe47af40df89b22fc206dc52917e1036629a8bf081af135c5f840d589a62fc2067c4d117e103362678bf0819713345f840c989922fc2063c4b317e1031626d8bf081831f645b7407f83c601fa05fc34905ad02f69f980c6817349dc002406780ce001200fcadd016a29dc5d9801f17b502d62c9800481674854044401f803e166c60783d103222fca058c59b000900ae155878f0055021e024859300da0712039c07317e100fe01f80870e161c5c7ca40a381462fc2056c09103262d3a054c52717e1029e325908680671fac06888d30b4a04f4019807081474c5472b84d11f35010e02184ac814349f4002408989e2022204dc49317e1026602c84df0f25025e04b871d0e2a3cda04bcf3f0e323d9a01dceab1d623abc01d8e80812b1c947da40938b1a12a2047c19312ad022e38787270e361c8479d8f3922d63cda043cf8f0e0a3e42015c02b1cf502164d389930fb226d2037cb7d02aa01ba03dc07b0e0a1c2c7da4083911620c42f6408189ca471a03fc567054101f6206906080f73ee438b8fb680f302f406c8b4080ef16fc5ba40718bce449c77d85c7256d01be5be815b14e501b621f82e480d33e5c38b8f9280cf49f45a9406386762d4a02cc62124d1008e818802280af2ca461c86b51815014651889f914c5013e6708c4b039e341a026cf451c8e075475c4049989e0012021c6450c961d1a01fc71f0e261c947d94003800614e201dc0030a7900d6219856d23d500b63f0802d005f11bc925402d8a1a4c02015c3191b4e0acc15a8e78804b17a465f401f80063072005c4bd0cde018a004c5a90009001e3f78005983e000e00f81f9000e11b4004800b000a00ac14f8423004a0ce400180db0882354465d86e7062608ec6f1402b805600b42288009000600fc005802f0bbe10cc01a803b12ca2434489883110124f64092847c807700d429b800900160014001801f01aa2ea201ac02d005e10cc2ef802b08a2002400580050006001c14f803f006a25944868913106220249ec847d015e0c647f540358012000c005800501b6007c06a8984805f00ac0058009000600fc012802f12ca24444438c890b4629d2017c00900160014001801f01aa0132016c009001600140018007066a1f44004800b000a000c00380db066a264a015c0090006002c06d8048803f00ac0058009000a000c0038335007e00b42ef801f067200bc01a8abf15661dcc3714035801600240028ad1000d00be0048003007e002c06d8005000e0cd48c0802f172a04644c4402f8672010c21480b0803f002c004800301b6186c00580090006036c00f802b007e46040ec401f800e002c0048005053e000c19a8441003e182c3f88d5f1ac62d42016c02b004a)))) (q (q (ReplayFast.packedGroup 6 0x3c2202cc0070026016206ac183012e021e03780d90525016624682710211004e0038009016a049c058801300b203bc231848d01d2122400780af081e009c6c492f30516040202ccd13038a1dac83d40138012021c0038127016a02c403b9195091a003c01280af01d203bc0e29291087a004c02c80d50a3d0436097843f0a2e032a085c007016a02c484391030c4a188443387b3022e1e4a084c3bf252103fe086837102b6044207ec09703a2051a032c0650211037e06f80b681f3344c0e283bd0df61eca06fc0df039e07540678f0281bf02dc06f81d101cb38e40668e36816f02dc07c80cf1d9d014e01e850f095a4d14312805281ab039482580d481f3031405b40f78ee62ec2028c145018a0142024c0491c69015e062805681e739140668e4281e3057407880cf1ccd03c6066815c81bf39640668e5a81ab344c060c0ef01d1015602a80c91a9e3e8a049cf4101923d0a034c063095901567ce80cd1f3501368898744803b007406480d71ca5007672880cf1f19006e0078f8f0e4e01a200cc047052500360068e4700323d6406a8f608033006c0068018803744ac00487b1009a27fa006c00d0036391c06f8f60803702d49fc400d801a03dc00d80f31e9e024c8168f891a9a03c459790e51e1a3da41d6805510a6215c821882901f215cc089857b018243cc28992151db639fc7c288a3003a18bc310823309820dc428b40f9a1ca3da48168f89165e3c3402a88591026034c64685671d523b6c08e8af0812703e47a7400d9e9e065c049800d0982188406084a68037381400d8de081f319149fc9041001a030425640f7818a03ce72e80b50162034e25f80d3097903c607e80ff025612fc069c62101e5026e2758d88812f025c0668d4f1d8d025e76780c91d91025607b80d7019e3ea2045c097001e02d4078810b02021ec4045809501f219a2045c08b00f2026a04bc08b0162003c06981048117003c05a80f10162022c031807301ca025c0a8408b816a003c078810b01161c9c04a80f91e65026e5e7800f016a03c400489ff0162026c5fd80f901a6042c08087b10cd1034e0578139001e02d407880b100c6039425680d300e103e600784910192042c08086790f623d0a04dcc1714d6303c04d80f88117003c05a80f1015e04e4045810a81a71a6c05880771ffa057c057813f01a6034409e84910ca6055c073800902b227fa0abc00f02ae3d7a0afc69b016248dc080415d9f620314732415782ae03347da8f93281e3e1a0acca6b181e03e45e7415782ba055c0ac415d82ba055c7c7415d82ae3ed43888fb282b305647dc870d1f2d056639187091f29055e0ab81590e021c647cc415982ae3edc3838f9282af1c0c38e87151f21055686a812882a7106c21081f9016a1e7c99e81c482a33d840668f58829b11a40d982ae8297052c6a780c91f5d052e7d380cd1f59051e78280cd1e0d051671a8d4f1c71050e1ac8822806b02bc0fe8fee800b00d400241218242001200fc01f0009016602c800480f301e400240e581ca0012043c087000900ce01980048283406c002413f91f60012049c093000904f6967800480db01b4002407180e2001203bc077000900b6016800482770f5c00240a5814a001209ccc590009046e08d8004826f32cc00240bb81760012025c04b000904d69258004826710540024131a24e0012097d281000904b6a0980048257169c0024129a2e60012092c7e50009048e8e18004823f45b40024119a296001208bcbe10009044e2ff80048207183c00240ff8b3a001207ec595000903ee3f5800481df180c00240e98c22001206ec5e9000902be2f38004812b047c5e74069812a01a2054c0050bce19b44348fbd0ded008e00285e70cda008a04fc5d70aba0372014c00500521f546564099957e027c5714025804a02a44cf40918efa4d5a046c00f01e101ce9e88063801e02340744049819238da01cc31900e6001493380af016a306401c80ef00c500e6002800913fe02d41c58049007201b40e2833b18320d4c08780910fde023c789403986a600140048127016a0cec1a389ff02263064940926700720e2c039843f00921f54948808707f6255c5598099280e043c0488e8b0b361a040cf8ace8133255c71980fd01f603fc04c8e3b0e2a2b8a07fd1c115cd03f63cf82731c7a0e9c71840fb92ae38e2077c0ef025233d2039c00501061694039405b801e016a07cc541024502a60548025134d03a601e813c81b74b048ac40cba3260bba061cbef020500d62f39196805f003c09e402581b2036c5fd401f996600bc433400f8162009405a8351179a02d4012800f15be0d54002801f010602d4012800f06a20d2418c833d089e17a462c80e7163a48fc4448fd1121230cc95280ad25dd007e19e8025016a2d6408b800f016a009424c835501060d441a48005063200d461380cb082a007a01ac117001e02d4012849901d20d5404183510692001418c8c29164a00d40658b1307a210540618ba281d302d40128a6881973a3c073847d111620c48f48a788183163400240bd9c82353c72240b79c5a0334715406b80d6035c6a78e5a80d7395c0628f9c80af035c7a6405181ae3c1a012c35501060d2418c80b7019603e4012811700ae4eec58e8fd10862222407493bc804b014400285a50b360d2405e80f90da6020c05b81930ae6) (ReplayFast.packedGroup 6 0x244ff80290f5a005c00980af00521eb405a801b0012000c06081c48007049c00180b500524fe43d6801b0056019c051800700421a7c139801d08ea1c9c5e740218266049c00180b500524fe43d6801b0056019c3cf87a9002602bc004869f0d361a4c0a98023005a008408a80331bca171407440338056004c003862d19fe02141ac875a805b502c00980af016203bc234809102924d8c316402b8052004c0018127016a002402e907b004e464c689846904f21a6c34981410122072a00dc0b5024e00a49fc80030126000c0148033024e002401a869f00261e7c3d6869b005a008c0588047009209e41e280b518324fe4015805503a2065400d80c9175a3b4c76c87bd1dad00ae00180290066049c00480350d3e004c3cf87ad0d3600b401180b1008e012413c828b016a4fe4003811b0cce35d41888045065200aa016c02d015204da024c51722b1011e014879f0066049c004803504f21a4c34d869f050a0a2c05a93f90f5a1ea40098003000e02c42d780471b464f84a0380db026a0c3409181f70886008c6a8862d19fe0ca4015804301c101160e88043015a3b8a01ac0290f5a005e0938007002d00ce0938003016a00a49fc80a30092074c3cf809501ea3062014c003024e00a40448b2f00a2011404140298006049c05a80810201004e0018127016a00244ff8013006a00cc0148081008b01ac0e980bc808701b40734035824e2cbc0094033816a00cc09393f9002500ce001812700a2004c05a808080573c040648efe80531eb400381270d3e022c012401b803615d47cd81d11d8d006e7cf81d11d95006609381008027000c09380190026040200cc003000e049c08087ad024e005e34f808a80271a7c0124011819e0314784400f8e421c6c00d40058e42023c0764003801202d4001800501de003c0098011043e08842369254802702c400480b5024e004c001800501de005c0078029242a001c25692b5095218840258019005646f4456807d028500ae04e82950532099417f8154803302bc31280ef0a1e144c43881490a9e11b49b4821e800b000c0778017001e049c0588004802f049c05887ad0262417a002c005006e11a4094921516ca4952002d2b5095202ec0528004801f000c0778063001e11a40a68220801f000c00781270162485403980690c4202844114003824e0024058800301ba04ec09c880700724f4425692b5002e003c03c80750066016c068879b1ffa27fc01f80e317522c6c5be83cf0055005e0588127000600e4256862527a2037409d80290026002c05a8009183200d43cd81030086005404e80171fbe006200bc00b024e02c401c93d10df6002405a8013005204ec25686250086005c00a80dd0a1e014c04f806e808700e406e8fdd0a9e144a01ac0b1024e000c01c84ad0c46188431793d101ba04e40058007016a002401a80430de6013c078809d008a3d9c7af8cb11ed9013e60c806d009d010e01c84ad0c46188495a93d10086016439e4039807a010408c400380061a7c01c800301f600d4004800b024e017c01b804100dd017e00180fb024e02c425692b50952010c31086230e7a049402cc33f0df900d605a80091a260162001c009000e00e405a8c19024e00a4009800b0162485400187ad0f36040c3d2801900fe344c0e2907b016e0e6425684a916ca0a5405982930c4a0d6419883bb02920b0401a806510750066000804f0aea3d0c7ab83a9018a390c01b809d00be0f1404789e28007002401c800b024e02c490a80b5000600f401b80411a264e0441d807b00323adc0678e2880f7049c004806f81be27fa001c009000e00e405a8c190016049c05893d1095a4ad425484ff015e04e47fe8059009e01b47b38f5f00f6031c001406d93fe064c04c4059824e02c49e89215016a002407c907b0529013e77580cd1dd900e600381270162003c03180390086022a01cc00f024e02c408280af0272018c95a86fb242a02fc03480730052004c003800901f6040c4ff8ffd007e2c6c15c851303020e645be806f1d6a2f8a009c013001245a409380b1242a02d40fc81c5082610841c98d0719c234b44de8d3c802707ec0fc81270162485405a80090026344c05581c327a216da009c00922d2503412d86a1009e27fa005c0b50162049c0694007824e02d4058805901a601b400392790072004c093800b00a101b602c80b5024e4fe2005c013025a002405a89ff1832023c09380b500b2001c05880c30015016600392790072004c0968009016a27fc09380b1010e02243cf809518320164024808f00da265a024c049019e035c78240598146016406a81d5009101660e98058810f047c1a9800724f200e4009812d001202d44ff812701624854065879f2256011c0978c19010e0354047845f1289035675780cf1c4d032e09380b1242a001c93c80390026002405a89ff01be01048e484ad0f66032c0368bed029d032e0c190a308761af202cc57503a238aa02ac055010e03247564055810e3aba01cc11f00b2049c00480b513fe02c41a9833b051600e402a810b0102035202ac0dd021900e6093800905160cec1a98059002604b400380b513fe10ec60c805501ba2fb401c80cb134e1b344268061021e03ac0668f0a80ab02d40938009051602c406d8081002600244ff81270162420c843809700aa074407e8d4f0192)) (q (ReplayFast.packedGroup 4 0x49c05a8e12800b000404180030f5e1ec409380b1000a022495a904b007203a4077812700061ec40448041016e02c490a87af01e21eac3d080b50012344c003800d07e20f94047847e801b03fc02193a70269001e00880e4800b000400187b1024e02c405381008003000c3d781270162001c0008005001a01c404d400d80061ec400e8018800b000c3d8801d000e049c01b81008003001c041801d003602d40188005001a000460c400d80061ebc09380b9011500060018127001209d414387a10f6200043d787ab016a02c40098017280e0fd41f4828116fa079400690870c5e1884311801f0de6003c00a815b01ee30b200acee11daa3b040f58edc801f1d2c1be803b0aea065475f8ed31d8a1994768400d82960df404b40058062000c09382870f5e1ec4004800f007e004c04e83e9002a02d400187b10f5e306400280ef0432041c0874007803a000c3d88089024e02c40039237005e0092003c0030f5e01dc093801d001a1ec4044801b0f4202c4057851f027200f42568ffd000e048200ec0030f5e049c05a80b101a601dc09f808d0049006e00187af0f62049c05a80b100363d9c6a780c51eaa086c726401b80061ebc3d881271ece03347af40178006049c00480b107ea0122009c003024e02d41f48026800f1c0c25780008007) (q (ReplayFast.packedGroup 1 0x1600080030f5e1ec409380b1000a002c07980cf018a3d5a002c287014e1d1a000c0030f62049c05a80b10002001400392b50102002602b80bc800f) (ReplayFast.packedGroup 0 0x405a8127000a000c3d887af000e002414380610099001e00187b10032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32562 : (runProg 6 (evenMask 217) (s32562,get4 s32562 0) p32562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h39 h40 h62 h80 h84 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have good : Claims4 f s32562 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3327,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z693 u16 16),(R (R Z5035 u39 39) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5800 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2411 109),Z6596,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z172,Z3591,Z172,Z172⟩,⟨(R u84 Z1029 84),(R (R Z5192 u62 62) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1632 u16 16),Z6040,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2628,Z7037,Z2628,Z2628⟩⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨Z1181,Z5448,Z1181,Z1181⟩,⟨(R u40 Z1925 40),Z6220,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2841,Z7334,Z2841,Z2841⟩⟩,⟨⟨Z507,Z4839,Z507,Z507⟩,⟨Z1335,(R (R Z5631 u39 39) u103 103),Z1335,Z1335⟩,⟨(R u108 Z2224 108),Z6394,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3031 124),Z7525,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z773 u80 80),Z5072,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1494 93),(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3644,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z5238,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1753,Z6084,Z1753,Z1753⟩,⟨(R u84 Z2673 84),Z7092,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z365,Z4741,Z365,Z365⟩,⟨Z1209,(R (R Z5492 u62 62) u126 126),Z1209,Z1209⟩,⟨Z1975,Z6272,Z1975,Z1975⟩,⟨(R u40 Z2857 40),(R (R Z7406 u16 16) u80 80),(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨Z536,(R (R Z4874 u62 62) u126 126),Z536,Z536⟩,⟨Z1362,Z5674,Z1362,Z1362⟩,⟨(R u108 Z2283 108),Z6444,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7696,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3464,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,(R (R Z5119 u39 39) u103 103),Z926,Z926⟩,⟨(R u93 Z1531 93),Z5958,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2532 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z277,Z3733,Z277,Z277⟩,⟨Z1124,Z5267,Z1124,Z1124⟩,⟨(R (R Z1814 u97 97) u103 103),Z6124,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2764,Z7224,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z4767,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1235,Z5541,Z1235,Z1235⟩,⟨(R u45 Z2084 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2889 u104 104),(R (R Z7434 u16 16) u80 80),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z559,(R (R Z4929 u39 39) u103 103),Z559,Z559⟩,⟨Z1408,Z5713,Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z6488,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z979,Z5158,Z979,Z979⟩,⟨(R u93 Z1581 93),Z5996,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2586 49),Z6847,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z296,Z3800,Z296,Z296⟩,⟨Z1152,Z5302,Z1152,Z1152⟩,⟨Z1848,(R (R Z6174 u16 16) u80 80),Z1848,Z1848⟩,⟨Z2805,Z7287,Z2805,Z2805⟩⟩,⟨⟨Z483,Z4814,Z483,Z483⟩,⟨(R Z1278 u17 17),Z5594,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2171,(R (R Z6347 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u124 Z2975 124),(R (R Z7474 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z594,Z4993,Z594,Z594⟩,⟨(R u84 Z1444 84),(R (R Z5745 u62 62) u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2334 45),Z6552,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3339,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z718 u80 80),(R (R Z5052 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1477 29),Z5813,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2424 109),Z6660,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3614,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1033 84),Z5215,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1655 u80 80),Z6052,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7054,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z348 u103 103),Z3880,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1192,Z5457,Z1192,Z1192⟩,⟨(R u40 Z1940 40),(R (R Z6236 u16 16) u80 80),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2845,Z7364,Z2845,Z2845⟩⟩,⟨⟨Z511,(R (R Z4847 u62 62) u126 126),Z511,Z511⟩,⟨Z1347,Z5642,Z1347,Z1347⟩,⟨Z2235,Z6410,Z2235,Z2235⟩,⟨Z3037,Z7618,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z900,Z5091,Z900,Z900⟩,⟨(R u93 Z1498 93),(R (R Z5841 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2512 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1091 u81 81),Z5246,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1760 u97 97),Z6092,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2708 113),Z7158,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4747,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1217,(R (R Z5508 u62 62) u126 126),Z1217,Z1217⟩,⟨(R u40 Z2043 40),Z6288,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z2867,(R (R Z7410 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z543,(R (R (R (R Z4881 u39 39) u62 62) u103 103) u126 126),Z543,Z543⟩,⟨Z1370,(R (R Z5683 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6454,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7739,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3491,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z934 u81 81),(R (R Z5125 u62 62) u126 126),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1553,Z5968,Z1553,Z1553⟩,⟨(R u113 Z2553 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z284,Z3759,Z284,Z284⟩,⟨Z1134,(R (R Z5277 u39 39) u103 103),Z1134,Z1134⟩,⟨(R u40 Z1819 40),Z6132,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2776,Z7251,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4782 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1239 84),Z5555,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2121 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,(R (R Z7443 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z563,Z4955,Z563,Z563⟩,⟨Z1412,(R (R Z5723 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z6498,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3546,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1017 84),(R (R Z5166 u39 39) u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u93 Z1591 93),Z6014,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2590 49),Z6877,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z300,Z3821,Z300,Z300⟩,⟨Z1160,Z5424,Z1160,Z1160⟩,⟨(R u108 Z1858 108),Z6182,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2818,(R (R Z7296 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨Z492,(R (R Z4818 u39 39) u103 103),Z492,Z492⟩,⟨(R u93 Z1292 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2178 108),Z6356,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z2988 124),(R (R Z7481 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z5004 u39 39) u103 103),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5753 u39 39) u103 103),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2359 109),Z6560,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z722,Z5059,Z722,Z722⟩,⟨(R u93 Z1486 93),(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6668,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u84 Z181 84),Z3618,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1037 84),(R (R Z5227 u39 39) u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1712,Z6060,Z1712,Z1712⟩,⟨Z2660,(R (R Z7080 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R Z352 u103 103),Z3885,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1197,Z5466,Z1197,Z1197⟩,⟨Z1967,Z6246,Z1967,Z1967⟩,⟨Z2849,Z7387,Z2849,Z2849⟩⟩,⟨⟨Z518,Z4855,Z518,Z518⟩,⟨Z1353,Z5656,Z1353,Z1353⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6426,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3044,Z7674,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3452,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z906 u17 17) u20 20),Z5098,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u29 Z1502 29),(R (R Z5858 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),Z6766,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z255,Z3690,Z255,Z255⟩,⟨Z1107,Z5254,Z1107,Z1107⟩,⟨Z1765,Z6106,Z1765,Z1765⟩,⟨Z2731,Z7182,Z2731,Z2731⟩⟩,⟨⟨Z391,Z4755,Z391,Z391⟩,⟨(R Z1227 u20 20),(R (R Z5524 u39 39) u103 103),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u40 Z2047 40),(R (R Z6298 u16 16) u80 80),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2873,(R (R Z7423 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z548,(R (R Z4899 u62 62) u126 126),Z548,Z548⟩,⟨Z1383,(R (R Z5691 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u45 Z2299 45),Z6470,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7786,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z5137,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u29 Z1557 29),Z5978,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2557 113),Z6819,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z288,Z3764,Z288,Z288⟩,⟨Z1140,(R (R Z5286 u39 39) u103 103),Z1140,Z1140⟩,⟨(R u40 Z1825 40),Z6148,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2783,Z7260,Z2783,Z2783⟩⟩,⟨⟨Z465,Z4802,Z465,Z465⟩,⟨(R u84 Z1244 84),(R (R Z5562 u39 39) u103 103),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2136,(R (R Z6334 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u113 Z2928 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z568,(R (R Z4964 u62 62) u126 126),Z568,Z568⟩,⟨Z1419,(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126),Z1419,Z1419⟩,⟨(R u109 Z2324 109),Z6518,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3261⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨(R u84 Z1021 84),Z5172,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u93 Z1595 93),Z6024,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2605 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z314,Z3843,Z314,Z314⟩,⟨Z1169,Z5434,Z1169,Z1169⟩,⟨(R Z1867 u104 104),Z6194,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2831,(R (R Z7304 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z498,Z4825,Z498,Z498⟩,⟨Z1307,Z5608,Z1307,Z1307⟩,⟨Z2187,Z6366,Z2187,Z2187⟩,⟨Z3011,(R (R Z7487 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z618,(R (R Z5013 u39 39) u103 103),Z618,Z618⟩,⟨(R u124 Z1452 124),(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2382,Z6578,Z2382,Z2382⟩,(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3373,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z767,(R (R Z5065 u39 39) u103 103),Z767,Z767⟩,⟨(R u93 Z1490 93),(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2495 49),Z6694,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3633,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1041 84),(R (R Z5233 u62 62) u126 126),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1735 u33 33),Z6068,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2666,Z7085,Z2666,Z2666⟩⟩,⟨⟨(R u40 Z357 40),Z4736,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1201,(R (R Z5481 u39 39) u103 103),Z1201,Z1201⟩,⟨(R Z1971 u104 104),Z6256,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2853,(R (R Z7400 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z525,(R (R Z4860 u39 39) u103 103),Z525,Z525⟩,⟨Z1357,(R (R Z5664 u39 39) u103 103),Z1357,Z1357⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6436,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 Z3082 124),Z7684,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3458,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z922 84),Z5111,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1508 29),(R (R Z5871 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),Z6773,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z3716,Z270,Z270⟩,⟨Z1114,Z5261,Z1114,Z1114⟩,⟨(R (R Z1791 u33 33) u39 39),Z6114,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2757,(R (R Z7197 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z4760 u39 39) u103 103),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1231,Z5531,Z1231,Z1231⟩,⟨(R u40 (R Z2051 u39 39) 40),(R (R Z6303 u16 16) u80 80),(R u40 (R Z2051 u39 39) 40),(R u40 (R Z2051 u39 39) 40)⟩,⟨Z2881,(R (R Z7429 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z555,(R (R Z4913 u39 39) u103 103),Z555,Z555⟩,⟨Z1402,(R (R Z5703 u62 62) u126 126),Z1402,Z1402⟩,⟨(R u45 Z2312 45),Z6480,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7845,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z969 84),Z5147,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u29 Z1567 29),Z5988,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),Z6830,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z292,Z3794,Z292,Z292⟩,⟨Z1145,(R (R Z5296 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1834,Z6162,Z1834,Z1834⟩,⟨Z2787,Z7264,Z2787,Z2787⟩⟩,⟨⟨Z474,Z4806,Z474,Z474⟩,⟨Z1251,(R (R Z5575 u62 62) u126 126),Z1251,Z1251⟩,⟨(R Z2159 u44 44),(R (R Z6342 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2946,(R (R Z7456 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4983 u39 39) u103 103),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1440,Z5737,Z1440,Z1440⟩,⟨Z2329,Z6534,Z2329,Z2329⟩,Z3273⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3581,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1025 84),(R (R Z5181 u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1628,Z6032,Z1628,Z1628⟩,⟨(R u113 Z2615 113),Z6948,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z328,Z3850,Z328,Z328⟩,⟨Z1175,(R (R Z5441 u62 62) u126 126),Z1175,Z1175⟩,⟨(R u109 Z1905 109),Z6210,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2837 u103 103),Z7311,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z503,Z4831,Z503,Z503⟩,⟨Z1322,(R (R Z5623 u62 62) u126 126),Z1322,Z1322⟩,⟨(R Z2212 u44 44),Z6386,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3026 124),Z7513,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5027 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1456 84),(R (R Z5789 u39 39) u103 103),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2394 45),Z6588,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z694 u16 16),(R (R Z5040 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1469 29),Z5801,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2412 109),Z6600,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3594,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1030 84),Z5209,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1650,(R (R Z6042 u16 16) u80 80),Z1650,Z1650⟩,⟨(R Z2649 u60 60),Z7039,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z340,Z3866,Z340,Z340⟩,⟨Z1184,(R (R Z5452 u62 62) u126 126),Z1184,Z1184⟩,⟨Z1931,Z6224,Z1931,Z1931⟩,⟨Z2842,Z7344,Z2842,Z2842⟩⟩,⟨⟨Z508,Z4840,Z508,Z508⟩,⟨Z1341,Z5632,Z1341,Z1341⟩,⟨(R u108 Z2225 108),Z6402,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 Z3032 124),Z7533,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z774 u80 80),Z5088,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5834 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3645,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1077 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1755,Z6086,Z1755,Z1755⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7093,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u40 Z366 40),Z4742,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1210,Z5493,Z1210,Z1210⟩,⟨(R Z1976 u104 104),Z6276,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2858,(R (R Z7407 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z537,(R (R Z4876 u39 39) u103 103),Z537,Z537⟩,⟨Z1364,(R (R Z5678 u62 62) u126 126),Z1364,Z1364⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6446,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 Z3089 124),Z7699,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3465,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,Z5120,Z927,Z927⟩,⟨(R u93 Z1532 93),Z5960,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2549 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z281,Z3735,Z281,Z281⟩,⟨Z1125,(R (R Z5269 u39 39) u103 103),Z1125,Z1125⟩,⟨(R Z1815 u97 97),Z6126,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2770,Z7226,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),Z4772,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1236,(R (R Z5543 u39 39) u103 103),Z1236,Z1236⟩,⟨(R u109 Z2110 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2890 u104 104),(R (R Z7435 u16 16) u80 80),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z560,Z4933,Z560,Z560⟩,⟨Z1409,(R (R Z5715 u62 62) u126 126),Z1409,Z1409⟩,⟨(R u109 Z2317 109),Z6490,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3235⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3538,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z980,Z5161,Z980,Z980⟩,⟨(R u93 Z1582 93),Z6006,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2587 49),Z6854,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z297,Z3811,Z297,Z297⟩,⟨Z1154,(R (R Z5308 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u108 Z1852 108),(R (R Z6176 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2810 u39 39),Z7289,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z486,Z4815,Z486,Z486⟩,⟨(R u93 Z1281 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2175 108),(R (R Z6348 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z2976 124),(R (R Z7475 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4994 u39 39) u103 103),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1445,(R (R Z5748 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u45 Z2336 45),Z6554,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3351,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z719 u80 80),Z5053,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1483 29),(R (R Z5816 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2435,Z6662,Z2435,Z2435⟩⟩,⟨⟨Z178,Z3615,Z178,Z178⟩,⟨(R u84 Z1034 84),Z5218,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1656 u80 80),Z6054,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7064,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R Z349 u103 103),Z3881,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1193,(R (R Z5462 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1943,Z6238,Z1943,Z1943⟩,⟨(R u40 Z2846 40),Z7366,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z512,Z4848,Z512,Z512⟩,⟨Z1348,(R (R Z5648 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2241,Z6412,Z2241,Z2241⟩,⟨Z3038,Z7638,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z901,Z5092,Z901,Z901⟩,⟨(R u93 Z1499 93),(R (R Z5848 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),Z6755,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3665,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z5247,Z1095,Z1095⟩,⟨(R Z1761 u97 97),Z6094,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2714 113),Z7176,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,(R (R Z4749 u62 62) u126 126),Z380,Z380⟩,⟨Z1221,Z5510,Z1221,Z1221⟩,⟨(R u40 Z2044 40),Z6292,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2868,(R (R Z7411 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z544,(R (R Z4882 u39 39) u103 103),Z544,Z544⟩,⟨Z1376,(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126),Z1376,Z1376⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6456,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7740,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z936,Z5126,Z936,Z936⟩,⟨(R u29 Z1554 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2554 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z285,Z3760,Z285,Z285⟩,⟨Z1135,Z5278,Z1135,Z1135⟩,⟨Z1821,Z6134,Z1821,Z1821⟩,⟨Z2779,Z7255,Z2779,Z2779⟩⟩,⟨⟨Z455,Z4783,Z455,Z455⟩,⟨(R u84 Z1240 84),(R (R Z5557 u62 62) u126 126),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2122 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z564,Z4957,Z564,Z564⟩,⟨Z1413,(R (R Z5725 u39 39) u103 103),Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z6500,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3547,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1018 84),(R (R Z5168 u39 39) u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u93 Z1592 93),Z6016,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2591 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z302,Z3823,Z302,Z302⟩,⟨Z1164,Z5427,Z1164,Z1164⟩,⟨(R u108 Z1859 108),Z6184,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2820,(R (R Z7298 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z495,Z4819,Z495,Z495⟩,⟨(R u93 Z1293 93),Z5602,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,Z6358,Z2179,Z2179⟩,⟨Z2992,(R (R Z7484 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u108 Z607 108),Z5008,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u124 Z1449 124),Z5757,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2360 109),Z6562,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z724,Z5060,Z724,Z724⟩,⟨(R u93 Z1487 93),(R (R Z5822 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2490 49),Z6676,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3619,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1038 84),Z5228,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1723,Z6062,Z1723,Z1723⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7081 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z353,Z3886,Z353,Z353⟩,⟨Z1198,(R (R Z5473 u39 39) u103 103),Z1198,Z1198⟩,⟨Z1968,Z6248,Z1968,Z1968⟩,⟨(R u40 Z2850 40),Z7394,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z519,(R (R Z4857 u62 62) u126 126),Z519,Z519⟩,⟨Z1354,Z5659,Z1354,Z1354⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6428,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3051,Z7677,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3454,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5100 u62 62) u126 126),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u29 Z1503 29),(R (R Z5862 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),Z6768,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z261,Z3691,Z261,Z261⟩,⟨Z1108,(R (R Z5256 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1774,Z6108,Z1774,Z1774⟩,⟨Z2734,(R (R Z7188 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z400 u80 80),Z4756,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1228 84),Z5525,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u40 Z2048 40),(R (R Z6300 u16 16) u80 80),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2875,(R (R Z7424 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z550,Z4900,Z550,Z550⟩,⟨Z1391,Z5694,Z1391,Z1391⟩,⟨(R u45 Z2300 45),Z6472,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3100 124),Z7833,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5140 u39 39) u103 103),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u29 Z1564 29),Z5980,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2558 113),Z6820,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z289,Z3773,Z289,Z289⟩,⟨Z1142,(R (R Z5288 u39 39) u103 103),Z1142,Z1142⟩,⟨Z1828,Z6154,Z1828,Z1828⟩,⟨(R Z2784 u126 126),Z7261,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z466,Z4803,Z466,Z466⟩,⟨(R u84 Z1245 84),(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2156,(R (R Z6336 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u113 Z2933 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z573,(R (R Z4971 u39 39) u103 103),Z573,Z573⟩,⟨Z1425,(R (R Z5731 u39 39) u103 103),Z1425,Z1425⟩,⟨(R u109 Z2325 109),Z6520,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3263⟩⟩,⟨⟨⟨Z159,Z3572,Z159,Z159⟩,⟨(R u84 Z1022 84),Z5174,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1606,Z6026,Z1606,Z1606⟩,⟨(R u113 Z2612 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z317,Z3847,Z317,Z317⟩,⟨Z1171,(R (R Z5435 u39 39) u103 103),Z1171,Z1171⟩,⟨(R u45 Z1879 45),Z6196,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R Z2834 u103 103),(R (R Z7305 u16 16) u80 80),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z499,Z4826,Z499,Z499⟩,⟨Z1309,(R (R Z5609 u39 39) u103 103),Z1309,Z1309⟩,⟨Z2189,Z6368,Z2189,Z2189⟩,⟨Z3018,(R (R Z7488 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5021 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u84 Z1453 84),(R (R Z5767 u39 39) u103 103),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2383 45),Z6580,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨Z35,Z3375,Z35,Z35⟩,⟨Z768,Z5066,Z768,Z768⟩,⟨(R u93 Z1491 93),(R (R Z5827 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2496 49),Z6696,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3639,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1042,Z5234,Z1042,Z1042⟩,⟨(R Z1736 u33 33),Z6078,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7086,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z359,Z4738,Z359,Z359⟩,⟨Z1203,(R (R Z5484 u39 39) u103 103),Z1203,Z1203⟩,⟨(R Z1972 u104 104),Z6258,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u40 Z2854 40),(R (R Z7401 u16 16) u80 80),(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨Z531,(R (R Z4866 u62 62) u126 126),Z531,Z531⟩,⟨Z1358,Z5668,Z1358,Z1358⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6438,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7688,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3460,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z923 84),(R (R Z5113 u62 62) u126 126),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1527 93),Z5907,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),Z6774,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z273,Z3719,Z273,Z273⟩,⟨Z1116,Z5262,Z1116,Z1116⟩,⟨Z1799,Z6118,Z1799,Z1799⟩,⟨(R Z2758 u62 62),(R (R Z7200 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4761,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u84 Z1232 84),(R (R Z5534 u39 39) u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u40 (R Z2053 u39 39) 40),(R (R Z6304 u16 16) u80 80),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨Z2884,(R (R Z7430 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨Z556,(R (R Z4919 u62 62) u126 126),Z556,Z556⟩,⟨Z1403,Z5704,Z1403,Z1403⟩,⟨(R u109 Z2313 109),Z6482,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z970 84),Z5148,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u29 Z1568 29),Z5990,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),Z6833,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z293,Z3795,Z293,Z293⟩,⟨Z1146,Z5297,Z1146,Z1146⟩,⟨(R u40 Z1837 40),Z6164,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2789,Z7278,Z2789,Z2789⟩⟩,⟨⟨Z475,Z4809,Z475,Z475⟩,⟨Z1254,(R (R Z5582 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u108 Z2164 108),(R (R Z6343 u16 16) u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7457 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4985,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u84 Z1441 84),Z5739,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2330 45),Z6536,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3274⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3582,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1026 84),Z5182,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1629 u16 16),Z6034,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2616 113),Z6971,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,Z3854,Z329,Z329⟩,⟨Z1177,Z5442,Z1177,Z1177⟩,⟨(R u109 Z1906 109),Z6212,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2838 u103 103),Z7314,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z504,Z4834,Z504,Z504⟩,⟨Z1323,(R (R Z5626 u39 39) u103 103),Z1323,Z1323⟩,⟨(R u108 Z2217 108),Z6388,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3028 124),Z7516,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5028,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z5792 u39 39) u103 103),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u45 Z2395 45),Z6590,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3333,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z695 u16 16),Z5043,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1472 29),(R (R Z5805 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2420 109),Z6656,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z174,Z3595,Z174,Z174⟩,⟨(R u84 Z1031 84),Z5211,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1653 u80 80),Z6046,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7052,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z343,Z3868,Z343,Z343⟩,⟨Z1186,Z5453,Z1186,Z1186⟩,⟨(R u40 Z1936 40),Z6228,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u40 Z2843 40),Z7353,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z509,(R (R Z4841 u39 39) u103 103),Z509,Z509⟩,⟨Z1342,(R (R Z5636 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2230,Z6404,Z2230,Z2230⟩,⟨(R u124 Z3034 124),Z7552,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z776,Z5089,Z776,Z776⟩,⟨(R u93 Z1496 93),(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),Z6747,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3647,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z5243,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1756,Z6088,Z1756,Z1756⟩,⟨(R u49 Z2682 49),Z7117,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u40 Z369 40),(R (R Z4743 u39 39) u103 103),(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1215,(R (R Z5497 u62 62) u126 126),Z1215,Z1215⟩,⟨(R u40 Z2041 40),Z6280,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u40 Z2859 40),(R (R Z7408 u16 16) u80 80),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z539,(R (R Z4877 u39 39) u103 103),Z539,Z539⟩,⟨Z1368,Z5679,Z1368,Z1368⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6448,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7722,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨Z88,Z3488,Z88,Z88⟩,⟨Z928,Z5121,Z928,Z928⟩,⟨(R u93 Z1534 93),Z5962,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2551 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z282,Z3756,Z282,Z282⟩,⟨Z1128,(R (R Z5275 u62 62) u126 126),Z1128,Z1128⟩,⟨(R (R Z1817 u97 97) u103 103),Z6128,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2772,Z7229,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z441 65),Z4775,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1237,(R (R Z5549 u62 62) u126 126),Z1237,Z1237⟩,⟨(R u109 Z2115 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2891 u104 104),(R (R Z7439 u16 16) u80 80),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z561,(R (R Z4935 u62 62) u126 126),Z561,Z561⟩,⟨Z1410,(R (R Z5717 u39 39) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2318 109),Z6494,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z988 u81 81),(R (R Z5163 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u93 Z1583 93),Z6008,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2588 49),Z6855,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z298,Z3813,Z298,Z298⟩,⟨Z1155,Z5309,Z1155,Z1155⟩,⟨(R u108 Z1853 108),Z6178,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2815,Z7292,Z2815,Z2815⟩⟩,⟨⟨Z488,Z4816,Z488,Z488⟩,⟨(R u93 Z1286 93),Z5597,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2176 108),Z6350,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z2986 124),(R (R Z7477 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z599,Z4998,Z599,Z599⟩,⟨(R u124 Z1446 124),Z5749,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2338 45),Z6556,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z720 u80 80),(R (R Z5056 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1484 93),(R (R Z5817 u39 39) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2458 u16 16) u44 44),Z6664,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨(R u84 Z179 84),Z3616,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1035 84),(R (R Z5220 u62 62) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1657 u80 80),Z6056,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z7068 u16 16) u80 80),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R Z350 u103 103),Z3882,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1195,Z5464,Z1195,Z1195⟩,⟨Z1956,Z6242,Z1956,Z1956⟩,⟨Z2847,Z7383,Z2847,Z2847⟩⟩,⟨⟨Z513,(R (R Z4851 u39 39) u103 103),Z513,Z513⟩,⟨Z1350,(R (R Z5652 u62 62) u126 126),Z1350,Z1350⟩,⟨(R u108 Z2269 108),Z6414,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3042,Z7643,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3437,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z904 u17 17) u20 20),Z5093,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1500,Z5849,Z1500,Z1500⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6758,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z244,Z3670,Z244,Z244⟩,⟨Z1098,(R (R Z5250 u39 39) u103 103),Z1098,Z1098⟩,⟨(R Z1762 u97 97),Z6096,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2719 113),Z7178,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z382,Z4753,Z382,Z382⟩,⟨(R Z1224 u20 20),Z5521,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u40 Z2045 40),(R (R Z6294 u16 16) u80 80),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2870,(R (R Z7421 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z545,(R (R Z4887 u62 62) u126 126),Z545,Z545⟩,⟨Z1380,(R (R Z5686 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u108 Z2290 108),Z6458,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7756,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5130 u39 39) u103 103),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u29 Z1555 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2555 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z286,Z3762,Z286,Z286⟩,⟨Z1137,(R (R Z5283 u62 62) u126 126),Z1137,Z1137⟩,⟨Z1822,Z6136,Z1822,Z1822⟩,⟨(R Z2781 u126 126),Z7256,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z459,Z4799,Z459,Z459⟩,⟨Z1242,(R (R Z5559 u39 39) u103 103),Z1242,Z1242⟩,⟨(R u109 Z2128 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z565,(R (R Z4958 u39 39) u103 103),Z565,Z565⟩,⟨Z1414,(R (R Z5726 u39 39) u103 103),Z1414,Z1414⟩,⟨(R u109 Z2322 109),Z6512,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3550,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1019 84),(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u93 Z1593 93),Z6018,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),Z6887,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z305,Z3825,Z305,Z305⟩,⟨Z1165,(R (R Z5429 u62 62) u126 126),Z1165,Z1165⟩,⟨Z1860,Z6186,Z1860,Z1860⟩,⟨Z2822,(R (R Z7301 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z496,Z4822,Z496,Z496⟩,⟨(R u93 Z1299 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2180,Z6360,Z2180,Z2180⟩,⟨(R Z2997 u126 126),(R (R Z7485 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z5010 u62 62) u126 126),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u84 Z1450 84),(R (R Z5762 u39 39) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2362 109),Z6564,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),Z5061,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5823 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2491 49),Z6680,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3620,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1039 84),Z5229,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1727,Z6064,Z1727,Z1727⟩,⟨(R u84 Z2664 84),Z7082,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z354,Z4733,Z354,Z354⟩,⟨Z1199,Z5474,Z1199,Z1199⟩,⟨Z1969,Z6252,Z1969,Z1969⟩,⟨Z2851,(R (R Z7398 u16 16) u80 80),Z2851,Z2851⟩⟩,⟨⟨Z522,Z4858,Z522,Z522⟩,⟨Z1355,(R (R Z5661 u62 62) u126 126),Z1355,Z1355⟩,⟨(R u108 Z2275 108),Z6432,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 Z3079 124),Z7678,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3455,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z920 84),Z5101,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1505 29),(R (R Z5864 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),Z6769,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z264,Z3708,Z264,Z264⟩,⟨Z1111,Z5257,Z1111,Z1111⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z6110 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2750,(R (R Z7191 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4757,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1229,Z5528,Z1229,Z1229⟩,⟨(R u40 Z2049 40),(R (R Z6301 u16 16) u80 80),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z2877,(R (R Z7425 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z551,(R (R Z4903 u62 62) u126 126),Z551,Z551⟩,⟨Z1394,(R (R Z5696 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u45 Z2301 45),Z6476,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7836,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z967 84),Z5141,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u29 Z1565 29),Z5982,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2574,Z6828,Z2574,Z2574⟩⟩,⟨⟨Z290,Z3774,Z290,Z290⟩,⟨Z1143,(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126),Z1143,Z1143⟩,⟨(R u40 Z1830 40),Z6156,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2785 u126 126),Z7262,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z471,Z4804,Z471,Z471⟩,⟨(R u84 Z1246 84),(R (R Z5565 u39 39) u103 103),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R Z2157 u44 44),(R (R Z6340 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2934 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z579,(R (R Z4977 u62 62) u126 126),Z579,Z579⟩,⟨(R (R Z1437 u20 20) u60 60),Z5734,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2326 109),Z6524,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3264⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3575,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1023 84),(R (R Z5176 u62 62) u126 126),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1624,Z6028,Z1624,Z1624⟩,⟨(R u113 Z2613 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z321,Z3848,Z321,Z321⟩,⟨Z1172,Z5436,Z1172,Z1172⟩,⟨(R u45 Z1880 45),Z6198,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2835,(R (R Z7306 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z501,Z4827,Z501,Z501⟩,⟨Z1310,Z5610,Z1310,Z1310⟩,⟨Z2209,Z6378,Z2209,Z2209⟩,⟨(R Z3021 u60 60),Z7501,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5023,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5784 u62 62) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2385 45),Z6584,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3382,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z771 u80 80),Z5069,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5828 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2499 49),Z6704,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z189,Z3641,Z189,Z189⟩,⟨(R u29 Z1044 29),Z5235,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1749,Z6080,Z1749,Z1749⟩,⟨(R u124 Z2671 124),Z7089,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u40 Z360 40),Z4739,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1204,(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126),Z1204,Z1204⟩,⟨(R Z1973 u104 104),Z6260,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2855,(R (R Z7402 u16 16) u80 80),Z2855,Z2855⟩⟩,⟨⟨Z533,Z4867,Z533,Z533⟩,⟨Z1359,(R (R Z5670 u62 62) u126 126),Z1359,Z1359⟩,⟨(R u108 Z2281 108),Z6440,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 Z3085 124),Z7691,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z924 84),Z5114,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1528 93),Z5954,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2530 49),Z6777,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z275,Z3722,Z275,Z275⟩,⟨Z1117,Z5264,Z1117,Z1117⟩,⟨(R (R Z1812 u97 97) u103 103),Z6120,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R Z2760 u62 62),(R (R Z7201 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4764,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u84 Z1233 84),Z5535,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u40 (R Z2055 u39 39) 40),(R (R Z6306 u16 16) u80 80),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R Z2887 u104 104),(R (R Z7432 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z557,Z4924,Z557,Z557⟩,⟨Z1406,(R (R Z5707 u62 62) u126 126),Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z6484,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3216⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3527,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z971 84),(R (R Z5155 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u29 Z1569 29),Z5992,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2578 49),Z6843,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z294,Z3797,Z294,Z294⟩,⟨Z1147,Z5299,Z1147,Z1147⟩,⟨(R u108 Z1846 108),Z6170,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2796,Z7280,Z2796,Z2796⟩⟩,⟨⟨Z476,(R (R Z4811 u62 62) u126 126),Z476,Z476⟩,⟨(R u29 Z1255 29),(R (R Z5586 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2166 108),(R (R Z6344 u16 16) u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2970 u60 60),(R (R Z7459 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4989 u62 62) u126 126),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1442,(R (R Z5741 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u45 Z2331 45),Z6546,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3284⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3585,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1027 84),(R (R Z5188 u62 62) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1630 u16 16),Z6036,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2617 113),Z6987,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,Z3855,Z331,Z331⟩,⟨Z1178,(R (R Z5446 u39 39) u103 103),Z1178,Z1178⟩,⟨(R (R Z1920 u97 97) u103 103),Z6216,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2839 u103 103),Z7323,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z505,(R (R Z4836 u62 62) u126 126),Z505,Z505⟩,⟨Z1327,(R (R Z5628 u39 39) u103 103),Z1327,Z1327⟩,⟨(R u108 Z2219 108),Z6390,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3029 124),Z7517,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5032 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1458 124),(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2398 45),Z6592,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z696,(R (R Z5045 u62 62) u126 126),Z696,Z696⟩,⟨(R u29 Z1474 29),Z5806,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2421 109),Z6658,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3613,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1032 84),(R (R Z5214 u39 39) u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1654,Z6050,Z1654,Z1654⟩,⟨(R Z2651 u20 20),(R (R Z7053 u16 16) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z347,Z3875,Z347,Z347⟩,⟨Z1190,(R (R Z5456 u39 39) u103 103),Z1190,Z1190⟩,⟨(R u40 Z1937 40),(R (R Z6234 u16 16) u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2844,Z7356,Z2844,Z2844⟩⟩,⟨⟨Z510,Z4842,Z510,Z510⟩,⟨Z1344,(R (R Z5641 u62 62) u126 126),Z1344,Z1344⟩,⟨Z2233,Z6408,Z2233,Z2233⟩,⟨(R u124 Z3035 124),Z7556,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3422,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z883,Z5090,Z883,Z883⟩,⟨(R u93 Z1497 93),Z5839,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2511 113),Z6748,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1083 93),(R (R Z5245 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1759 u97 97),Z6090,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2693 49),Z7127,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u40 Z372 40),Z4744,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1216,(R (R Z5504 u62 62) u126 126),Z1216,Z1216⟩,⟨(R u40 Z2042 40),Z6284,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u40 Z2860 40),(R (R Z7409 u16 16) u80 80),(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨Z541,(R (R Z4879 u39 39) u103 103),Z541,Z541⟩,⟨Z1369,(R (R Z5681 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u108 Z2286 108),Z6452,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u124 Z3091 124),Z7738,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z929,Z5123,Z929,Z929⟩,⟨(R Z1552 u126 126),Z5964,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2552 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,Z3758,Z283,Z283⟩,⟨Z1133,Z5276,Z1133,Z1133⟩,⟨Z1818,Z6130,Z1818,Z1818⟩,⟨Z2773,Z7248,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4776 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1238 84),Z5552,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2116 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2892 u104 104),(R (R Z7442 u16 16) u80 80),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z562,Z4953,Z562,Z562⟩,⟨Z1411,Z5718,Z1411,Z1411⟩,⟨(R u109 Z2319 109),Z6496,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3545,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1016 84),(R (R Z5165 u39 39) u103 103),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u93 Z1590 93),Z6012,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),Z6873,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z299,Z3818,Z299,Z299⟩,⟨Z1158,(R (R Z5312 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1854,Z6180,Z1854,Z1854⟩,⟨Z2817,(R (R Z7293 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z491,Z4817,Z491,Z491⟩,⟨(R u93 Z1287 93),Z5599,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2177 108),Z6354,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z2987 124),(R (R Z7478 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z5000 u62 62) u126 126),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u84 Z1447 84),(R (R Z5752 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2357 109),Z6558,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z721 u80 80),Z5058,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z5819 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2467 108),Z6666,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z180,Z3617,Z180,Z180⟩,⟨(R u84 Z1036 84),Z5221,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1658 u80 80),Z6058,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u124 Z2659 124),(R (R Z7070 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z351 u103 103),Z3883,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1196,(R (R Z5465 u39 39) u103 103),Z1196,Z1196⟩,⟨Z1957,Z6244,Z1957,Z1957⟩,⟨(R u40 Z2848 40),Z7384,(R u40 Z2848 40),(R u40 Z2848 40)⟩⟩,⟨⟨Z517,Z4852,Z517,Z517⟩,⟨Z1351,(R (R Z5655 u39 39) u103 103),Z1351,Z1351⟩,⟨(R u108 Z2270 108),Z6416,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3043,Z7673,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3451,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z5094 u39 39) u103 103),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u29 Z1501 29),(R (R Z5852 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,Z6763,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3689,Z247,Z247⟩,⟨Z1102,Z5251,Z1102,Z1102⟩,⟨(R Z1763 u97 97),Z6102,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2720 113),Z7179,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z385,Z4754,Z385,Z385⟩,⟨(R Z1226 u20 20),Z5522,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u40 Z2046 40),(R (R Z6296 u16 16) u80 80),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2871,(R (R Z7422 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨Z546,Z4888,Z546,Z546⟩,⟨Z1381,Z5689,Z1381,Z1381⟩,⟨(R u45 Z2298 45),Z6460,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7784,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5136 u62 62) u126 126),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R u29 Z1556 29),Z5974,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2556 113),Z6809,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z287,Z3763,Z287,Z287⟩,⟨Z1139,(R (R Z5285 u39 39) u103 103),Z1139,Z1139⟩,⟨(R u40 Z1824 40),Z6146,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2782 u126 126),Z7259,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z463,Z4800,Z463,Z463⟩,⟨Z1243,(R (R Z5560 u39 39) u103 103),Z1243,Z1243⟩,⟨(R Z2133 u97 97),(R (R Z6332 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2927 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z567,Z4962,Z567,Z567⟩,⟨Z1416,(R (R Z5728 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2323 109),Z6516,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3260⟩⟩,⟨⟨⟨Z139,Z3559,Z139,Z139⟩,⟨(R u84 Z1020 84),(R (R Z5171 u39 39) u103 103),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u93 Z1594 93),Z6020,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2604 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z308,Z3830,Z308,Z308⟩,⟨Z1167,Z5432,Z1167,Z1167⟩,⟨(R u108 Z1864 108),Z6192,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2828,(R (R Z7302 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z497,(R (R Z4824 u62 62) u126 126),Z497,Z497⟩,⟨(R Z1304 u81 81),Z5607,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2182,Z6362,Z2182,Z2182⟩,⟨Z2999,(R (R Z7486 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z612 u80 80),Z5011,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1451,(R (R Z5764 u39 39) u103 103),Z1451,Z1451⟩,⟨(R u109 Z2364 109),Z6568,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3372,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),Z5062,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5824 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2492 49),Z6692,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z185,Z3632,Z185,Z185⟩,⟨(R u84 Z1040 84),Z5231,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1734 u33 33),Z6066,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u124 Z2665 124),Z7084,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z356,Z4734,Z356,Z356⟩,⟨Z1200,(R (R Z5479 u62 62) u126 126),Z1200,Z1200⟩,⟨Z1970,Z6254,Z1970,Z1970⟩,⟨(R u40 Z2852 40),(R (R Z7399 u16 16) u80 80),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z524,Z4859,Z524,Z524⟩,⟨Z1356,Z5662,Z1356,Z1356⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6434,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7681,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3456,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z921 84),Z5104,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1506 29),(R (R Z5868 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2526 49),Z6770,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,Z3710,Z267,Z267⟩,⟨Z1113,(R (R Z5260 u39 39) u103 103),Z1113,Z1113⟩,⟨(R Z1789 u33 33),(R (R Z6112 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R Z2755 u62 62),(R (R Z7193 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z402 u104 104),Z4758,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1230,(R (R Z5530 u62 62) u126 126),Z1230,Z1230⟩,⟨(R u40 Z2050 40),(R (R Z6302 u16 16) u80 80),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2879,(R (R Z7428 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z554,Z4909,Z554,Z554⟩,⟨Z1400,Z5697,Z1400,Z1400⟩,⟨(R u45 Z2306 45),Z6478,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7839,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3503,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z968 84),(R (R Z5146 u62 62) u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u29 Z1566 29),Z5986,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2575,Z6829,Z2575,Z2575⟩⟩,⟨⟨Z291,Z3793,Z291,Z291⟩,⟨Z1144,(R (R Z5291 u39 39) u103 103),Z1144,Z1144⟩,⟨(R u40 Z1831 40),Z6158,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2786 u126 126),Z7263,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z472,(R (R Z4805 u39 39) u103 103),Z472,Z472⟩,⟨Z1247,(R (R Z5570 u62 62) u126 126),Z1247,Z1247⟩,⟨(R Z2158 u44 44),(R (R Z6341 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2942,(R (R Z7455 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4979,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5736 u62 62) u126 126),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2328 109),Z6528,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3272⟩⟩,⟨⟨⟨Z163,Z3579,Z163,Z163⟩,⟨(R u84 Z1024 84),Z5179,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1627 u16 16),Z6030,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2614 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3849,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1173,Z5439,Z1173,Z1173⟩,⟨(R (R Z1894 u33 33) u39 39),Z6200,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R Z2836 u103 103),Z7308,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z502,(R (R Z4830 u39 39) u103 103),Z502,Z502⟩,⟨Z1321,Z5619,Z1321,Z1321⟩,⟨(R Z2211 u44 44),Z6382,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3023 u60 60),Z7512,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5025,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1455 124),(R (R Z5788 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2386 45),Z6586,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3385,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z772 u80 80),(R (R Z5071 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1493 93),(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6712,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z194,Z3642,Z194,Z194⟩,⟨(R u93 Z1070 93),Z5236,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1751,Z6082,Z1751,Z1751⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7091,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨(R u40 Z363 40),Z4740,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1205,(R (R Z5487 u39 39) u103 103),Z1205,Z1205⟩,⟨(R Z1974 u104 104),Z6270,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u40 Z2856 40),(R (R Z7405 u16 16) u80 80),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z535,(R (R Z4868 u39 39) u103 103),Z535,Z535⟩,⟨Z1360,(R (R Z5672 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6442,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7695,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3463,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z925 84),Z5115,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1529 93),Z5956,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2531 49),(R (R Z6781 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,Z3724,Z276,Z276⟩,⟨Z1119,(R (R Z5266 u62 62) u126 126),Z1119,Z1119⟩,⟨(R (R Z1813 u97 97) u103 103),Z6122,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2763,Z7218,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4766 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1234 84),Z5538,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2083,(R (R Z6308 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2888,(R (R Z7433 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z558,Z4928,Z558,Z558⟩,⟨Z1407,(R (R Z5709 u39 39) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z6486,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3232⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z972 84),(R (R Z5157 u39 39) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u93 Z1580 93),Z5994,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),Z6846,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z295,Z3799,Z295,Z295⟩,⟨Z1148,(R (R Z5301 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1847,Z6172,Z1847,Z1847⟩,⟨Z2802,Z7282,Z2802,Z2802⟩⟩,⟨⟨Z478,Z4812,Z478,Z478⟩,⟨(R u29 Z1261 29),Z5592,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2170,(R (R Z6346 u16 16) u80 80),Z2170,Z2170⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7460 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z593,Z4991,Z593,Z593⟩,⟨(R u124 Z1443 124),Z5742,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2333 45),Z6548,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3589,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1028 84),Z5189,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1631 u16 16),Z6038,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2626,Z7022,Z2626,Z2626⟩⟩,⟨⟨Z332,Z3857,Z332,Z332⟩,⟨Z1180,Z5447,Z1180,Z1180⟩,⟨Z1924,Z6218,Z1924,Z1924⟩,⟨Z2840,Z7333,Z2840,Z2840⟩⟩,⟨⟨Z506,Z4837,Z506,Z506⟩,⟨Z1330,(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126),Z1330,Z1330⟩,⟨(R u108 Z2223 108),Z6392,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3030 124),Z7522,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z671,(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126),Z671,Z671⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5795 u39 39) u103 103),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2409 109),Z6594,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3326⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32562 ok32562)
