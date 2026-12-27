import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s38987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443547861) (lf 8781442887394336833544) (lf 57349)) (node (lf 846763051944411276) (lf 109962102112272) (lf 8707836081472738623544) (lf 846763051944411276)) (node (lf 106115288703129) (lf 7896026202248525037592) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622493337) (lf 1130493675550572552) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 110511187370119) (lf 9445881521099733975230) (lf 9076473702282449567758) (lf 110511187370119)) (node (lf 15503646887) (lf 1008913530458210348) (lf 15503646887) (lf 15503646887)) (node (lf 35738222010417) (lf 8855355975473992138780) (lf 35738222010417) (lf 35738222010417)) (node (lf 141302345490641) (lf 1071941932995690510) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 26939175837705) (lf 3211559) (lf 9002983966861419020308) (lf 26939175837705)) (node (lf 8707709974640019669132) (lf 14362894422) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679563) (lf 7527172396562072010796) (lf 1679563) (lf 1679563)) (node (lf 1108016365787996326) (lf 936839992360697894) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 100615985504407) (lf 3359067) (lf 9445669804630327558180) (lf 100615985504407)) (node (lf 16308920467) (lf 900818886352863248) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 112162400469046) (lf 16309215443) (lf 16309215443)) (node (lf 9372026984762366017710) (lf 1130533263338471512) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 1597579) (lf 16577781975) (lf 8781623031379431981064) (lf 1597579)) (node (lf 2080612369) (lf 878297595049787416) (lf 9002983999846767853648) (lf 2080612369)) (node (lf 1548443) (lf 116558433779736) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 1062934733338279944) (lf 2056413) (lf 2056413))) (node (node (lf 1155085) (lf 141303419248833) (lf 9076590795872761413646) (lf 1155085)) (node (lf 15637815461) (lf 878307492533633076) (lf 15637815461) (lf 15637815461)) (node (lf 1728707) (lf 94568603549726) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1130533258775068692) (lf 1925349) (lf 1925349))) (node (node (lf 14161207443) (lf 3244337) (lf 7674638250666331865110) (lf 14161207443)) (node (lf 97318524477583) (lf 864774695634010128) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132620) (lf 100067235512366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145161) (lf 828759096714264624) (lf 16175145161) (lf 16175145161))) (node (node (lf 1253401) (lf 3195245) (lf 9076590809066900946982) (lf 1253401)) (node (lf 134702859460757) (lf 12885426192) (lf 134702859460757) (lf 134702859460757)) (node (lf 990910679573217428) (lf 8855392024062220468288) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 70926084153425) (lf 1071986464089030764) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 11074084997) (lf 17248985321) (lf 8707529812508821061644) (lf 11074084997)) (node (lf 6509764625) (lf 783715955829489692) (lf 9445777919608686968920) (lf 6509764625)) (node (lf 4362575901) (lf 6641602571436743295004) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 747682759690207244) (lf 6241820749) (lf 6241820749))) (node (node (lf 918820095354028164) (lf 3227913) (lf 9076842997451894620174) (lf 918820095354028164)) (node (lf 7181033515) (lf 13087719478) (lf 7181033515) (lf 7181033515)) (node (lf 1646665) (lf 105563719991326) (lf 1646665) (lf 1646665)) (node (lf 860261) (lf 1130522263792844822) (lf 860261) (lf 860261))) (node (node (lf 99516071190675) (lf 3522875) (lf 8560262110191096102934) (lf 99516071190675)) (node (lf 26941189365777) (lf 1080949679992307728) (lf 26941189365777) (lf 26941189365777)) (node (lf 1712209) (lf 7379517383576880857140) (lf 1712209) (lf 1712209)) (node (lf 132507057873101) (lf 1107982275759226928) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 48932092846101) (lf 3162487) (lf 7969822198936891752496) (lf 48932092846101)) (node (lf 93696104730988573316399126) (lf 1080987063388209168) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164759) (lf 131954818023496) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192074417) (lf 7969624018563054534664) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 9597689991) (lf 1040507) (lf 8707691942095406694412) (lf 9597689991)) (node (lf 11611185285) (lf 878307491057238046) (lf 11611185285) (lf 11611185285)) (node (lf 8523341879) (lf 98966515908636) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 1130537656284774412) (lf 17114603743) (lf 17114603743))) (node (node (lf 96217938911367) (lf 3391773) (lf 7674638249566820237332) (lf 96217938911367)) (node (lf 97318390292645) (lf 954873085252239432) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047028745) (lf 7822203208151649861676) (lf 7047028745) (lf 7047028745)) (node (lf 7449944167) (lf 972867689868099620) (lf 7449944167) (lf 7449944167))) (node (node (lf 7822230218758660702340) (lf 3293511) (lf 8560081973902582349860) (lf 7822230218758660702340)) (node (lf 132503030849709) (lf 810742494416699408) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027432137) (lf 112162266251316) (lf 14027432137) (lf 14027432137)) (node (lf 13503521126143666995246) (lf 1153022670079524920) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 972861642219094152) (lf 107212852977692) (lf 9076770958549554233392) (lf 972861642219094152)) (node (lf 35737953542169) (lf 86871619387416) (lf 35737953542169) (lf 35737953542169)) (node (lf 48933972287513) (lf 131956428636256) (lf 48933972287513) (lf 48933972287513)) (node (lf 9445818463007429755056) (lf 7969669054559328321544) (lf 9445818463007429755056) (lf 9445818463007429755056))))) (node (node (node (node (lf 9518673074317735018500) (lf 2023543) (lf 8560117987306438590472) (lf 9518673074317735018500)) (node (lf 8117414155484147122316) (lf 117660831105040) (lf 8707908139066776682552) (lf 8117414155484147122316)) (node (lf 12416622745) (lf 7822284261949826400280) (lf 12416622745) (lf 12416622745)) (node (lf 15101272265) (lf 1130500272620437512) (lf 15101272265) (lf 15101272265))) (node (node (lf 13490004101) (lf 70927023743073) (lf 7674584203072756809742) (lf 13490004101)) (node (lf 11879637157) (lf 13087637548) (lf 11879637157) (lf 11879637157)) (node (lf 8657575985) (lf 116558702215196) (lf 8657575985) (lf 8657575985)) (node (lf 141302345441489) (lf 738675560972320788) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 44533509398541) (lf 3326247) (lf 9445831925420820168724) (lf 44533509398541)) (node (lf 34637904994343) (lf 15033983072) (lf 34637904994343) (lf 34637904994343)) (node (lf 1679437) (lf 8265060173910305767468) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 1044926383417786406) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 118209782161559) (lf 3514795) (lf 9002983975657512042532) (lf 118209782161559)) (node (lf 29140480991253) (lf 12080021520) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 123157516910646) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 1130538760896692312) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1089541) (lf 140204310421687) (lf 8707908112678497615880) (lf 1089541)) (node (lf 4362330137) (lf 918841536568459288) (lf 9003056057440805912656) (lf 4362330137)) (node (lf 1564827) (lf 9371954879332323426328) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 1098963530357309448) (lf 2056415) (lf 2056415))) (node (node (lf 42334217707533) (lf 3195139) (lf 8707691943194918322190) (lf 42334217707533)) (node (lf 12416589961) (lf 1008905283517022260) (lf 12416589961) (lf 12416589961)) (node (lf 1459221260487196744) (lf 7084360459103108497438) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 1925351) (lf 1153006726691160084) (lf 1925351) (lf 1925351))) (node (node (lf 29139004465171) (lf 3408183) (lf 7674674279463350894614) (lf 29139004465171)) (node (lf 131403384971407) (lf 10200743952) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027415695) (lf 8855301942174068244526) (lf 14027415695) (lf 14027415695)) (node (lf 7315742795) (lf 972874286937866288) (lf 7315742795) (lf 7315742795))) (node (node (lf 48929945346069) (lf 3211631) (lf 7969930279830390702118) (lf 48929945346069)) (node (lf 9002857885867424759956) (lf 1008916274136809488) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854716052) (lf 8855446067257749012544) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 111225898279995991999184976) (lf 1108015261108060268) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 738671712145571973) (lf 16443580601) (lf 6125057699778824273932) (lf 738671712145571973)) (node (lf 303139) (lf 864780749122306076) (lf 9445795934007196483672) (lf 303139)) (node (lf 12953559221) (lf 7527046286976412385308) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 828739301008433164) (lf 15101304989) (lf 15101304989))) (node (node (lf 918828892453707908) (lf 3178765) (lf 7674521155976508391444) (lf 918828892453707908)) (node (lf 11745452171) (lf 954870336271843392) (lf 11745452171) (lf 11745452171)) (node (lf 598025) (lf 112160789856286) (lf 598025) (lf 598025)) (node (lf 7315693605) (lf 1130533258909286422) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321931657349) (lf 3473729) (lf 9076843001849941131286) (lf 86321931657349)) (node (lf 62125695688721) (lf 783713199668314128) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192781) (lf 7527136372163099492404) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057823917) (lf 936849882931986459) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 48932092846089) (lf 3342711) (lf 9076626843361478115376) (lf 48932092846089)) (node (lf 135801968418967) (lf 5829873772398985314328) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108004270019068054) (lf 117661435084876) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141303419347177) (lf 7969633025762309292040) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 11208351879) (lf 2089087) (lf 8781587004781436207116) (lf 11208351879)) (node (lf 15369281669) (lf 1008913529518686238) (lf 15369281669) (lf 15369281669)) (node (lf 12953575607) (lf 9371765730346996776988) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 1153059502712422412) (lf 14967038111) (lf 14967038111))) (node (node (lf 783713206178758790) (lf 3408159) (lf 9076590799171296296980) (lf 783713206178758790)) (node (lf 97318390243469) (lf 1080973872671359048) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333745161) (lf 7379508371979579588652) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986864231) (lf 1062939682415673380) (lf 7986864231) (lf 7986864231))) (node (node (lf 47830433718291) (lf 3391821) (lf 9076590807967389319204) (lf 47830433718291)) (node (lf 12953460909) (lf 918828887084204048) (lf 12953460909) (lf 12953460909)) (node (lf 16174948553) (lf 123157382692916) (lf 16174948553) (lf 16174948553)) (node (lf 16175194343) (lf 1130531063778312272) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 107212852920336) (lf 9076861030542101807152) (lf 1269787)) (node (lf 1405158271937314840) (lf 8264916047727113371672) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12691792317210304249880) (lf 129752774959212) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443662515) (lf 9076473698983914684424) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 1335429) (lf 69826975031351) (lf 9445561702846107680776) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 131954482479120) (lf 9076861034940148318264) (lf 86441664369572064459407374)) (node (lf 1515673) (lf 9371810764144247308312) (lf 1515673) (lf 1515673)) (node (lf 778333) (lf 936833943771676680) (lf 778333) (lf 778333))) (node (node (lf 1006739467) (lf 17249067249) (lf 6494001589552452780046) (lf 1006739467)) (node (lf 12416589991) (lf 900815593925050414) (lf 12416589991) (lf 12416589991)) (node (lf 141300197695665) (lf 8855446047466539712540) (lf 141300197695665) (lf 141300197695665)) (node (lf 1153045214564942032) (lf 792718756500865044) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5436219409) (lf 3506477) (lf 7969732112650693017622) (lf 5436219409)) (node (lf 25841409253391) (lf 17046986878) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 123156845821996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145191) (lf 1071947981182058534) (lf 16175145191) (lf 16175145191))) (node (node (lf 118208171532423) (lf 3342691) (lf 9076843009546522525732) (lf 118208171532423)) (node (lf 64324987297813) (lf 954863182198259728) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 8265042170506912530496) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926084202577) (lf 1130533264412213352) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 73733) (lf 16577896665) (lf 9003074032256896827400) (lf 73733)) (node (lf 6510092319) (lf 1008913529116033048) (lf 9003074071839315427408) (lf 6510092319)) (node (lf 2056371) (lf 7084261378811794538524) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 1153006725885853704) (lf 1728667) (lf 1728667))) (node (node (lf 95118293049483) (lf 3293443) (lf 8707800029585975410702) (lf 95118293049483)) (node (lf 828759099600830600) (lf 878307492667850806) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1459221260487196676) (lf 8264961087021922041886) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1990891) (lf 747682760361295894) (lf 1990891) (lf 1990891))) (node (node (lf 46732801155093) (lf 3211577) (lf 8781478923887937257494) (lf 46732801155093)) (node (lf 7010555477762724118670) (lf 783712100156669968) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040681615) (lf 8855392014166615818286) (lf 16040681615) (lf 16040681615)) (node (lf 16040943819) (lf 1062946276330831899) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759301641) (lf 3342703) (lf 8560262118987189125158) (lf 31337759301641)) (node (lf 1499191) (lf 1008918473160097808) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 139650862661696) (lf 65426915254295) (lf 65426915254295)) (node (lf 111225898279995991730552880) (lf 1153059509289091182) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 2617319431) (lf 17248755897) (lf 8560027917512914272268) (lf 2617319431)) (node (lf 1400995) (lf 954870333855924252) (lf 9445831962804215513176) (lf 1400995)) (node (lf 12685058205) (lf 7084333436405832597532) (lf 12685058205) (lf 12685058205)) (node (lf 6510338135) (lf 1130522263121756172) (lf 6510338135) (lf 6510338135))) (node (node (lf 25840603750407) (lf 3375377) (lf 6125057704176870785044) (lf 25840603750407)) (node (lf 59926403964965) (lf 1080969474624847936) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047159881) (lf 117658348077086) (lf 7047159881) (lf 7047159881)) (node (lf 15906709733) (lf 1130538756467507222) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235077) (lf 3195205) (lf 6494001601647080685604) (lf 117108257235077)) (node (lf 62126769446929) (lf 918821190502694928) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750363153) (lf 105565196386356) (lf 53331750363153) (lf 53331750363153)) (node (lf 1080994218402152620) (lf 1130531062167699512) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 101715094462601) (lf 3416479) (lf 8707800048277673082928) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 7379400274593406222360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 139651667968076) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507057660081) (lf 6789068426640514777096) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 40133852274697) (lf 115457138711704186634616894) (lf 9076842996352382992396) (lf 40133852274697)) (node (lf 1368103) (lf 1144021518340046878) (lf 1368103) (lf 1368103)) (node (lf 12819292335) (lf 8265006121918684200988) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 1130494775464869902) (lf 1843297) (lf 1843297))) (node (node (lf 44531361898509) (lf 3244321) (lf 8560117993903508357140) (lf 44531361898509)) (node (lf 130304007577741) (lf 954875284275494988) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107668906121) (lf 7084369473998944649260) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798631) (lf 1130537657895387172) (lf 7986798631) (lf 7986798631))) (node (node (lf 47832447049751) (lf 3244369) (lf 8560118002699601379364) (lf 47832447049751)) (node (lf 1080969475564880044) (lf 819750793317302288) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132506252353741) (lf 7527136373262611120182) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194287) (lf 1098992668690514000) (lf 16175194287) (lf 16175194287))) (node (node (lf 1302683) (lf 107213926793232) (lf 9445840948013237714992) (lf 1302683)) (node (lf 12416639157) (lf 8855220865286147522584) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509769) (lf 1130480481410842632) (lf 123709622509769) (lf 123709622509769)) (node (lf 9224480056519836713138) (lf 7969732104954111623176) (lf 9224480056519836713138) (lf 9224480056519836713138))))) (node (node (node (node (lf 1335431) (lf 16577880247) (lf 9076734907762302648328) (lf 1335431)) (node (lf 999903581552459926) (lf 878287699444989976) (lf 9445840952411284226104) (lf 999903581552459926)) (node (lf 94905178124558540946620442) (lf 8265042148516679974936) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 972852294557827080) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13624254603) (lf 141304358772929) (lf 7969786151448175050766) (lf 13624254603)) (node (lf 15637880999) (lf 1008901984982138926) (lf 15637880999) (lf 15637880999)) (node (lf 1153027620231151792) (lf 9372026939125384740892) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 942181) (lf 1130522263658627092) (lf 942181) (lf 942181))) (node (node (lf 10134659219) (lf 3457327) (lf 6494001593950499291158) (lf 10134659219)) (node (lf 91277957943850287122169894) (lf 774702701744422928) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 98967723868206) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241481) (lf 1130538757541249062) (lf 15638241481) (lf 15638241481))) (node (node (lf 7896026205551489900690) (lf 3260777) (lf 7674638259462424887334) (lf 7896026205551489900690)) (node (lf 134702859493557) (lf 918839882200645648) (lf 134702859493557) (lf 134702859493557)) (node (lf 134704470319253) (lf 8265060184905422045248) (lf 134704470319253) (lf 134704470319253)) (node (lf 62129722695761) (lf 1130537662458789992) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 172037) (lf 17249001657) (lf 8707502790911056789516) (lf 172037)) (node (lf 4362313745) (lf 1144021517937393688) (lf 8707908156658962727000) (lf 4362313745)) (node (lf 9224227824150015983770) (lf 8855148809891132719132) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 1130484879725854732) (lf 1810525) (lf 1810525))) (node (node (lf 112710479093893) (lf 3482023) (lf 8560262105793049591822) (lf 112710479093893)) (node (lf 1044936280432230536) (lf 1008906383028650038) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 179226167279622) (lf 7822284265248361283614) (lf 179226167279622) (lf 179226167279622)) (node (lf 1990819) (lf 828747553654112278) (lf 1990819) (lf 1990819))) (node (node (lf 83418980840616371656237074) (lf 3359035) (lf 8560226081394077073430) (lf 83418980840616371656237074)) (node (lf 8781505959783715618958) (lf 900805692213133328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130855844003982) (lf 123156980039726) (lf 130855844003982) (lf 130855844003982)) (node (lf 62129722466349) (lf 1071953478740197424) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3825410069) (lf 3482023) (lf 9445705834526858215462) (lf 3825410069)) (node (lf 65424767508503) (lf 14227767312) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415315) (lf 116561655005256) (lf 135804250415315) (lf 135804250415315)) (node (lf 132507192107217) (lf 1153059509825962102) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 122887) (lf 1108019664322756792) (lf 8707655913298387664908) (lf 122887)) (node (lf 10773132750418740527108) (lf 13087506460) (lf 9076897092324469669996) (lf 10773132750418740527108)) (node (lf 4362592303) (lf 95667980976156) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 1130533258238197772) (lf 6376054815) (lf 6376054815))) (node (node (lf 9961448981879765196806) (lf 3277079) (lf 7969732111551181389844) (lf 9961448981879765196806)) (node (lf 59926403915789) (lf 1144021520621748288) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047094345) (lf 131951999451166) (lf 7047094345) (lf 7047094345)) (node (lf 15906676901) (lf 792723704772952100) (lf 15906676901) (lf 15906676901))) (node (node (lf 117110136348821) (lf 3162439) (lf 8560036937906308562980) (lf 117110136348821)) (node (lf 11216124835161333678096) (lf 1080950779503951888) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396644407632368042000) (lf 7896107282434980642868) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1080994217999302828) (lf 1130537659237564472) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 119307280490633) (lf 3441023) (lf 8560262124484747264048) (lf 119307280490633)) (node (lf 1515577) (lf 7084261376612771282968) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 139652204838996) (lf 53332287348761) (lf 53332287348761)) (node (lf 9445818464107210014928) (lf 8707529810309797806088) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 9740205143286557491204) (lf 141304358887647) (lf 6051207674188580175886) (lf 9740205143286557491204)) (node (lf 12282355879) (lf 878307491996762156) (lf 12282355879) (lf 12282355879)) (node (lf 17114325167) (lf 7527172387765978988572) (lf 17114325167) (lf 17114325167)) (node (lf 8657838161) (lf 1044920335231418382) (lf 8657838161) (lf 8657838161))) (node (node (lf 3288473615) (lf 3260709) (lf 8560226080294565445652) (lf 3288473615)) (node (lf 6936768500368374268044) (lf 963886881576763476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127557845983368) (lf 7527136367765052981292) (lf 127557845983368) (lf 127557845983368)) (node (lf 15638257831) (lf 792724804284579878) (lf 15638257831) (lf 15638257831))) (node (node (lf 87421443301523) (lf 3211609) (lf 8707800041680603316260) (lf 87421443301523)) (node (lf 12148170899) (lf 963865983540641808) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 7896107283534492270646) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 1153059507275825232) (lf 17114718439) (lf 17114718439))) (node (node (lf 1946329101) (lf 100066497314832) (lf 9002947957855609290808) (lf 1946329101)) (node (lf 12416639129) (lf 7379508360984463310872) (lf 12416639129) (lf 12416639129)) (node (lf 119311441666201) (lf 1130484879457419272) (lf 119311441666201) (lf 119311441666201)) (node (lf 13724904574675183108148) (lf 7674638242969750470664) (lf 13724904574675183108148) (lf 13724904574675183108148)))))) (node (node (node (node (node (lf 155653) (lf 16443547829) (lf 9445525674049088651272) (lf 155653)) (node (lf 990878240020267148) (lf 109964249595920) (lf 8781623057767711047736) (lf 990878240020267148)) (node (lf 12953526453) (lf 8855256894083166552088) (lf 12953526453) (lf 12953526453)) (node (lf 14564368585) (lf 747682759421771784) (lf 14564368585) (lf 14564368585))) (node (node (lf 13490004103) (lf 9445881521099197104318) (lf 6125057700878335901710) (lf 13490004103)) (node (lf 100617059360903) (lf 1080958479508570156) (lf 100617059360903) (lf 100617059360903)) (node (lf 4362543153) (lf 112160655638556) (lf 4362543153) (lf 4362543153)) (node (lf 123709890961617) (lf 1130534357884059662) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 44531361882121) (lf 3227943) (lf 9076843000750429503508) (lf 44531361882121)) (node (lf 8707709976289488437388) (lf 1080987066810892384) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 8855337969871575646252) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 1130517866820010022) (lf 1908841) (lf 1908841))) (node (node (lf 118208171548823) (lf 3318163) (lf 8560262117887677497380) (lf 118208171548823)) (node (lf 8929043885775664726162) (lf 918833285130780688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 116560447045686) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 1071975468972752984) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1335443) (lf 16577781943) (lf 9002983960264349253640) (lf 1335443)) (node (lf 4362330141) (lf 864780748853870616) (lf 9076770976141740277840) (lf 4362330141)) (node (lf 2056381) (lf 117657945423896) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 1130533257969762312) (lf 1810587) (lf 1810587))) (node (node (lf 24740957888523) (lf 1157564758318907584) (lf 9445525677347623534606) (lf 24740957888523)) (node (lf 12416491657) (lf 900818892459933748) (lf 12416491657) (lf 12416491657)) (node (lf 5704884297) (lf 7084333437505344225310) (lf 5704884297) (lf 5704884297)) (node (lf 1990885) (lf 1071941933398343700) (lf 1990885) (lf 1990885))) (node (node (lf 14161436819) (lf 3309873) (lf 7969786155846221561878) (lf 14161436819)) (node (lf 131403519221927) (lf 900803493189845008) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472097464460) (lf 7379562416274619760686) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1908937) (lf 1130504673351368752) (lf 1908937) (lf 1908937))) (node (node (lf 1677910037) (lf 3244397) (lf 9445525690541763067942) (lf 1677910037)) (node (lf 134702322458773) (lf 1144019866924613648) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 116561118134336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 70926084153393) (lf 1130534364192292972) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 10000375941) (lf 17248985305) (lf 6493929530858903093260) (lf 10000375941)) (node (lf 6510092313) (lf 878297595318222876) (lf 8781713147352444665944) (lf 6510092313)) (node (lf 4094074925) (lf 6715389547731715719196) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 1130494775330652172) (lf 6241820701) (lf 6241820701))) (node (node (lf 918828891447050372) (lf 3260681) (lf 9076861011850404134926) (lf 918828891447050372)) (node (lf 11745468587) (lf 900825489529700416) (lf 11745468587) (lf 11745468587)) (node (lf 663625) (lf 9371810767442782191646) (lf 663625) (lf 663625)) (node (lf 7047258149) (lf 1044920335768289302) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108257235091) (lf 3350935) (lf 8707836062781040951318) (lf 117108257235091)) (node (lf 62125695688749) (lf 10469212176) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395977) (lf 7896026217641687826484) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057873069) (lf 1130538758212337712) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3825410057) (lf 3252619) (lf 8560118009296671146032) (lf 3825410057)) (node (lf 101717107859607) (lf 15033171984) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568621101266) (lf 9372026963314640552008) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 141303419363537) (lf 8707493781512778776584) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 10134560903) (lf 2089211) (lf 7969930265536739541004) (lf 10134560903)) (node (lf 15369347237) (lf 918841536971112478) (lf 15369347237) (lf 15369347237)) (node (lf 4228243487) (lf 7084369465202851627036) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 1107970729880502284) (lf 15101321375) (lf 15101321375))) (node (node (lf 10671480967) (lf 3473693) (lf 7969786154746709934100) (lf 10671480967)) (node (lf 97318390292621) (lf 963880284506996808) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333810761) (lf 8264925065921484406828) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986815079) (lf 1130522264732368932) (lf 7986815079) (lf 7986815079))) (node (node (lf 7822230220957683957892) (lf 3342663) (lf 8707655926492527198244) (lf 7822230220957683957892)) (node (lf 12953460911) (lf 819749693805658128) (lf 12953460911) (lf 12953460911)) (node (lf 15101206733) (lf 116560312827956) (lf 15101206733) (lf 15101206733)) (node (lf 13503584176538450182190) (lf 1153059505665212472) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 972878684850667668) (lf 89620398407696) (lf 9445705840024416354352) (lf 972878684850667668)) (node (lf 1405158271937331252) (lf 6715389545532692463640) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 103971162662587912732344344) (lf 139653010145376) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7986913395) (lf 8559964864919107715080) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1106053) (lf 69826975260759) (lf 8707691939896383438856) (lf 1106053)) (node (lf 1302559) (lf 123156241842192) (lf 9076843020541638803512) (lf 1302559)) (node (lf 12953526425) (lf 8265006119719660945432) (lf 12953526425) (lf 12953526425)) (node (lf 123709622395033) (lf 828737101985177608) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 13490135177) (lf 70927023743041) (lf 7969732108252646506510) (lf 13490135177)) (node (lf 12416508069) (lf 878301994572759086) (lf 12416508069) (lf 12416508069)) (node (lf 96718788228421268288241712) (lf 9371900838335818137628) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9445746397716005191888) (lf 1130493676355878932) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 3288473609) (lf 3375405) (lf 6125057705276382412822) (lf 3288473609)) (node (lf 26941189316623) (lf 1144037463741677664) (lf 26941189316623) (lf 26941189316623)) (node (lf 7315529805) (lf 112161729380396) (lf 7315529805) (lf 7315529805)) (node (lf 1621353597059760200) (lf 1130531060959739942) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615985488019) (lf 3162467) (lf 9076770951952484466724) (lf 100615985488019)) (node (lf 31339638464533) (lf 864791188308672528) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433491) (lf 131953610063926) (lf 7852433491) (lf 7852433491)) (node (lf 70926084202601) (lf 1153040262265569368) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 872488965) (lf 9372058511608756486326) (lf 9076842994153359736840) (lf 872488965)) (node (lf 6509813785) (lf 954852741401444376) (lf 9076843033735778336848) (lf 6509813785)) (node (lf 2056383) (lf 131951596797976) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 1130537656016338952) (lf 1826971) (lf 1826971))) (node (node (lf 42334217805837) (lf 3219847) (lf 9445561706144642564110) (lf 42334217805837)) (node (lf 15637881009) (lf 1008913530995081268) (lf 15637881009) (lf 15637881009)) (node (lf 1459212463857270788) (lf 8264952079822667284510) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1990887) (lf 1153059503249293332) (lf 1990887) (lf 1990887))) (node (node (lf 46731190509587) (lf 3424567) (lf 7969822184643240591382) (lf 46731190509587)) (node (lf 105015105872015) (lf 1143997876691730448) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040845521) (lf 105564793733166) (lf 16040845521) (lf 16040845521)) (node (lf 7449960523) (lf 1130522265537675312) (lf 7449960523) (lf 7449960523))) (node (node (lf 1677910025) (lf 3244399) (lf 8560226090190170095654) (lf 1677910025)) (node (lf 9002839869819446395028) (lf 1080973869248479248) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 123158187999296) (lf 1761367) (lf 1761367)) (node (lf 111225898279995991999184944) (lf 1130538762238869612) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 1105927) (lf 16443449529) (lf 6493992581253686394892) (lf 1105927)) (node (lf 319523) (lf 878307490923020316) (lf 9076870059731589120088) (lf 319523)) (node (lf 12953559213) (lf 8855211860285916020764) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 828747552983023628) (lf 14832804045) (lf 14832804045))) (node (node (lf 1171471) (lf 3244301) (lf 7969669061156398088212) (lf 1171471)) (node (lf 15772016811) (lf 963877535526600768) (lf 15772016811) (lf 15772016811)) (node (lf 5973352521) (lf 8855392005370522796062) (lf 5973352521) (lf 5973352521)) (node (lf 958565) (lf 1130534358420930582) (lf 958565) (lf 958565))) (node (node (lf 99516339658901) (lf 3522881) (lf 9445777883324803252246) (lf 99516339658901)) (node (lf 35737416605713) (lf 819741997224149008) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395921) (lf 7822284277342989189172) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057627309) (lf 936849887965347896) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 84122774184073) (lf 3449251) (lf 9445561724836340236336) (lf 84122774184073)) (node (lf 135801968320663) (lf 6346382606463792283672) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568621101206) (lf 8855446073854818779212) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 132507057856721) (lf 8707502788712033533960) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 11208417415) (lf 70927023792239) (lf 8560262104693537964044) (lf 11208417415)) (node (lf 99517413499013) (lf 1080971123556745246) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 7379562406379015110684) (lf 12953575599) (lf 12953575599)) (node (lf 2089183) (lf 698140415144149006) (lf 2089183) (lf 2089183))) (node (node (lf 9346855575561) (lf 3440927) (lf 9445525680646158417940) (lf 9346855575561)) (node (lf 130304007577765) (lf 1080973874818842696) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668971721) (lf 7527082324569524437036) (lf 128107668971721) (lf 128107668971721)) (node (lf 909415) (lf 1130533259848810532) (lf 909415) (lf 909415))) (node (node (lf 30238650343447) (lf 3490125) (lf 9445525689442251440164) (lf 30238650343447)) (node (lf 16174686381) (lf 1080958476085461008) (lf 16174686381) (lf 16174686381)) (node (lf 16175079633) (lf 131953475846196) (lf 16175079633) (lf 16175079633)) (node (lf 132507192058031) (lf 1062963871671484496) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 237595) (lf 89620801110032) (lf 9445795912016963928112) (lf 237595)) (node (lf 106115288719541) (lf 8855211858086892765208) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509781) (lf 138004682096667) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880275) (lf 9445408580458776805384) (lf 16577880275) (lf 16577880275))))) (node (node (node (node (lf 1597573) (lf 13798700558169410289718) (lf 7969930263337716285448) (lf 1597573)) (node (lf 105014031999119) (lf 1335312) (lf 9445795916415010439224) (lf 105014031999119)) (node (lf 516157) (lf 7527172385566955733016) (lf 516157) (lf 516157)) (node (lf 1007709) (lf 1130517864806744072) (lf 1007709) (lf 1007709))) (node (node (lf 5033271307) (lf 17249067233) (lf 7674593210272011567118) (lf 5033271307)) (node (lf 11879637129) (lf 900827139535339566) (lf 11879637129) (lf 11879637129)) (node (lf 869299194305118384) (lf 123155772080156) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1153045214564909264) (lf 1130500273425743892) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 82209907429028706310520840) (lf 3359023) (lf 8560027923010472411158) (lf 82209907429028706310520840)) (node (lf 61026049810471) (lf 17047249022) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724082829) (lf 131952938975276) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404873) (lf 1130534359494672422) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118209782210711) (lf 3178857) (lf 9445777891021384646692) (lf 118209782210711)) (node (lf 93091568025198314593337364) (lf 963870381587218448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852499029) (lf 109964048269376) (lf 7852499029) (lf 7852499029)) (node (lf 70926084202545) (lf 1071984265065775208) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 2483134469) (lf 16577896633) (lf 9076861008551869251592) (lf 2483134469)) (node (lf 1946361873) (lf 1080971123154092056) (lf 9076861048134287851600) (lf 1946361873)) (node (lf 1400987) (lf 7526983236581629083676) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1153059502443986952) (lf 2056395) (lf 2056395))) (node (node (lf 112710479093899) (lf 3318163) (lf 8781587005880947834894) (lf 112710479093899)) (node (lf 1044936280432230564) (lf 900819991971561526) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 6912925769) (lf 8855256897381701435422) (lf 6912925769) (lf 6912925769)) (node (lf 1925315) (lf 1130494776001740822) (lf 1925315) (lf 1925315))) (node (node (lf 29139004465157) (lf 3277113) (lf 9076626829067826954262) (lf 29139004465157)) (node (lf 8781505959783715651750) (lf 810733698323546128) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845455) (lf 116559910174766) (lf 16040845455) (lf 16040845455)) (node (lf 16040943787) (lf 1062946279485440048) (lf 16040943787) (lf 16040943787))) (node (node (lf 48929945346057) (lf 3375473) (lf 8707836071577133973542) (lf 48929945346057)) (node (lf 31339772796967) (lf 1080976068271767568) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986733143) (lf 8855355999663247949896) (lf 7986733143) (lf 7986733143)) (node (lf 111225898279994892218925104) (lf 1130538762775740532) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 73735) (lf 15638143161) (lf 7674593209172499939340) (lf 73735)) (node (lf 1466531) (lf 1008895937198424092) (lf 9076861061328427384936) (lf 1466531)) (node (lf 12684992669) (lf 7822203199355556839452) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 1044920335097200652) (lf 8523620447) (lf 8523620447))) (node (node (lf 81604190059559036492267526) (lf 3457297) (lf 6493992585651732906004) (lf 81604190059559036492267526)) (node (lf 26941055082509) (lf 1080971125838446656) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286921) (lf 8855446048566051340318) (lf 5973286921) (lf 5973286921)) (node (lf 16443580645) (lf 1153059503383511062) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136316053) (lf 3227973) (lf 6789149506826970382372) (lf 117110136316053)) (node (lf 11215908654132681342992) (lf 954849988058529808) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843385361) (lf 9371810779537410097204) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855504637150434525356) (lf 1062950677531951160) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 119307280507017) (lf 3359103) (lf 8781587024572645507120) (lf 119307280507017)) (node (lf 9076626847213796245654) (lf 8264843990133075312664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 117661971955796) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419314385) (lf 7674512142180183867400) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 9739988966106397196292) (lf 115457138711704186097745982) (lf 9076861010750892507148) (lf 9739988966106397196292)) (node (lf 10847144912193109418018) (lf 783720904101576748) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12819292319) (lf 8855301932278463594524) (lf 12819292319) (lf 12819292319)) (node (lf 70925010280529) (lf 792718756098211854) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 1140973577) (lf 3178789) (lf 8707691946493453205524) (lf 1140973577)) (node (lf 103915460010125) (lf 1008918479804039244) (lf 103915460010125) (lf 103915460010125)) (node (lf 127557846040777) (lf 7379517379178834346028) (lf 127557846040777) (lf 127557846040777)) (node (lf 843815) (lf 1130538757407031332) (lf 843815) (lf 843815))) (node (node (lf 84023517438318590189256710) (lf 3424599) (lf 9445561718239270469668) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 864786790262095888) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 7822284278442500816950) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 1130537660848177232) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269907) (lf 95668450738192) (lf 7969930289725995352120) (lf 1269907)) (node (lf 12953526455) (lf 95667712540696) (lf 12953526455) (lf 12953526455)) (node (lf 15101272279) (lf 698136016694919176) (lf 15101272279) (lf 15101272279)) (node (lf 2007157) (lf 8707601867903835865096) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1597575) (lf 17114783975) (lf 9445669789237164769288) (lf 1597575)) (node (lf 999903581552459918) (lf 734173610880778264) (lf 8560262142076933308496) (lf 999903581552459918)) (node (lf 1564861) (lf 8855337958876459368472) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 1130522262853320712) (lf 1827037) (lf 1827037))) (node (node (lf 11476787339) (lf 17248952545) (lf 8560081961807954444302) (lf 11476787339)) (node (lf 15637733513) (lf 1080971124630487086) (lf 15637733513) (lf 15637733513)) (node (lf 1153027620231119024) (lf 139648446742556) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942187) (lf 1044920335634071572) (lf 942187) (lf 942187))) (node (node (lf 12013707411) (lf 3506479) (lf 7674593214670058078230) (lf 12013707411)) (node (lf 91277957880799342247591950) (lf 783709901133381648) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062970472298815690) (lf 7896026214343152943150) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1908965) (lf 1153059504457252902) (lf 1908965) (lf 1908965))) (node (node (lf 7896026202252887867526) (lf 3309929) (lf 7969786164642314584102) (lf 7896026202252887867526)) (node (lf 101716973625493) (lf 954868679756480528) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510599237781) (lf 112163071557696) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129722695729) (lf 1108013062084804712) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 303109) (lf 16577798361) (lf 5534689831825006821388) (lf 303109)) (node (lf 6509797393) (lf 734173611149213724) (lf 8781695132953935151192) (lf 6509797393)) (node (lf 1548349) (lf 86871887822876) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 698140415009931276) (lf 6510321749) (lf 6510321749))) (node (node (lf 112711552835717) (lf 3547567) (lf 8707836058382994440206) (lf 112711552835717)) (node (lf 1044936280432214152) (lf 1008913531129298998) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 179227241021446) (lf 7896071241543333707806) (lf 179227241021446) (lf 179227241021446)) (node (lf 8929278100447367282850) (lf 1130504671606538262) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 83418980840614172431630340) (lf 3391803) (lf 8707800033984021921814) (lf 83418980840614172431630340)) (node (lf 8781505959233624260750) (lf 918820090991050768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159822) (lf 131953073193006) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13429734148749317144620) (lf 1130534360165761072) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5972893717) (lf 3195253) (lf 9076843010646034153510) (lf 5972893717)) (node (lf 65424633258023) (lf 1008923970718318608) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 8265105225299742343240) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107185) (lf 6493884492663606050824) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 2617434119) (lf 1153056760108089528) (lf 8781442889593360089100) (lf 2617434119)) (node (lf 10773348923200854310916) (lf 878296495940796446) (lf 9445840980998586548332) (lf 10773348923200854310916)) (node (lf 8523358271) (lf 7084360458003596869660) (lf 8523358271) (lf 8523358271)) (node (lf 8523603999) (lf 1071941932861472780) (lf 8523603999) (lf 8523603999))) (node (node (lf 96217938911371) (lf 3293463) (lf 8560027921910960783380) (lf 96217938911371)) (node (lf 90671650296583557193433100) (lf 918844280247222307) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5436416009) (lf 139648580960286) (lf 5436416009) (lf 5436416009)) (node (lf 16443547813) (lf 1130500274499485732) (lf 16443547813) (lf 16443547813))) (node (node (lf 6641530511650192507012) (lf 3211591) (lf 6789194542823244169252) (lf 6641530511650192507012)) (node (lf 11216124835161333661712) (lf 10603446288) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12396716465226405969936) (lf 8265042163909842763828) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1957999) (lf 1107986671322202139) (lf 1957999) (lf 1957999))) (node (node (lf 119309428007061) (lf 3473791) (lf 8707836077074692112432) (lf 119309428007061)) (node (lf 35737953558581) (lf 7379409281792660979736) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106505241) (lf 123159664394326) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445818464107210014896) (lf 6124994647185017716744) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 9740205143287027277830) (lf 140204310388927) (lf 6493929531958414721038) (lf 9740205143287027277830)) (node (lf 11745419399) (lf 900827139401121836) (lf 11745419399) (lf 11745419399)) (node (lf 17114325151) (lf 7822320292945868685340) (lf 17114325151) (lf 17114325151)) (node (lf 106390194929471084095537232) (lf 1130531059349127182) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 5435957263) (lf 3309861) (lf 8707800032884510294036) (lf 5435957263)) (node (lf 8707709976289488486564) (lf 14228414548) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044953874766045320) (lf 8265006130714777223212) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16577847527) (lf 1130500274633703462) (lf 16577847527) (lf 16577847527))) (node (node (lf 100615582834835) (lf 3277145) (lf 8781587017975575740452) (lf 100615582834835)) (node (lf 16308936883) (lf 1080959575597105168) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 8855337975369133785142) (lf 14430150867) (lf 14430150867)) (node (lf 140203773452463) (lf 1044953871208480856) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85837127663780156267462668) (lf 105557411520528) (lf 9076734934150581715000) (lf 85837127663780156267462668)) (node (lf 1515703) (lf 98966247473176) (lf 1515703) (lf 1515703)) (node (lf 14564384921) (lf 698140414741495816) (lf 14564384921) (lf 14564384921)) (node (lf 13724904574675183108148) (lf 7969786148149640167432) (lf 13724904574675183108148) (lf 13724904574675183108148)))))) (node (node (node (node (node (lf 155655) (lf 16443416757) (lf 7674674271766769500168) (lf 155655)) (node (lf 990895282651873428) (lf 112163272884240) (lf 9076770962947600744504) (lf 990895282651873428)) (node (lf 12416622745) (lf 100065759117336) (lf 12416622745) (lf 12416622745)) (node (lf 119311307448473) (lf 1130494775062216712) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 10268778629) (lf 9408965512754617893054) (lf 6493992582353198022670) (lf 10268778629)) (node (lf 127005875364007) (lf 1080971124496269356) (lf 127005875364007) (lf 127005875364007)) (node (lf 70922862534705) (lf 7896161312436369653788) (lf 70922862534705) (lf 70922862534705)) (node (lf 141302345474265) (lf 1153059502846640142) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 3288473613) (lf 3260711) (lf 9445777882225291624468) (lf 3288473613)) (node (lf 1433647) (lf 1080987068958376032) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 109962706092076) (lf 1925323) (lf 1925323)) (node (lf 13282160193960349040712) (lf 972868789379727398) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 100615582834823) (lf 3375457) (lf 8707836070477622345764) (lf 100615582834823)) (node (lf 1482805) (lf 954862082686615568) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 8855401025763917086774) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946281) (lf 1130534362850115672) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1597587) (lf 16577650871) (lf 9076770936559321677832) (lf 1597587)) (node (lf 6509813789) (lf 878307490654584856) (lf 9445705857616602398800) (lf 6509813789)) (node (lf 1564851) (lf 8855446045267516456984) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 1071941932593037320) (lf 1827027) (lf 1827027))) (node (node (lf 24740957921293) (lf 3162371) (lf 7674674275065304383502) (lf 24740957921293)) (node (lf 15637880997) (lf 900827139937992756) (lf 15637880997) (lf 15637880997)) (node (lf 5167980549) (lf 8264925058224903012382) (lf 5167980549) (lf 5167980549)) (node (lf 1876163) (lf 1130537656821645332) (lf 1876163) (lf 1876163))) (node (node (lf 7748434236364146507923) (lf 3391797) (lf 9076590800270807924758) (lf 7748434236364146507923)) (node (lf 131403519221903) (lf 1008889885857349648) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062970472298815628) (lf 7822284274044454305838) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1925227) (lf 936845489918836784) (lf 1925227) (lf 1925227))) (node (node (lf 13745439023113) (lf 3309933) (lf 7969822193439333613606) (lf 13745439023113)) (node (lf 6936804533563976614036) (lf 918844280247222288) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098997070630109332) (lf 117660629778496) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129454063665) (lf 1099008061853302892) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 11074117765) (lf 17248985273) (lf 7969669056758351577100) (lf 11074117765)) (node (lf 6510092305) (lf 878300893853155356) (lf 9003074076237361938520) (lf 6510092305)) (node (lf 4094074909) (lf 7084324429206577840156) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 792718755963994124) (lf 15101305045) (lf 15101305045))) (node (node (lf 918828892453707914) (lf 3293449) (lf 6493929535256949604372) (lf 918828892453707914)) (node (lf 11611234443) (lf 900827140743299136) (lf 11611234443) (lf 11611234443)) (node (lf 729161) (lf 109961766567966) (lf 729161) (lf 729161)) (node (lf 7852630117) (lf 1130531059885998102) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516339626131) (lf 3375425) (lf 9002983967960930648086) (lf 99516339626131)) (node (lf 35737416622097) (lf 1144000075715018768) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843418185) (lf 100067638165556) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307900154029) (lf 1153018272033013808) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5972893705) (lf 3277175) (lf 8707691961886615994416) (lf 5972893705)) (node (lf 135802102669479) (lf 16107044880) (lf 135802102669479) (lf 135802102669479)) (node (lf 999917878962176150) (lf 139651399532616) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 141303419363505) (lf 9076428662987640897544) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 11208302727) (lf 2056435) (lf 8560226075896518934540) (lf 11208302727)) (node (lf 12148056197) (lf 954870333990141982) (lf 12148056197) (lf 12148056197)) (node (lf 8523341871) (lf 7822239228152575868956) (lf 8523341871) (lf 8523341871)) (node (lf 1827031) (lf 1130538755796418572) (lf 1827031) (lf 1827031))) (node (node (lf 11745222791) (lf 3490077) (lf 8707655917696434176020) (lf 11745222791)) (node (lf 95119232770189) (lf 1008916278633300040) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852041) (lf 8855220876281263800364) (lf 48933703852041) (lf 48933703852041)) (node (lf 860263) (lf 1044925283906158628) (lf 860263) (lf 860263))) (node (node (lf 7822230220957885309060) (lf 3244363) (lf 8781442902787499622436) (lf 7822230220957885309060)) (node (lf 16174686383) (lf 864785690750451728) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 9371900851529957670964) (lf 16174948557) (lf 16174948557)) (node (lf 16175194347) (lf 1130522267685158992) (lf 16175194347) (lf 16175194347))) (node (node (lf 972878684850667656) (lf 107212584452112) (lf 9076843016143592292400) (lf 972878684850667656)) (node (lf 1405154423445291032) (lf 7084324427007554584600) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12691760790363645214744) (lf 139654083887216) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577896691) (lf 8707538817509052563464) (lf 16577896691) (lf 16577896691))))) (node (node (node (node (lf 1138821) (lf 69826975260727) (lf 8781478916191355863048) (lf 1138821)) (node (lf 2080563215) (lf 123158389325840) (lf 9445777902016500924472) (lf 2080563215)) (node (lf 1581241) (lf 8855301930079440338968) (lf 1581241) (lf 1581241)) (node (lf 15101272217) (lf 828747552714588168) (lf 15101272217) (lf 15101272217))) (node (node (lf 900803497552822404) (lf 70927023611969) (lf 8560027918612425900046) (lf 900803497552822404)) (node (lf 11208532105) (lf 864786796906020910) (lf 11208532105) (lf 11208532105)) (node (lf 141300197744825) (lf 8855401011470265925660) (lf 141300197744825) (lf 141300197744825)) (node (lf 1013431976714764496) (lf 747682760227078164) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 5435957257) (lf 3391789) (lf 6493992586751244533782) (lf 5435957257)) (node (lf 61026184060967) (lf 16107462768) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436448781) (lf 117659287601196) (lf 5436448781) (lf 5436448781)) (node (lf 1621357445551800392) (lf 1062940781927301158) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 118208171532435) (lf 3195235) (lf 9445705833427346587684) (lf 118208171532435)) (node (lf 64325255864357) (lf 900819985864507408) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852466261) (lf 139650191573046) (lf 7852466261) (lf 7852466261)) (node (lf 62129856913489) (lf 1153059507812696152) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1409359877) (lf 17249001717) (lf 9445777875628221857800) (lf 1409359877)) (node (lf 4362330129) (lf 954870333587488792) (lf 9445777915210640457808) (lf 4362330129)) (node (lf 1466539) (lf 139648178307096) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 1107970729612066824) (lf 1728715) (lf 1728715))) (node (node (lf 81000834017446539126980612) (lf 3260675) (lf 7969930266636251168782) (lf 81000834017446539126980612)) (node (lf 15637815433) (lf 12080930868) (lf 15637815433) (lf 15637815433)) (node (lf 1459221259950292996) (lf 98966650126366) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1892547) (lf 738675561106538518) (lf 1892547) (lf 1892547))) (node (node (lf 29139004497941) (lf 3506487) (lf 8560117995003019984918) (lf 29139004497941)) (node (lf 131404458746023) (lf 711654505045000208) (lf 131404458746023) (lf 131404458746023)) (node (lf 14966988943) (lf 109962840309806) (lf 14966988943) (lf 14966988943)) (node (lf 16040960235) (lf 1044931880975925296) (lf 16040960235) (lf 16040960235))) (node (node (lf 3825410071) (lf 3285391) (lf 8707800042780114944038) (lf 3825410071)) (node (lf 9002857884217955877012) (lf 13422362640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7986683991) (lf 131954281152576) (lf 7986683991) (lf 7986683991)) (node (lf 111225344864161882050265136) (lf 1153059509154873452) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1006706695) (lf 17248887001) (lf 7674584201973245181964) (lf 1006706695)) (node (lf 1351843) (lf 900827138327379996) (lf 9445804941206451241048) (lf 1351843)) (node (lf 12953559197) (lf 94568469331996) (lf 12953559197) (lf 12953559197)) (node (lf 14832803997) (lf 936833944040112140) (lf 14832803997) (lf 14832803997))) (node (node (lf 25840603766799) (lf 3162383) (lf 8559964871516177481748) (lf 25840603766799)) (node (lf 8633859947400709554314) (lf 1008911880586788928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047094345) (lf 116558836432926) (lf 7047094345) (lf 7047094345)) (node (lf 7852564517) (lf 1130537656955863062) (lf 7852564517) (lf 7852564517))) (node (node (lf 117108525703317) (lf 3547567) (lf 9076861016248450646038) (lf 117108525703317)) (node (lf 62126769446957) (lf 864777994168942608) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418129) (lf 7896071253637961613364) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307497500845) (lf 1130522266074546232) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 101715094462613) (lf 3187075) (lf 7969930285327948841008) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 6641530511643681980440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 123158993305676) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419347153) (lf 5534689829625983565832) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 747680011046158471) (lf 115457138711704186634747998) (lf 8707836057283482812428) (lf 747680011046158471)) (node (lf 125906229502117) (lf 10940039198) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 7527136358968959959068) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 738675560569667598) (lf 1826975) (lf 1826975))) (node (node (lf 1140973581) (lf 3473695) (lf 7674674278363839266836) (lf 1140973581)) (node (lf 103915728511117) (lf 13423370312) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311039013001) (lf 7822230229749414133804) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 1071946881670430756) (lf 7449927719) (lf 7449927719))) (node (node (lf 47830836387863) (lf 3178833) (lf 7674674287159932289060) (lf 47830836387863)) (node (lf 132504104607917) (lf 11543085072) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085556937) (lf 139650057355316) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114734831) (lf 1130533262801600592) (lf 17114734831) (lf 17114734831))) (node (node (lf 253979) (lf 107212987154448) (lf 9445804919216218685488) (lf 253979)) (node (lf 12416639157) (lf 94568200896536) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 138005219033115) (lf 14564384981) (lf 14564384981)) (node (lf 16577880243) (lf 6493992579054663139336) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 1138823) (lf 17114783987) (lf 8560226073697495678984) (lf 1138823)) (node (lf 855771350710796430) (lf 1597456) (lf 9445804923614265196600) (lf 855771350710796430)) (node (lf 516139) (lf 7822320290746845429784) (lf 516139) (lf 516139)) (node (lf 778315) (lf 972852292208517128) (lf 778315) (lf 778315))) (node (node (lf 9597722763) (lf 17249067201) (lf 6789194530728616263694) (lf 9597722763)) (node (lf 15637815463) (lf 918829992434565166) (lf 15637815463) (lf 15637815463)) (node (lf 9445602264933595545776) (lf 9371954881531346681884) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1153045214430691536) (lf 1130504671472320532) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1204243) (lf 3408175) (lf 9076536757075279380502) (lf 1204243)) (node (lf 61026049777679) (lf 702645106632753168) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960662733) (lf 139649520484396) (lf 130306960662733) (lf 130306960662733)) (node (lf 1908967) (lf 1130537658029604902) (lf 1908967) (lf 1908967))) (node (node (lf 6715326495144419672198) (lf 3211625) (lf 9076861023945032040484) (lf 6715326495144419672198)) (node (lf 99517816152213) (lf 12214255632) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852433429) (lf 9371846814931498893376) (lf 7852433429) (lf 7852433429)) (node (lf 62129856716849) (lf 1130534363923857512) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 106501) (lf 17249001705) (lf 9445795890026731372552) (lf 106501)) (node (lf 4362313753) (lf 10939990040) (lf 9445795929609149972560) (lf 4362313753)) (node (lf 2056363) (lf 7822131141761518780444) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 698136016963354636) (lf 1663131) (lf 1663131))) (node (node (lf 112711552835723) (lf 3350935) (lf 9076734911060837531662) (lf 112711552835723)) (node (lf 1044931881714614408) (lf 900827140072210486) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5839069191) (lf 100066161770526) (lf 5839069191) (lf 5839069191)) (node (lf 1925283) (lf 792718756635082774) (lf 1925283) (lf 1925283))) (node (node (lf 46732801187861) (lf 3309881) (lf 9445561710542689075222) (lf 46732801187861)) (node (lf 8781442908838841073806) (lf 819740897712504848) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130856783577290) (lf 117659421818926) (lf 130856783577290) (lf 130856783577290)) (node (lf 9224444023324234301610) (lf 1062946277337956400) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 48932092846103) (lf 3408241) (lf 9002983976757023670310) (lf 48932092846103)) (node (lf 31339772698647) (lf 13690830864) (lf 31339772698647) (lf 31339772698647)) (node (lf 7986667543) (lf 112163608428616) (lf 7986667543) (lf 7986667543)) (node (lf 132507192107241) (lf 1153055655428358260) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1543626759) (lf 1153056760913526968) (lf 7674638245168773726220) (lf 1543626759)) (node (lf 1351717) (lf 1008913529384468508) (lf 9445840978799563292776) (lf 1351717)) (node (lf 1564735) (lf 8264925057125391384604) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 1130531059214909452) (lf 6510338079) (lf 6510338079))) (node (node (lf 9961376916589078724614) (lf 3277077) (lf 6789140490831622602772) (lf 9961376916589078724614)) (node (lf 59926672416805) (lf 12886237248) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028745) (lf 123155906297886) (lf 7047028745) (lf 7047028745)) (node (lf 15638241445) (lf 747687708499165220) (lf 15638241445) (lf 15638241445))) (node (node (lf 99516339626117) (lf 3293509) (lf 7674593222366639472676) (lf 99516339626117)) (node (lf 11216124835161333678124) (lf 963857187447488528) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62128917192721) (lf 7527172400960118521908) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080994218401956012) (lf 1130533261190987832) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 119309428007063) (lf 3383707) (lf 9076734929752535203888) (lf 119309428007063)) (node (lf 9076653869361651826838) (lf 85772107743256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 123159530176596) (lf 48934106603545) (lf 48934106603545)) (node (lf 132506789224625) (lf 7969660047360073564168) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 79791760533807327459983364) (lf 115457101795695841518534718) (lf 6051198666989325418510) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 878297596391964716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 17114325175) (lf 105563585773596) (lf 17114325175) (lf 17114325175)) (node (lf 6510288977) (lf 828740400520060942) (lf 6510288977) (lf 6510288977))) (node (node (lf 26939175854089) (lf 3195173) (lf 9076626827968315326484) (lf 26939175854089)) (node (lf 130304812884133) (lf 1080976073842098252) (lf 130304812884133) (lf 130304812884133)) (node (lf 118761216090248) (lf 100067101294636) (lf 118761216090248) (lf 118761216090248)) (node (lf 16040927463) (lf 1153011674963247140) (lf 16040927463) (lf 16040927463))) (node (node (lf 84023517546404981246148614) (lf 3490135) (lf 7969930278730879074340) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 900815587817930768) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898653896) (lf 7896071254737473241142) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203773485231) (lf 1107999867945271376) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269899) (lf 107214061027344) (lf 8560226100085774745656) (lf 1269899)) (node (lf 106115288719513) (lf 6715425574329711493144) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509721) (lf 1130481580922486792) (lf 123709622509721) (lf 123709622509721)) (node (lf 1675403390463279188) (lf 7969741112153366380552) (lf 1675403390463279188) (lf 1675403390463279188))))) (node (node (node (node (lf 1204363) (lf 17114783959) (lf 8560262102494514708488) (lf 1204363)) (node (lf 8191210140077751713934) (lf 878288798956634136) (lf 8707836094666878156880) (lf 8191210140077751713934)) (node (lf 1548467) (lf 109961363914776) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 1044920334828765192) (lf 1810643) (lf 1810643))) (node (node (lf 13624270987) (lf 17248952513) (lf 8707655914397899292686) (lf 13624270987)) (node (lf 12416589989) (lf 11678277678) (lf 12416589989) (lf 12416589989)) (node (lf 1153027620096901296) (lf 6420241643651337650206) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13060808272824844976162) (lf 1130531059751780372) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 14161191059) (lf 3178801) (lf 7969741119849947774998) (lf 14161191059)) (node (lf 91277957943850287122169870) (lf 810731499300257808) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990906280989769868) (lf 8264961095818015064110) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16175145161) (lf 828759092217905179) (lf 16175145161) (lf 16175145161))) (node (node (lf 7896026205551489900678) (lf 3342697) (lf 8560081975002093977638) (lf 7896026205551489900678)) (node (lf 134702591025301) (lf 1008911876090232848) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 9371864829330008408128) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926084186161) (lf 1130538761970434152) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 9463472261) (lf 16577798329) (lf 7674512144379207122956) (lf 9463472261)) (node (lf 6510092317) (lf 878288799225069596) (lf 9003056061838852423768) (lf 6510092317)) (node (lf 4362575925) (lf 9371657643955939688476) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 738675560435449868) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552966797) (lf 3178761) (lf 9076770939857856561166) (lf 112711552966797)) (node (lf 1400875) (lf 1080963977066709046) (lf 1400875) (lf 1400875)) (node (lf 1468229559387750406) (lf 8265006123018195828766) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 7315726437) (lf 936833944711200790) (lf 7315726437) (lf 7315726437))) (node (node (lf 83418980840616371656237060) (lf 3473723) (lf 9076734915458884042774) (lf 83418980840616371656237060)) (node (lf 1450033) (lf 954848888546885648) (lf 1450033) (lf 1450033)) (node (lf 130856783577230) (lf 139649654702126) (lf 130856783577230) (lf 130856783577230)) (node (lf 110016382146554406048989228) (lf 1098975076504469552) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 31337759285257) (lf 3277173) (lf 9076861025044543668262) (lf 31337759285257)) (node (lf 65424633159703) (lf 1080981565829988368) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881943) (lf 117661166649416) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303419363561) (lf 6789032397843495747592) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 188423) (lf 1153055660596461752) (lf 9445525676248111906828) (lf 188423)) (node (lf 10773348927598900822020) (lf 878297595452440606) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309039) (lf 7379508363183486566428) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 1130534357749841932) (lf 15101321431) (lf 15101321431))) (node (node (lf 10671480971) (lf 3326231) (lf 6494001592850987663380) (lf 10671480971)) (node (lf 90673421238059478307651620) (lf 918844286085726280) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047159881) (lf 7084333445201925619756) (lf 7047159881) (lf 7047159881)) (node (lf 1099008067021611172) (lf 828752501791981604) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 7822122132367603810436) (lf 3227975) (lf 7674638258362913259556) (lf 7822122132367603810436)) (node (lf 11879702701) (lf 1144001175226662928) (lf 11879702701) (lf 11879702701)) (node (lf 12396716473473078722576) (lf 109963242962996) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 69826572574767) (lf 1107986673805738040) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 119309428007049) (lf 3506559) (lf 8781623053369664536624) (lf 119309428007049)) (node (lf 31339772813337) (lf 8264852997332330070040) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332425) (lf 131955757547606) (lf 53332287332425) (lf 53332287332425)) (node (lf 9445818464107209818288) (lf 6789077433839769534472) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 9740205143287027277828) (lf 9445881521099734106334) (lf 6789077437138304417806) (lf 9740205143287027277828)) (node (lf 15503581351) (lf 918828892922937388) (lf 15503581351) (lf 15503581351)) (node (lf 9371810785588483047582) (lf 109961632350236) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025179345) (lf 1062934733740933134) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 44533509398543) (lf 3326245) (lf 9002947938064399990804) (lf 44533509398543)) (node (lf 8707655931444491223180) (lf 14228676692) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044953874766045320) (lf 8855301941074556616748) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040911015) (lf 828753601303609382) (lf 16040911015) (lf 16040911015))) (node (node (lf 118207768879251) (lf 3293529) (lf 9002947946860493013028) (lf 118207768879251)) (node (lf 12282388627) (lf 11677319184) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 109963377180726) (lf 16309199059) (lf 16309199059)) (node (lf 16040911023) (lf 1130531064315183192) (lf 16040911023) (lf 16040911023))) (node (node (lf 103914386137229) (lf 105564055535632) (lf 9445669815625443835960) (lf 103914386137229)) (node (lf 12416639129) (lf 7084369463003828371480) (lf 12416639129) (lf 12416639129)) (node (lf 123709622493385) (lf 1130485978969063432) (lf 123709622493385) (lf 123709622493385)) (node (lf 16443662549) (lf 8560081958509419560968) (lf 16443662549) (lf 16443662549)))))) (node (node (node (node (node (lf 155659) (lf 1103514964915290292) (lf 7969822176946659196936) (lf 155659)) (node (lf 990895282651873420) (lf 116561319460880) (lf 9445705844422462865464) (lf 990895282651873420)) (node (lf 1515701) (lf 7379562404179991855128) (lf 1515701) (lf 1515701)) (node (lf 14564368537) (lf 792718755695558664) (lf 14564368537) (lf 14564368537))) (node (node (lf 110511187370117) (lf 2105473) (lf 6789140487533087719438) (lf 110511187370117)) (node (lf 8486322024707295297670) (lf 11544059948) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8657575993) (lf 8855392004271011168284) (lf 8657575993) (lf 8657575993)) (node (lf 141302345474257) (lf 698140415546802196) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 5435957261) (lf 3309863) (lf 9076861015148939018260) (lf 5435957261)) (node (lf 26941189349415) (lf 15033720928) (lf 26941189349415) (lf 26941189349415)) (node (lf 1663115) (lf 7822338316140471222316) (lf 1663115) (lf 1663115)) (node (lf 1621357445551800420) (lf 1130522264866586662) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 118207768879239) (lf 3490145) (lf 8781623046772594769956) (lf 118207768879239)) (node (lf 31339638579237) (lf 1008905279020367888) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929188018558074372242) (lf 117659958689846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926084202605) (lf 1130537661385048152) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 7158066364012550996100) (lf 140204310421719) (lf 9445705818034183798792) (lf 7158066364012550996100)) (node (lf 2080579601) (lf 900827138058944536) (lf 8707908152260916215888) (lf 2080579601)) (node (lf 1564843) (lf 123155503644696) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 1130534357481406472) (lf 1827019) (lf 1827019))) (node (node (lf 42333143965709) (lf 3187075) (lf 7969822180245194080270) (lf 42333143965709)) (node (lf 15637717129) (lf 954870335466537012) (lf 15637717129) (lf 15637717129)) (node (lf 5704851461) (lf 95668115193886) (lf 5704851461) (lf 5704851461)) (node (lf 1876131) (lf 1130538756333289492) (lf 1876131) (lf 1876131))) (node (node (lf 1220629) (lf 3359031) (lf 9445525681745670045718) (lf 1220629)) (node (lf 131403384971431) (lf 1080947480969019408) (lf 131403384971431) (lf 131403384971431)) (node (lf 16040730827) (lf 8265006131814288850990) (lf 16040730827) (lf 16040730827)) (node (lf 7449976939) (lf 1130517867491098672) (lf 7449976939) (lf 7449976939))) (node (node (lf 31337759301653) (lf 3162479) (lf 9445561719338782097446) (lf 31337759301653)) (node (lf 9002857885867424759972) (lf 963880277192015888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364884) (lf 9371909865326282195008) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926083956785) (lf 1130537662727225452) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 11074183301) (lf 16443580633) (lf 8707538819708075819020) (lf 11074183301)) (node (lf 10625612833327407104016) (lf 819744752848519196) (lf 9076861052532334362712) (lf 10625612833327407104016)) (node (lf 4094009373) (lf 7379472334386467536924) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 1130500272888872972) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046286980775231620) (lf 3326217) (lf 6789077440436839301140) (lf 7527046286980775231620)) (node (lf 15772000427) (lf 918841539252813888) (lf 15772000427) (lf 15772000427)) (node (lf 860233) (lf 8265060166213724373022) (lf 860233) (lf 860233)) (node (lf 893029) (lf 1062934734277804054) (lf 893029) (lf 893029))) (node (node (lf 117108525670547) (lf 3408193) (lf 9445705825730765193238) (lf 117108525670547)) (node (lf 62126769446959) (lf 774706000279355408) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535388905489) (lf 7379562419573154644020) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823949) (lf 1153059505128341552) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5973155865) (lf 3309943) (lf 9002839867066505691184) (lf 5973155865)) (node (lf 135802102669463) (lf 17046683664) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 116561923440716) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507191877809) (lf 7674485120582419595272) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 10134610055) (lf 2056427) (lf 8707800028486463782924) (lf 10134610055)) (node (lf 15369412773) (lf 1008895937332641822) (lf 15369412773) (lf 15369412773)) (node (lf 8523341855) (lf 100066027552796) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 1153006726154289164) (lf 17114587351) (lf 17114587351))) (node (node (lf 11745353871) (lf 3359007) (lf 9002803822876323872788) (lf 11745353871)) (node (lf 103915728511141) (lf 1080973869248479267) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874249) (lf 95669054717996) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1130531060825522212) (lf 7047274535) (lf 7047274535))) (node (node (lf 1237015) (lf 3342667) (lf 9002803831672416895012) (lf 1237015)) (node (lf 132504104607919) (lf 900814488306286608) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101206729) (lf 117659824472116) (lf 15101206729) (lf 15101206729)) (node (lf 132507192090799) (lf 1044949473161969744) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 972878684850651272) (lf 89620666875920) (lf 9003074054247129382960) (lf 972878684850651272)) (node (lf 1405158271937331224) (lf 7527046284777389129752) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12691792317210438467608) (lf 138004279394331) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443662547) (lf 8781325793804024987656) (lf 16443662547) (lf 16443662547))))) (node (node (node (node (lf 1204357) (lf 69826975162423) (lf 9076626821371245559816) (lf 1204357)) (node (lf 6375596055) (lf 131952334995472) (lf 9003074058645175894072) (lf 6375596055)) (node (lf 12953526425) (lf 105563317338136) (lf 12953526425) (lf 12953526425)) (node (lf 14564270233) (lf 1130504670667014152) (lf 14564270233) (lf 14564270233))) (node (node (lf 1138699) (lf 70926084087873) (lf 9076536752677232869390) (lf 1138699)) (node (lf 15637733541) (lf 878307492130979886) (lf 15637733541) (lf 15637733541)) (node (lf 141300197744817) (lf 117658213859356) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564942040) (lf 1130494775867523092) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 44533509398537) (lf 3457325) (lf 7674584207470803320854) (lf 44533509398537)) (node (lf 61026184060943) (lf 16107724912) (lf 61026184060943) (lf 61026184060943)) (node (lf 7315496973) (lf 8855446056262632734764) (lf 7315496973) (lf 7315496973)) (node (lf 1621357445551784008) (lf 1130533259983028262) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 100615985488007) (lf 3228003) (lf 8781695104366632828964) (lf 100615985488007)) (node (lf 64325255864341) (lf 918834384642424848) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973385237) (lf 7896107289032050409536) (lf 5973385237) (lf 5973385237)) (node (lf 62129856913457) (lf 1062977065811017832) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 2483101701) (lf 16577896681) (lf 8781713103371979554824) (lf 2483101701)) (node (lf 6509813777) (lf 1008895936929988632) (lf 8781713142954398154832) (lf 6509813777)) (node (lf 1466523) (lf 6420178592157042720796) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 1130538755527983112) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017453136196747268) (lf 3285391) (lf 8560226076996030562318) (lf 81000834017453136196747268)) (node (lf 15637880969) (lf 1144021519816441908) (lf 15637880969) (lf 15637880969)) (node (lf 1459221260487163908) (lf 7084369466302363254814) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1892515) (lf 1130493676490096662) (lf 1892515) (lf 1892515))) (node (node (lf 46731190542357) (lf 3178809) (lf 8707691947592964833302) (lf 46731190542357)) (node (lf 131403384938639) (lf 774704900767711248) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730767) (lf 112161863598126) (lf 16040730767) (lf 16040730767)) (node (lf 15906726091) (lf 1130531061630828592) (lf 15906726091) (lf 15906726091))) (node (node (lf 5972893719) (lf 3309935) (lf 9445669805729839185958) (lf 5972893719)) (node (lf 9002857885867424645268) (lf 1144024264971190288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401623) (lf 9372026958916594040896) (lf 5973401623) (lf 5973401623)) (node (lf 111225898279995991998988336) (lf 1153052356893474926) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 1543577607) (lf 17248886969) (lf 7969732107153134878732) (lf 1543577607)) (node (lf 1368227) (lf 918841536836894748) (lf 9076897081329353392216) (lf 1368227)) (node (lf 12685058221) (lf 6715398554930970476572) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 972862741059141644) (lf 14832738461) (lf 14832738461))) (node (node (lf 25840603750411) (lf 3244303) (lf 9445408587055846572052) (lf 25840603750411)) (node (lf 1417261) (lf 1008913531800387648) (lf 1417261) (lf 1417261)) (node (lf 5436416009) (lf 8855401012569777553438) (lf 5436416009) (lf 5436416009)) (node (lf 827429) (lf 1107970730551590934) (lf 827429) (lf 827429))) (node (node (lf 99516071190661) (lf 3178821) (lf 9076897045045469675542) (lf 99516071190661)) (node (lf 62125695672337) (lf 900806791724777488) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192777) (lf 8855301945472603127860) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218402152652) (lf 1044936279022436408) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 119307280507029) (lf 3219847) (lf 8560226095687728234544) (lf 119307280507029)) (node (lf 9076653869361651925158) (lf 7084252369413516525592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 131955086458956) (lf 1777753) (lf 1777753)) (node (lf 141303419347121) (lf 6493920521460625080328) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1122313) (lf 115457138711704186634747966) (lf 9076770938758344933388) (lf 1122313)) (node (lf 8412526040113556504708) (lf 13087522846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 7822284264148849655836) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 747682759824424974) (lf 17114587295) (lf 17114587295))) (node (node (lf 26939175854093) (lf 3490079) (lf 7969822183543728963604) (lf 26939175854093)) (node (lf 130304812916909) (lf 1144024269602144328) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035209) (lf 98967589650476) (lf 128107132035209) (lf 128107132035209)) (node (lf 974951) (lf 1130534359360454692) (lf 974951) (lf 974951))) (node (node (lf 47832447000599) (lf 3211601) (lf 7969822192339821985828) (lf 47832447000599)) (node (lf 16174817457) (lf 810743593928343568) (lf 16174817457) (lf 16174817457)) (node (lf 132505178579145) (lf 7379562420672666271798) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735727) (lf 1130534362313244752) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1286299) (lf 94568939094032) (lf 9445831940813982957616) (lf 1286299)) (node (lf 101717107974297) (lf 7084333434206809341976) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441764505) (lf 698134917183275016) (lf 119311441764505) (lf 119311441764505)) (node (lf 16309182643) (lf 7674584199774221926408) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 1204359) (lf 16577880279) (lf 8707800026287440527368) (lf 1204359)) (node (lf 999886538786652302) (lf 139651063988240) (lf 9445831945212029468728) (lf 999886538786652302)) (node (lf 417835) (lf 7896107267041817853976) (lf 417835) (lf 417835)) (node (lf 778267) (lf 972862740790706184) (lf 778267) (lf 778267))) (node (node (lf 11476770955) (lf 141304358904001) (lf 7674638246268285353998) (lf 11476770955)) (node (lf 12416508041) (lf 918841538044854318) (lf 12416508041) (lf 12416508041)) (node (lf 1153027620231151800) (lf 131951865233436) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 936833944576983060) (lf 843877) (lf 843877))) (node (node (lf 1543675923) (lf 3440943) (lf 9445471638550141501462) (lf 1543675923)) (node (lf 91276186993368266130636814) (lf 711652306021711888) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510062301325) (lf 7822230230848925761582) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175145189) (lf 1107976778201088038) (lf 16175145189) (lf 16175145189))) (node (node (lf 7895918115861830975622) (lf 3228009) (lf 6789194543922755797030) (lf 7895918115861830975622)) (node (lf 134702322573461) (lf 900825483422728208) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 7822338327135587500096) (lf 119311307530389) (lf 119311307530389)) (node (lf 70926084186217) (lf 1099005862830047336) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 2483200005) (lf 17249001689) (lf 9445804897225986129928) (lf 2483200005)) (node (lf 6509797401) (lf 13087473688) (lf 9445840965605423759440) (lf 6509797401)) (node (lf 2056347) (lf 8264852999531353325596) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 698139315498287116) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 95118293049477) (lf 3449251) (lf 9445669792535699652622) (lf 95118293049477)) (node (lf 1044936279761125512) (lf 963877534855512118) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 179227241136200) (lf 7527136360068471586846) (lf 179227241136200) (lf 179227241136200)) (node (lf 1990851) (lf 1130500273559961622) (lf 1990851) (lf 1990851))) (node (node (lf 83417800140907063963435012) (lf 3326265) (lf 7969930271034297679894) (lf 83417800140907063963435012)) (node (lf 8781505959783715651726) (lf 864776894657298448) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122059750981774) (lf 8855446057362144362542) (lf 122059750981774) (lf 122059750981774)) (node (lf 1941613) (lf 1130533260654116912) (lf 1941613) (lf 1941613))) (node (node (lf 1677893641) (lf 3457393) (lf 9076770953051996094502) (lf 1677893641)) (node (lf 65424767508519) (lf 1080980466318344208) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 8855392028460266979400) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419363565) (lf 1153059509691744372) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 2617368583) (lf 1153056760913395896) (lf 7969786150348663422988) (lf 2617368583)) (node (lf 55528894341157) (lf 10940022812) (lf 9076870070726705397868) (lf 55528894341157)) (node (lf 4362592311) (lf 8855220867485170778140) (lf 4362592311) (lf 4362592311)) (node (lf 8523604055) (lf 1062934733606715404) (lf 8523604055) (lf 8523604055))) (node (node (lf 9961448974183116652550) (lf 3162391) (lf 7674584206371291693076) (lf 9961448974183116652550)) (node (lf 59926672416781) (lf 13087801408) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973352521) (lf 9371954882630858309662) (lf 5973352521) (lf 5973352521)) (node (lf 16443613413) (lf 1130494776941264932) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108525670533) (lf 3342661) (lf 7969741127546529169444) (lf 117108525670533)) (node (lf 11216124826914795126800) (lf 1008893184392282128) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716473473078755400) (lf 7822320306140008218676) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1067481769849749676) (lf 1130534360702631992) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094446217) (lf 3408255) (lf 9445669811227397324848) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 6346391613663047041048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 131955623329876) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419117745) (lf 8559955857719852957704) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 9740205138888510980100) (lf 141304358953199) (lf 8707529813608332689422) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 864785697394393132) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819226783) (lf 9371810766343270563868) (lf 12819226783) (lf 12819226783)) (node (lf 8657838169) (lf 936833944174329870) (lf 8657838169) (lf 8657838169))) (node (node (lf 44531361898505) (lf 3227941) (lf 9445561709443177447444) (lf 44531361898505)) (node (lf 130303739076749) (lf 13691805772) (lf 130303739076749) (lf 130303739076749)) (node (lf 127557309112456) (lf 7379562415175108132908) (lf 127557309112456) (lf 127557309112456)) (node (lf 16577798375) (lf 1153059504323035172) (lf 16577798375) (lf 16577798375))) (node (node (lf 84023517546408279848181766) (lf 3178841) (lf 8560226089090658467876) (lf 84023517546408279848181766)) (node (lf 12282405043) (lf 954858784151683088) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 105565330604086) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 1130538760359821392) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286173) (lf 98966985670672) (lf 8707800052675719594040) (lf 1286173)) (node (lf 12953526455) (lf 7084360455804573614104) (lf 12953526455) (lf 12953526455)) (node (lf 14564384969) (lf 698139315229851656) (lf 14564384969) (lf 14564384969)) (node (lf 1675403390463279156) (lf 8707610875103090622472) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 1335435) (lf 17114783927) (lf 8707836055084459556872) (lf 1335435)) (node (lf 2080612377) (lf 878296495538143256) (lf 8781623070961850581072) (lf 2080612377)) (node (lf 1548459) (lf 112160387203096) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 1130531058946473992) (lf 1810635) (lf 1810635))) (node (node (lf 7453250302387237781643) (lf 17248821441) (lf 8781442890692871716878) (lf 7453250302387237781643)) (node (lf 11879620745) (lf 819754099167117364) (lf 11879620745) (lf 11879620745)) (node (lf 1663171) (lf 8855211861385427648542) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1062934734143586324) (lf 1892581) (lf 1892581))) (node (node (lf 12013723795) (lf 3211569) (lf 6789194535126662774806) (lf 12013723795)) (node (lf 91277957943850287122137102) (lf 819738698689216528) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062963875027697804) (lf 8855256906177794457646) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1974505) (lf 828759098861748272) (lf 1974505) (lf 1974505))) (node (node (lf 7896026205551422750854) (lf 3178861) (lf 8707655927592038826022) (lf 7896026205551422750854)) (node (lf 103915996881045) (lf 1080969471201902608) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854716114) (lf 8265096213702441074752) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129722499121) (lf 1153059508886437992) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 10000343173) (lf 16577667257) (lf 7969660049559096819724) (lf 10000343173)) (node (lf 4362280977) (lf 878296495806578716) (lf 9076843038133824847960) (lf 4362280977)) (node (lf 4362575917) (lf 6420241642551826022428) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 1130493675819008012) (lf 6510321693) (lf 6510321693))) (node (node (lf 774704907278172292) (lf 3211529) (lf 9445705821332718682126) (lf 774704907278172292)) (node (lf 3154485291) (lf 12215148598) (lf 3154485291) (lf 3154485291)) (node (lf 179227241136134) (lf 8855301933377975222302) (lf 179227241136134) (lf 179227241136134)) (node (lf 7852597349) (lf 972862741730230294) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321931657363) (lf 3506491) (lf 9445669796933746163734) (lf 86321931657363)) (node (lf 35737416622125) (lf 1008892084880637968) (lf 35737416622125) (lf 35737416622125)) (node (lf 130856783528078) (lf 7084369478396991160372) (lf 130856783528078) (lf 130856783528078)) (node (lf 13429720636300764741676) (lf 1130537658700693552) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 48929945329673) (lf 3309941) (lf 7674674293757002055728) (lf 48929945329673)) (node (lf 93696104730989123407855638) (lf 14362001424) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 123158724870216) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192074449) (lf 7674476113383164837896) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 319495) (lf 2056315) (lf 7674674273965792755724) (lf 319495)) (node (lf 12148121765) (lf 864780749256523806) (lf 12148121765) (lf 12148121765)) (node (lf 4228309023) (lf 7527082315773431414812) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 1098963530625744908) (lf 1843423) (lf 1843423))) (node (node (lf 11745222795) (lf 3375389) (lf 6789194534027151147028) (lf 11745222795)) (node (lf 90673421238059478307651596) (lf 918844288233209928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286921) (lf 7527055302971760164908) (lf 5973286921) (lf 5973286921)) (node (lf 1892455) (lf 1130504672546062372) (lf 1892455) (lf 1892455))) (node (node (lf 7822230220957885309074) (lf 3260743) (lf 7969786163542802956324) (lf 7822230220957885309074)) (node (lf 106114751783085) (lf 783720896249823248) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901350691461164236816) (lf 7822338320538517733428) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 69826438324271) (lf 1130538758749208632) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 828746454143238280) (lf 3539327) (lf 9002983982254581809200) (lf 828746454143238280)) (node (lf 35737953558553) (lf 8855148807692109463576) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332377) (lf 139652339056726) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445818464106941382832) (lf 7674521149379438624776) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 10268778631) (lf 9445881521099734106302) (lf 7969669057857863204878) (lf 10268778631)) (node (lf 12282290311) (lf 918841537910636588) (lf 12282290311) (lf 12282290311)) (node (lf 1581121) (lf 8265060165114212745244) (lf 1581121) (lf 1581121)) (node (lf 141302345490649) (lf 1130533258372415502) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1140957193) (lf 3162407) (lf 8560262109091584475156) (lf 1140957193)) (node (lf 8707709976289488486540) (lf 14362632278) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1486246156249423882) (lf 105564659515436) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 16577781927) (lf 1130504672680280102) (lf 16577781927) (lf 16577781927))) (node (node (lf 87421443301511) (lf 3342681) (lf 9076734923155465437220) (lf 87421443301511)) (node (lf 16308953267) (lf 864790088797028368) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 8265060179407863906358) (lf 14295916691) (lf 14295916691)) (node (lf 17114718383) (lf 1062968269717995608) (lf 17114718383) (lf 17114718383))) (node (node (lf 121506572181645) (lf 107215269134352) (lf 8560262128882793775160) (lf 121506572181645)) (node (lf 12953526453) (lf 7379517368183718068248) (lf 12953526453) (lf 12953526453)) (node (lf 15101272277) (lf 738675560167014408) (lf 15101272277) (lf 15101272277)) (node (lf 16443662517) (lf 8707655911099364409352) (lf 16443662517) (lf 16443662517)))))))
set_option maxRecDepth 524288 in
private def p38987 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56a3acc609274115ce2b9860911361a4a3aac01d01664a0a350c7590d421d52487c9b9121d4eee29e8535013a03a29dccc270466324a9dbc6e50e154ed615f831ca7670f2c1e382b2a7631cb43c053afa75e2f5411d8c26a75f08cc1208c92a75b025405f421b8842106c331821aa757037401353a98152419a5efc47308ee0a1a52fd3a9181a08b45ef4a1b94be288c1168a1a94bf089c11f8a5ea753089c11f8cbea62f0e3498b53a788e20f329d2c6b9004d4e8e34f86a10f014e8644f8692a73f089c1208cd4a4ef0c744309276a71b250c4ce490da71a24329cec70b2737229c4c9425b849200cc16c825aa73304640b05397880e0e9a9cac11d24bd4e4e04a80e8a723199431b538f812a030a9c6c9d113ad4a460f892910c6d4df60a3937c984b4e34612822f17bd4e36113824119a54e2e12793898dfe0a1a9c2c61b27094e1e32f868d270b187c29a5383881a126a9c0d381047e309a9c0d37518154c1e1228241181d2f4e1208a22945f08fc51742198cda08624a6d30717a51a561b484988d271a5430d86929283277c20c894d1281272e1df89d91257272c4954bd3a6fe2f4c1108bdca6ff089c1198c36a6fb193492f4bd9a6fa4dfc122822f17b14dfe9be8bdd045a302a9bec227048208fc65e537b9136224c3c092c788ee4b1a9bcc5ad0dc64dde3858993139a256425f5375848208fc6d5420783de081a9b9c40d0925127624e8245048208ec5e753718cc61a325e4d371047e08b411c8bc8a6e34dc45e7822117b14dc6113823318614dbe04a80c0a6db07d40f780c0a6d709441628026a6d312ec99c807aa67b014c99e5367876e09da9b2c46b09254d8e029802f26794d8645e88a7914e256425d535f80321aea9aec6f309754d6e02f84bc8ff71fec9acc8f9137b26b44de5357849e1bf435d535584ee4d4e93d88bca6a304842dd8586a69f197c29b534d80c24c4a9a5c07711eb23d49a4c9cf117d4d1e4cb8921938624829a2c709268709d49a0d27b132524764e6891ca67f4cc44b6533d89764cee03b933992b2273445e4ccb9eb20e2c7524bb7990e332c1108bb699231dfc0748536978332445e0822119a54cde20c894513aa24e299ac45909154cce4799331939a2562997c6230c6a1472996c24904b54cae11c823318194ca6031808ca64f03fc086810b20a9431e0db81ab0386431a992cb1704462c82991c0610a6d3a1e7438dfb034637da743c1b703563a1a3f3c8650fcd4c8636084d909594c7e280851ca63b197c34647e78fce18da98dc38b0d8600dc12e53198d82137438553178496016c1da8275262b0f9447f89cd125d4c4e161809b01d14c4608c815c819319bc23d8882818b031400680c8a4ff11cc93f530f83e20862985c66126154c3631d85dd0cf54c2e431889908de220a984c23b17a94c1e120823b045e2f22982cdab1bc2222c6f1449d893a2f4c11c8c0a893b08cc11f8c7082cb1414433866b0ee6220c213873482bf057c00781648937127420d849a9157160c2e248a9801222ac45453038132144c0615301a4de2612970c00125c14bfe23c8884a5fb1e3c370870ca5f71b0c12d52f98af6058a97bc6e10f161c32971c00125c54bd61bf8438a5e70ddc1e752f191fa24c24bdc9cd132522be457897b0bc94bbe1678370a5bb07bc96e52ed8232066a442c86311094bae4d68932a5d3192c31b49bfa5ce1c2a4d3c9cd134d22ce45989be9d033a0c7408636a5cf23f44ca52e59306255247ec9cf11e922d645a88fc813f07d404f52e38d821c2c95284aea5c3179495484aea5bf26b44bd52dd8c6e108c10452db8c8e14042b1851ca5b3098401352d790c60a1c37e86ff11094b561278286a5a7047c0ca52d182320652930c64924c14b3e2298204a59b055c0a38026a597050c0a88026866f0b0c19b42058c9a0812964c40b08960da424952c78cda07c4073821aa56707bc95952c590c619ac3bf8882a587112c24b52c1912622546d548cb9386232a95fc60f24b94ac60f792b091ab26b446a49a39386268a95ec64919054aee4e78950a57312b495bc9a31386254a4bac9d1121925ce4c48974916f22dc4b952b592ea262449652b38c9e4ac62268206a55f0d8c24a52ad92aa260c47d52ab8e4613f2954c951139e25e2931c64f24c521fe431887ea54f000436084ad0e164a964a889cf13294a8e3968750a5430d8c94d529f936e1eba94ec2c30665274e3d889b793a627544d948b9917226da94dc40b092549a62009268867710b419d52998172081a94bc25104a610e2944c2c305fd340e9448bab0696340a940c457250123864e888e0a52b113c161835d04be4a4c28c82faa527097c22782f8a523048410c492593a22492947c49f094218da946ca031402009a945c5790b6d4a261a6835116cd4a1e228814b24bd4a169428235047e2ce2942cb2304722f42941c207040611440b0528186ea0efa93fc1f10302086293ec8f324f7273447f494b93be122c45dc8bb1295262e453898b0d3949de93b8872a4f301fc0c281e4a4ef276c48cc9b91231244e4ea8912a4eb0464013527383e2086a473c9d511cd49c64ee88ef931223ba937c9d513a549b620e83cea4d70ffc934c4490925499e22782faa4cb1a744c989cd1315498e0f780bd24c3114c103420583de0534102525f83de081292ec08b03cd) (ReplayFast.packedGroup 6 0x1f8c1de89548277163c01c813a92ef45dc14381751fde214c427883d22ea46048bf942d0b5a25644e68977286d2376125941691b31c9c39d46998cbe1a2a0bac04b22da05d4031806500c2443c8aa9089076a1bcc46e869922ea06d446c4699a2aa45b488783b509e220ec34c48dd80ca4554379916d00c6443c1da80612112012c0d080811ab245d446cc5af097a257c4d688d9041a05da0bad16d00963fbca02917502ea455446e910f26d245d246ec5af1ab505d68b68fef280a012c0358069221e422407991750b5e3fbc0e4817522fe20d48c0897f00064f7c33b88dd2882179a4bfc5af039201d4463894312fe50d2a02d16d0096501403591550062070ca0a5405a2da012c887883b108e45fc8be86ef0b6a0ee49f387e312a94fa634b84ba82eb0ee40ba4d5b8de650144e3c3b5283925e60ec85a9807e0232143c5a9050e3fbc8bb82af12f20ab48ae89c7170f1c8c04649c7807a04148264979811625e488781d322ea072c8b6829b22aa51446ad917e92fb017ca09941c92f345b402e829b22aa092c37983b5282609da2f2c1c10bc91a661e981ad17fd16a61438fef22ee0abc3918b868b4b169430e85a88bcb163c01c85e512f225f44e7898312a2271c257869910252e1e9f4829b22aa45b45c3945922ea0ab4a28917f106a071c8ae916d2302121424d8c06a8a3017ca285459907645fc14d915500be45e4a09d41312112e1e8b681a103a6072c8ba90d705364554a2c917f106a20bc8c0869322fa0eac33b838f170d5166379805f0b5a0edca2c940c9ab7435c8ba916d106a20bc8c0869322fa0eac33b838f1ab551664b08959130627344e38977102650d43f19458a7d31c8c9f45459a2fa21048c05441928625fa9f4d10f00ba45b49f481b522ea20ec8bf829b288645529f4d10f22da0a6c8aa83b528822ffc1e9883b104a4fa48ba5441a2da0ed4379805d1ab245d42d794410979515e41285c89ab345b441d88470bf607648bf917d0756435c2da838f1ab15016a0284bca8ab035c467895ca8a71934101544f8c5a189c2e152ed92a2273c02f92eca89b09d41ac891d923a23fa9b3c41f0661235e4e688d6850f45dc9b38286a8770ed413b5367a89a50ec8b6885326cd51360858031289a45724aac96112aa204aa26d44f28995146a06940522f1513e0299415a82a01e2a26c29522a945e61259178a87750ec14a915500a250549ae89611306241ca0e83b722fe20ec8ba81c9289700c403c544992a2163c4e789790bd1511e393873c843308649c954458d5a1abc0135443877a4f9ca20d41d280b50144b0543f8dd61d82a1ec6eb097550ee085915ca873010c0605411939e25449fa4287a8220a1aa1bc1c5286b19dc2f3543383120792a18c053097550be40a86baa85b014ca06542187620f9aa0dc6972679504634b942282eb06cc3778174931b273c4c6869c92ab260c4e348b3916625524e0c9cd13814d9e0e2917482eb014c2d784bd12b2257c4e689ad117a23640ba52ed92b64d720bac075000605d2955c01d018d45ee125805122f31bc49b3407d8e5a1d4a03dc07b000201f2491c031095d0a1e143941b22a923160e692ec850f45e48bb92ab0df2093c02986d1284245d40e4807b118e23144a1898312c6248ca06917f106a4604a088287052a1c7c182915d090a0d4c1ac82cf0f264a8c8bd5421806220eca105411a81a50448bf542b89060f9aa14c6f32679509e1658438a6934d244a8542583fa058aa07c03127e94aae14c916ca2f345e48bb940f2555508e018933ca84345fca0fc6ef2679507612586f304ed503e029803100ee23144c18923118e250c4b188bf139e26eca0d9155107645fc9f3910f053245b44268847230245f43f187f50fee16241c2838f21ae0a5408c81cf22ba0584242879d0086503c1ad541b80a600c4a0d5355849606c41da935500f5506ea0a8076a82f0c2c13a54118796504488752aba2f245d4955915500a60714a0b541992c2501413a541780f6505646394139286258c9ae52ab853245d4029806f22da072403d88c71286258ca06917f052a4aac8ae54118b5e12e2a07c2d72099503637785ad09794aae95588350e3e46043ce8baaa81711ec337930ea7bb1f8c40942eda62a4f72171c2ed05c610e2a04d2bb12b5172e2e58908a80f16741ce8160a80b260c48353fb92c24fec3825403914e253aa00c6b10f014ffe35e870aa6d301ac8aa86f300c63fbc26980672112012c0e280f326d116f62de85bb8b7618da9fed3f90e154fee4c1899aa7f34cc44c953f7861a09d29fac6cb0b1a12ba2e5c94312c612ea2e4c5c90c4a172a9f9c57b0b8d4fc62c784aea7df013c0ba800300f14fb61de93dc875f1b043854173897a05cc1d7895ea7d706cc9f4c5af182d4f9e37785b509794f969db805313364f8e03c83d5930623121e9c3d3084a0f529f0c03d271d4f7e02a820d02e54c6e124931aa7bb092c9e753db8336003c04653d984960edc13b93410e19034e125830b04ea034c9ebc903119f270c46753d5801e002c0ca53d38016065a9e8c24b04ea4d4c03c53cf8dce016c13b43af935a23621d5c3af083a0eaa9e6c6650b854f2e32293c98cba1a329e3c56b278b197c34853c38cd61db443e52c588f24b129e0cd51033b10f421f8cee8333067400b8198a77f140429b53bd8232)) (q (ReplayFast.packedGroup 6 0x18c0ba80250046047c090817b019e04542e5915f09061e9c14d91830a721e9437e84cd17561dc496a47a7a2be422c0ba82b322ae0c2c02b85390dea1bcc4d887a70f3e46348c286d10e5a1aec42088350fe1172e0ba8675022a24fc26b8ba8822b03ec0889084819f05e408a81cb03a605d41568293019e436483a90db0cea136407d893f1751033e0ba93512306455c845824b00ae1b9c07d84d900722d3c7f785cb12b609d406788a8a6a305d433a84cb127e2ea407d9083268b24cc846493fa63a197c49f417780aa05da0b9c05d02e5034e02b80d2a687019c9ed52fb8dce4f6296bc05127a14af626a93e4a50707bc94152998dce4d12940c6bd2825498637393429ab71b9ca4149d58dd650624e8c05126d1273626993ea938f093c96b49c583b6501a4e1c4d12899268602889a093731e246ad49ad80a223724c8c05f2885263e02f89c69313092497d498784824dfa4c1c64f25310966124825884bb092412e41fb83d607ea4c0c3db250108460f6821084eb092c13a4273849609ca437c86110dd21d6430887490e32184438486d90c221b2439c86110e525c626e947692d726244c34943931225aa49bc943126d231e4a188c69163260c458496193062582469c9b911a522b64e888ac92d327444b4461993aa1862493c9d5124d259e4d689c49277270c49d4965938625c2478c9c311e122964e688a48d3b264434e493d931e1a7230cc9810c3113fe4b384fe9277259427f4419927a1062456c93b083100264568008914b229400448b1916200228bfc6b10ea145f60f79452a2eb0164a1e516d8c924dc28aec5eb2795455602f941ca1af134ca164bdf849e2f7a12dc6c904b542262509350a09b218c9e14fef80be4d724e7c1ef24c1254632392bc824b07cc09247f190ca1fc2166c251059921f6431887c9103218c440488390c6220a100c1ef0401080e0f78202841307bc104426f849a09ba39ac8670e690e0e12983828b0f12842c3421783e2085a10ec1f1043908560f882148193218c06449338dce443a46dc05900be420a0bad04d098205d446d85ab0d824ff246dc1750dca523482684c128fe017c8aa88db1fde0a5c8b6870b133226b449992e30b120a4c8ae8089290e018c241895121ae04640b0819b070a0ec41f14951a8fe017c8aa8fef0526457414b916d090605d4372949f22ea523482684c111b61c2c4cc89ad12664b8c9fe9487049e016484480630b2a25440dc917d22fe0f9c40883b1033219b4073821325ae273c608549fa09a05d438185cf09e5413682685ab02ea523426393fd8dca4ff425b549d8af6170a826d4871fde236c03193db293a45d446d947f00be4554a438fef00c64f6c1e1916d1fde236ca3f805f22aa521c149915d00c605d44bc808d21ae00f482681b9098e0414591549d91b651fc02f9155079645fc1e1916d290e05d426885ad038e305aa4dc179004d521e7f7817511b6072c86b81d3291245d2887c4dd290d09de373824b290209da49ac3970871236e887805d28fd0c0e283863682ef0834241817707ce24d446d42fd85fa107c18153cf8c3e14ea4cec24b0dce0ed44ce93cea933024406b5477807251daa4bc01d017d25ee30d893f8c3e14da47fc6e511fe25ec9db48e591ca10644c4893ea92b0e140b0490992862422a49c40702c1256630e85c291ff092c47f895904ee524625e83b1291f16ac0cd548d8d8205d29a1c24b25fa0c349a1548b8a0214829a2c24b061a1e3c9a25341a6821c2297fc66725fd4e6e372939aa9131344372948780724c649529476a8ff05d4263947ea90b1b049ce5483a2f252069a0870aa8ff05d4a3ec6c10dca4e724e7c8430935254601c81750d821b943858995139e25442578595106245f210cc24f050209e410c547b8cda51e628085348eab193c3aa4fef9fde05d42709462a8ef1b049f85475849e0ada4cec9091286267498c54738a0a1d3a10cd39317be0862a38c11d0c6d51be125831504e951b637383aea8d3092c13b543b84961b9ca1d5463a8c625844c1899b28d151ae07f8076a8c73fbc0299462a8d305d4a33c6c1276d5066125943d062a5062a32c0eb00ed4e26035824f07964e22a31c17528c31b9425d545f81be009aa2ec5af09794fde12593f6a8b71b9c46e5459813218daa26c6bf276d51063978636a86f06dc03c5435a54a4edaa0bc72d0e9d4e36463938d0e11504e3cd8708a7bf4d2403c518192121a744a189908b2f165c31b5177938a26b44829178939312141f34935930624d24d0c1bd071e4da229ec9cf134105d60ba91770a7a214c8ba84d3055e3fba29ec53d02ea13148ba49bb8a0218da3fac1c707cd14f68b6917727be3fbc3fa82ad22b914e629c86270a791fd68bb884722fa21348c0883b22fe1fd4a0991548feb12143f186ef00be0edc8bc8901121223fc4e78943139a26ec4e4892f10260f8c1f385b5070a0e3c0d0910f21ae046401f86cb02c216243fa5413853645daa02c6cb0b2a1fe29efc4c902e94da61db931522f123364e688cc9357270c4d54d5b85ae1b1c28794469ab324741ab497f8de6017c125830d12fd26c6125944c92ff1c9c13a89778ec224244a189b092ab1984348493993aa24e420c42878e361aea0bac287009645dc0ba897700c6019488791550de6214c41e884922ea45fc8be85af281a) (q (ReplayFast.packedGroup 6 0x3c403280cf09820a6c1498089011605dca3e917122c20364a6993cb0ab2464446794d52225233e1e59389258e06622acc48300b251f437785b50976444c4ae895f119e24844b292eb0ab21424286905121b60d4c06b82cf011e030a06cc0f10536033c260817500b20a4c3d0817728fa19e406c8837232505de8af93e523050366067808b01e20a4c14d805900ca1304a3e917122c2464424181770dde444c25d895d12be233c97594d3211e036486dc30525aa0ec41f381b9290e436a847c20b045650840cc47a181e2033c3d085cf02ea0a6c14b808b22e203ec33a81c7127e2c925ddc6a90e9d1e860ba8059019e130437284bb2662264c2e780f105261c344e180fb0f42423c2d686751775534e37e8538a9a3142435054cb8116033aa63d2a50e0953162378498a97b11b424c50d18cea4342a5dc6250b4152de2cf8160a51b11b4946548d8c9e53325ddc93f177552162859320a89352ec2ad53db8b1e12aa9e5c60917754f0ea0685ad298d1a664bd8698a2b3016ca1d439d873a167a841d44912e103c60678723019e03c48419158a31f19142d05159898242348ac94a122c1420e07880cf210605d2847c7a522d2459c416916aa1071304847908327b64212847cbff291a4542078c0cf09820aa4078908f22b2530c8b8508f81e20aa406784c1211e420c843805b0e1d423e07880cf0dca423a885c4bb0f1a4fea847c6c100aa13049ce48dba0921c2a387c3b50e1d03c606784c101e2420c84686e711b65212824c9930e634cc47f740f1819e1304078911317fe442a078c2a9019e020c0458089098203c49e58ee71dca45648b880591fde2754379897d12c6463c1d883b71212066c0cc919104ea007408f81210df61cc260dc66f24e51cc6182897b0cda4efc31b80c30e620dac171847b0f011e6635e87990e1103c6067808b098205d407894bd20922ffe9e18fee97b74cc44c993b681e345648288057012203c47f7897d12ba0ec4467819904160352387c6c104ed033e5ed81750e1e4dfc5ff80cf20f20a6c14b8293211a42143d29085210e06b42418c1a97b72ffc14d8175019e1c3c9bf8bff211e0a5c1498bdaa94f1afc3854bdb82ea0154a538bdb035a4f948b84bdb841a2f6aa53d15b041a535a8a9c035294d423e02c829329952ffe0679153296e4dfc387907917fe423c0d788532115423e60b85b5107a423a5ffd08320f2421c1da81ad17fe305c1e985af1076422aa58c6cb095d454ea5b94d1019e1c3c9bf82af298a534c15791532962535e0d68bdaa9a70164a0c94c322b5534615694b7a96e420ca68908d210a05d49bf93db8f4a1b9c9ed8feea9a352dc067937f20f2420c15494d297b752cc5ed54b7a6fe1c3c067817529a2444c8858fef01f625744b294b7164608a41158b971752157444f87a1222d05de0d683b90b6a05daa6ac1ad041a52cc58b54cf8c4e1a42a16c30b28591c3e38781dd299e421c067937f02ea535414d908d0526421408a84830f4a2e5c9e88baaa9ab41e484181dd29a7530c84354cf8e1e4dfc06794cea9a303ec10694b6a99f07640ba80fb12f652cc5a794cf0c1a2ea2a67c22504622ce45cb94cd889a497aa5ac46d04291c3ea5a80cf20f2422c2d7937f0e1d531602c94c52215532e88993e5221953262da918aa22b44442d69114a98f257c96f85e6a96b4dfc06794b4a98b506488654b582ea24fc07d94b4a9870ed44be54c1971a05c45d354bf86f20492a5ec6e500b200d4a0194a6a97725944a9470f82ea19d449f8dba8e1b1c3c34b870ca973198c10b54b5975252d4a5bd4b3169d52d610686752221140e281809ea96719b410b54b1841a442aa57c3b5076e4452a56c50d09594fa69f484aca1b3018c9a240cf80c6033c00780852689172e95290d4819f172c0678175055a0a6c1579153210e43648ad45cb80c6172ca51c1d3011943468688feea8b7015ca2d541d8dce09d286ac6c10e11172e06794af0b95434699f855c8b9724fc0ba941d00c652b49a2811902ea434414b916f0b964352868c175283a528c86885cb8cea06ec2e554ad83a252b2a57c0cf127e05d4a0e82a9295b421c8b780fb295719d45d454a9a4da1252a53c50d2641529642e87e510b5528e46d908b22be50648ab54a180b25062a4fd4071fdd523602c93e58dca1e949f2548782324d12a41c71b28ff20ec42387f10d754f66312862d0a6d306e9ec8c1aa8ef227c24d50d191b6434c83a941921a1514e450849aa89b198c939544391261a4aa1ec649040550b606b93d704e9507626584cd230550667f786f328270c2ca03c963121209d2067c063019e02329f5c0590f4a1b9426693e589764f6e99889930e194f6660393d1913a126a9e5c05928f94f0e998899328cd4dfe2618174a6e319e4982535d8cbe4efa9a8c66d08f649ca9a2c197033611cc946c66d24e5172e2e78175127e132c60c40cf87b205d40e980cf022a172c845915f09064a3414d91830a721e9426680590dca2eac25d8b972662126c4c987b725024612946d15f22ae436618580570de609d44838961098612ea3d3c8410935033e06781cb03a6018c0ba82ad05261e9c845918322ae03ec02b86e721b251a41d8819f0cda14dc2668507251943663738057120e258426684ba8f4f05d433a893f09962ea407d9083268a41d2067c1d307b2) (ReplayFast.packedGroup 6 0x40cc02882a1232a00bc0b99414a8771cc445e537780aa070c819508d821a01da5ffc6ed00a203dc18a807726a609d258fc4df248d05ce02a84c9206501569bb921100aa1b9458f4055a6ee484458f84c717fe47a4360805500ca46f403090c32902516a02ac173007a01549bb921103ba0234360805517fe47a426084ed2466537c846943b132505ce9bb9211052e46f45ff91e92996453402d82af24a61b9c151919520e600cc169898911e649ec46e90c304ea0c3492b88fd132a1b04a6f8172a99741cc9bb921117fe47a415182af052e465492991bd0d861b9ca6b88f311fa49ec4ca945b2186532c91994df8f4a133438454cb80aa13b4a6554dd83a64ca2a6dc5090976502425654c7a98e12b2a51c057291150ee39891bca11b13645ff908d23d14e4603094a2a6ef4e448de86f328764ddaa6bc03305a64cb2a1dd43b0d9e4652a1dd43b054e494a9bbd43b24a64e448de94d7229a524448088fd26ee50ec9298055007609741c6884724b1535ea1d925317fe47a49c891bd00aa074c02f94d72186237448088fd054e4654a6c803b220e097401f8119070a0e340b0859d24b1536601c838b04b9535ea1d925300aa13c49c891bd2997017c031805503a62ffc8f4808d0052010401e919520e60b4c99688f324f64cc48aa83b1268616ac25f549180b60ed4a345489812203bca16543ba72246f49cec05f0dce1b04263939ca11b1e94846907328fa016486193cb28754e4614d925327220154146919529120e341c59259220e00fc0ec859d02c204648a684c700ba51f2a44c29b2912494a9c8c05527225244a64c84724a552461c29489a82650ee1469194a8271b048c95391870a496414691950d9a465414d9253232700ec263919304b94d1e1ab93470e194dde15391948e0b23f4382519391fa26549db51918af64e42600c6250d192f6e01d86cf27e20e2c4ab88b504b92c7e157925280ab491c5ff91e9163e465402a8029007e00f48839073098a163c16994d280ab491c262924700aa2c7c8ca86cf17b6494c8ca91911802046401d910727e2255c45a825d071653228c8cbdb24a646541c2829b237a00ec9f4825c9803018c8c9890112b600ec8c88957116a0974600829b237a017c379949122a930060e581d11801464e95d9191807612bc2c4858f220e072c0b04c01a4220e2c8834bdba32a1b9426886c318022f6c908870b132a4aec47e931b220e072c08c917098032ffc8f48029007e00f488390730b1e0b4c4974bdb83a21b0c14b91bd00be1344372806311fe04648c94b1f80aa491c1539253163e0a348de4b1f89a2018c02f9489220e072c08c86c111fd24be26e94d2822b4bc41f44055a29a04548618055248e16bc49791bd0536494c14686e509a2465425e86c317b524be02a8bff23d21bcca0985af098a12f208ad14d248e50ec8ca8115098224bc8de829b24a61b0c02e85af0dca4dda497c08b0982016c138943b232a2ffc8f486f318021cc4157899324a61b0c94c870924ae46440b9c52f24650456923914d163e41cc030803d011a068408a9211052e0abc20581d7237a494c88386e7022e172426885af174e363c1168172843316bc26584bc822b4534a1d9195022a24bc975927b1332535c10c9253053645548de421987b246540308bff23d23ea438186c30566086483a94cb24ad535e0308bff23d20ec41da91bd053641d492992570d86532e3c786e10e0d045608a83b129960ed4929829b2379532e1ec919500c22ffc8f48703056641d492b878f0dc213149e5411597fe04548f4543b85460a341539211237a26749294b1fa29a491c5ff91e9163e532c151828d054e48448de925300b650ec1da890525d604562418114a997532c0508bff23d2465417e82d3098a2d9aa6ac04105f9534e367932d255a12baa65cbff020a47a258fd24717fe47a4082808b098245345ff91e9299646f458f921105460abc8ca925300660b4c9f48988963f0f640da83b507a62c7aa65c0a117fe47a414b828d2422465417e81b505a62c625a7cba7164605b45a754c9855e4842a4ac44b0926517621382fea8ab250443748af915e257aa10c29524a530062e781670b9216bc8de921107a606d41da8c00a7f719b49874bff855a494c2638bfea7d31cc44794bff97fe0ab49294bff85262ffc8de53e5829611449edc64f24bd4f2e01d86c30e12265495d88fd095a4cb428482cf27c1464e8879106a3231e948f48293237a13347f7896113361b9c14f91950d861c2a8b8c03b095e09742c494948a4b24a41df451f8a3e187c29245e58b5e1bbc1dc85e4a22b1bcc02f830d293d444e01c93daa11b1b04a1a9152a10f4c7c28090798c3614d283ac32f0b971bf496a459ba22a16bca6445978b96454a08ac1b507cd03c62cd8596819f033c07881750526045206cc05d28b9033e06c80f1019e05d483a907900ba130414d8293211a4f94842507581b2532c0788065019e13040ba829b052e0a4c8469087210a1e94241870d132e266449092eb06b20c1429c86fd25aa0ec41f381b9290e41d286dc3f50925423e234849492db00d4286855b12de25b495d933127d1414602c9175061e51524aec3770749233e09280268e0b265438240d981e20a5c06c47a1a7f612ea2acc62b0c6a14da06cc17501f603620bbc6d1282d03663d0805902ea)))) (q (q (ReplayFast.packedGroup 6 0x227c201849aaa4f11bc44a8498a53f4a7c4395525844e2eb24b4c9690a21548e45093c6aa43198c93f551590c220441ba9514aa3f11a41fb8496aa3b10b417d551b884e0beaa8cc15924bd545e32e85f30d1d54564a08874aa2711ac24c55118c925332a87c81110e1543644f9504aa170dd449c54ff8cba53faa84c4430c8202aca83c13503f554162ff95038c8a1a3aa7fc5eb0d1d4dde4b989dca67342e41069140a5e30be493ac2c70e9d494e358874ea46709e419852118c924ac28f4c649040d46f623483f5092d4656029805f00ba3f6a883c05109a61bcc03c9339097941ce36794d6a067539c1c692f09f5706f4a6c88f500f51e8601d94e7255a4fd2299c04302c607bc0ff863680e7019c93a405580aa40cc01885330f4201cc02a90330a5e48cc2679377211914ce3d0807300aa40cc2979233099e14c4299937724a63eac7d488bf117a4aec47e93311fde12ec8de8697049e01a414a828f053247a48ca921129ae00bc996825d20e60b3c1c58095220e010c2568509018e07fc9478637023a009aa79c6f304e953bea6b810126954dde02a80532065494e02a903300a6494a92cc11b0705494e02a903300620154819925309aa1b9492c919526c24dda83ac06920e94dde02a903300ee01e49bb94f2a9db1b0c01788bf117a23f493d898904ba507422182bf27bd496602a903324a61354372802f00e61e842979258a99300bc080934b29f952c6334930ea85703fc03d53df8dce0144a0e946906ea4d8e22e8419863a246420c52ab8dce1b0c3d28708a4b71bcc9b15259a18648ca12bc54d04ad45363308880a187043499e4b1f806207249ef93f4938b1654a58490b80624af2478c98f076a4c52123c3d5133605ce373870a80e7091c02a903302e6430c026803100ee22f499880731fde46f2196c93912160b7a193c02d09be4fc212cc38b04b1091e12390c284af4bb4256424780aa03cc8194073a9fe494c12b807329fe494c02a9033218627148f480f5009a2c7c8ca802f29da22fc46092bb11fa23c4a739259065a45340d89503070a0e2c3679107064e091c0af432d80aa40cc0e1832ca2e31b3c8b8432d963e465486187a10dfa27148f494ff24a6540c1c59107023201ac02a9033005e013407a94ed117e23f4a73925911864bac039884124b627241d892d525a2066c19692478cd249ca58fd4ff051e494a039d4ff24a6015481990c3138a47a407a804d00e6496412b8055206600c4a7688bf11fa539ca774073834253fc92990c3138a47a44249211051e4654a818055206600c4861804d138a47a407a81a129fe494c58f8075117e23f414791950d9e535c0399072848f07dc1068483048d01cea7f925300e61b3ca774073870a01548198031218601344e291e901ea0684a7f9253163e01d446088f1117e23f495d84af095a1624284942b248e4fc48838043051e465499682cf00e64aac0b1542ba9fe532258fc0552066137c4239246864f015481980310b12167458f84ae80e727148f48055206653fc9298073229a068486180f503ee0834123848304af0a649084073834253fc92980552066430c4e291e901ea1e8437e804d1f563ea40358299242250ac96a828f060a0cb41939195005e01cc45f88c1257623f449094e724b2540c1c2838b220e073c08c924709060d4c12b82d320e6137c2578589284a10e43f4c7e90705540e02a9033005e03d40268073117e23f4a73925911864bac420925b2a0312141f4542b8762015481989c523d253fc92981a1218603d4026803100e6230c975829924220684a15542580865092a7fc6e500aa40cc26a89c523d2430c07a9422a9fb1b0ca6b54658dca135401786c327195086015933c8e671ccc16649c5a842430c02a903328ca135402a9033009a0a248ca802f1389519602a903321860134a3254f78c6e04742c35465917a4cc402a903309aa5182a0ac6c30dc21e3c38294d6a4af00ac02694648f4353dc92b941524a61b843d083d513360ebaa7dc119073605823d0c0552066014ca7b805520661e84839802b28d553e601586e102061e349c6d38d00ed53de02a9033282a138492947a1a82a494c02a903309c21e82a7ac509095953ce08591e8a86f193c28d510b87aa266c86a49c581e601da3d0c0552066014c92b941524a61b844e28029008a010c8ca91070d821e8402a903300a6442c1ea9436a217505492992570f16496c3c791e90f061b0448388fb29b2262490882cf09220dc41488305283a46f24e2c0552066495ca0a92530dc2271486194f301e64cf24e2d25700aa40cc029941524a61b8425d910b2466025402a903300a6495ca0a92530dc2258c4b088c7133653cc03b80790216070c0d581b7047e09040e291e924224534883924700ce04644e292590d7e1c243c5925b0d1212445668acf004d53ce02a80312065442e02a903300a6495ca0a92530d82442a9bbc29d26ee4842a78c52d0c6d442e370910aa82b0154819941523d2042c02a90330992495ca0a91e929e244548de54f1a4ae1bac02a9033051e4d8c8ca54ef851e46529fbc6ed27ed539e1c694e6a9db015481994eb899201daa74c6cf0959539e366825ca95b1b3ca5654e58dd600ac081933ca9c70ddc1e854e184ba4bc697883e4a997163ca69548182324c3aa0ac2ab24224ddc14a91bd00aa) (q (ReplayFast.packedGroup 6 0x148472d8ea30a1e0b5c390c1f91891148631186350a460954210843305fe011c020802904ca148416b81ef0a1e1b1c4dc8cdf189233ac4d2830d25ca12b425881351d1a37dc14784e11d3514863c48727008237bc36385211c820a3c72986e12bd9148618686ed00a225dc13a4255884210cc17f863503e610a431181f50a4257ec126825528b6009c2918a3f22160b5cafa8e5b1c8257cc1998789061a394c54d82a70e4237bc2648a92a217188c31a8523086607bc2148e571f42442c1998f0d061a2a5c0558a42a2171bac01a828d051e38847c781010992014c03b878f221528fe210843305fe57ec0fa81f3049a009c352826f03de10a40f88a5b147e49ac1118a78abf71484210843305fe07cc21481f52bf6582caf896050666093c5448026ac0b57c40fa81f114e65824b028fa1061e03a473e560994e607d40f88e5b061e03a471a55f1ac1257c472b560b8c6a188c291560985a60b5c7744e819d020c3c1858f109d0318d431586230c6239bc1868e80ac0f07d40f880e8abf7108421982ff0c6a188c79995fb1c891486210843305fe18d431185211e663914a2d95fb8a463b6416c9604a8b73914799842108660bfc31a81f303de188c0fa824d004e148c2878a7f149e0294502479f898e132479682a71c0d1486210843305fe18d431195fb28b614843cf85232c0e390471a80572832131c2648e53054e37bab03c2d72c091e7e214842108660bfcafd85210662516c31a86230f3e0b5c29196058a1e58123cfce411c6a38f418582d514e51486a2d842108660bfc31a86230a5e1484297879f05ae58223cfc52f1c9a1e7cb038e3d05aa5826b019604ac0f14bc0f981f503e20934013960315ea1dc4074560583e607d453e8a7f004d580e285850f1c99516e210843305fe57ec0f981f528b6009c210843305fe3c341268ee91cae0b4c31a862320e6148c4798a7d24f614347b586f300be580aa2dc42108660bfcafd8f0d1cae18d43118523006a1bcc02f945b1dd20b4c3678a7f265a14344798f6b24f6580e46e852f1cf9516e78686f3006a516c7c782a71c420404afec4c92679516e786805f0de6131ca2d89610975516e02f86f303ea07c4483945b04ea39f418280e8abf718d40f9862303ea093c01385232bf6395c01a95fd1dd20a341478e212c033e3c08084e12bff1b9499e55fd83de0b4c53f8a3f014e27c2afdc6230c6a148cafd95f48e0b1c144c455fb85aa2a22afcc98911fa265438355f5abea0b5cafbc50f14fd57d60f981ef1c7a1b1c145828d051e392c6f78e5300621384029879b0dca1c244ca899b25760f5425780790b1206840de815d1c6d57ce72d8e570d7a3914720805f098e4a62539c1f303ea29d45398026abe30b5471e55ef8dc2131c14694311bdd57b60148041008e37bc71b84e10e12266c1ea95ed037a0a2c72555ed80a601e2457c5ad115e5032618c245186157ae13c83f905711d063a087470d7557a625085c4abcf1b5c2cf55e584a2093c19855e38c9a027404a86370846081aaf0c23d04862c52aefc18d0322009aaeec3a32b81576e24f851aabb311cc3348193261d369e32886531b4d575e3348183042d57563348183261d574e2f795baaba330c4ae7cb37044a2d32618c23b045e30c2ae6c4c9202901f63dc807ca4cb499438445b98b7218daae5c65d0be61a32ae4c84323d5571e40f84752b8b19ac44055c38d62201aae0c6db04dd0ce640e866711010cd619c8427066956fe0a6917ca8031144a0055bd8ede56d2addc14d0b4156e60c381e4ab6f198444995b588f2220aad9c649250d56c623788992b3d514e1b79452ab5f102cad555ad8b060492ad5c36f27a14a8623592a0ab53227ca8b55a788d61134ad1c40f2b455696207957aab47227c24b55a1867a5492938c65b08ce204493855578c92113492f846f11321984aab8496ab3f11242008496ab3b0d0c15f873901560b7aacdc75d2b33119c32d8872ab2f198434755958a0e027aa00c14b04011aae3559400ab270474ac8c7eb0b0d563e1e1806b25a156361a19536ab17112424b527182e221d4938821092ab22644aa558988d6561e2018496ab0b207c440558390c23712ac0c89d2a3d55fe80880f3215555f632493c6a9ff19149e346158c8a53fa288c5110c2a19eaabdc44d092d55e61b7849aaaef0d8c24c5575857e0d0c16f55738cc2224c347556b8c9255aaab8c65d0d2155be14193a68e871d243a186baaadb116c438556b91364f1aab4c60d113615ac34950db88d2436aa92c40f28ed3316a928cc4aacf4ddc2db4969a53e1ebc30a89691369559612f83790749558e12f83a4aac31d74439555f86ee0ea2aaec27f07995496a92822d1759556e95a83beaa4b54946c955598c92273c92f8043016204fc013555783b61a3a97cc00b002e19742fa85c525f20782aaac64924bd554e32f856b0d1955463b88332aa9f15fc092552f8c9254baaa6c40b2a9701fc0f25547881e125aa92d5252a8e2eb2aa4c14b0751551e1178dbeaa8b097c1d3551388960d7ca8955438af61712aa0c36d2a7f2274a9ec40f09355496a928bad044231f2a9dc65d0bea1a3aa9cc5f5263954de3ae929eaa6b01fc15d55338b0e14ca929c6a324a55496a9295318c92227ca97c60d2a5b197c34755238c92548aa92d525183954ae44e8498aa53) (ReplayFast.packedGroup 6 0x157e8a9895312ca143426c8107044a157a024ce4504aa18d40f9862303ea012466f80270f3e3c9428e850d09862b7c6b28f2909e2381c0818a049acb1acc3688d650f921d3a6b2c5cf1e4a18ac3118f450d1619cc579479f9c8a07d40f9804919be009c01a86b304aa1b4421984210f961e7c79484c51aca0be476c87530d9e1424256894f12ae4cc44638faf1c0e435c7518f41107a3c7a7d7c1f109de3312751c05319c135967948035098a0a3c15282a71df23c7c703805f12da33860e480788f3f1f2c35986d108661084214842f09d620ec4298f411e3e1d4417c828f0f3e3be41e783b71569337e12a824d084210cc17c86b50da21c7c3a84c53876e2a7a61fc1f303ea51124b6c4df117e22f495d9331281e435c79e882f1e811f963da94168f231b4421786310f223ce4396947e8f2325b43c8884d1e89012601482550da210cc2108d651e5201243da872d0fca381c020803f05f23b6474887530d9e163c28484b112ae22d415794d91e3d1f9602486f504aa1b4400880130e5a1aec6b28f291c8a137c66f805309be22fc45e92bb2662503ca068f3d0fca3d02024cd651e5239146298e0709be0124792850d19c23a440df8c3f2225338608184df005207c40238ed9295a255c463942b00ee06840e481b300a23c7c75a958f1df101266b28f2918a6381c26f802904aa391421984210f96012402382f91db21b3c66f88bf257653442564cdf9e520714a1540499aca3ca46298e0709be00a4722843308523a4402481bf285622fc95d83270d2e0a3c1998cde98a735947948e45086610843118631008200fc17c8e910b42163c14d8f39086607bc2148ef90666581c739831519c2314c0528b769acb00a4722843308523a8c36f86f50df20ccc66f8e07007e359266fccdf2bf93a8e01480110026095421786311d46011c76c82490d9e399c79c88471076214ca418f3d1e823c7c39287e30dd2539c34ec8b50d393e0e26084eb29ca3c92751c2551cce359679c8e91084218ac2148623085e18c4423884d1076214c79e85a71e8a220c7a08f1f07521654435838f1ac9399e0088013085e18c4676c72d2905337e0fa81f101d603a47394b6983e610a421781f1032e067c0ea83ce925f16b488345218f0a1c1a12ac5211c8a3ccc12a86c70a1e24bc16c8b691db130fe4ab88c728552da60208e0700521324256894f12ae49ec46380471d22010470381f1285606840d281bd1d6a3c7c9ea828b0762455477c492f8c4618d429185211c8a3ccc287842108660bfc685452184aa00a4210843305fe18d431185211cae148c61f8e21008200fcaf88ee91d3e337c5b48f6b09de13b47c78f7f0b1e24ba5b4c1090a1a2da266fccdf1cfa33b47b5850d1a0f130c6804ced886607bc21496070a5e0ccc6768c4796ce311c0538d0099db131c14d8f8e99bf00fc74f81ef01de07e45974c9d83e2331261fc52104aa00a472b8c3f2c01312608095fe987f13244608ee9187e22f49988fef051e3c3261fc101134b014c03b48c1820241cc47d83d500a653aa056c09101de02b2290c42108660bfc12a8521134a23024cfc6890931230646082d7133d230601486350c4637bc020803f0a4657c471e8c3f1ca623046249603108e38dc31186311c9e16842c78d06989338dc311863109de1efc42088471cce393c2d0879d098a163c6db48c19c6e38f42108623085e18c472f83ad0b4e230261fc6c70f36262447e8995098e1b943844a9ba89212b24d2c9a50a4209546248e35099200a407a8a9b1ca6014c03b88bf257623f464e8e3d0d9230fa64ec029008e38dc3638327138a393c4238e5e989300a45f38a9b1ca614bc72684cf00a601dc99e88bf0d2e1bcc47e8e41051e30feaf8932d1c792f9e087852f1c992a6e029879b0d7a1354372938c947f0e3467749af890a33f24d2c2d7084210cc17f899f8a1e18d431185231a15247e256934900ed23062ca839119d9148629082551182108421982ff060a247c31a86230a4626944d787270f1228fc6f789b9133e269ca1f4a3f8082041471e49af9c4a010477649a58d8e00a40f782d5265a23cc47d89a725ca26bc72d8e250a1e00fc62489a50961247e0148a9b0f1228fc6f780412be238f43638357265a23f448f4a9b8c6a188c72d82d70a46143c5b448c18a420c1412a8029118257c454d86c9265a23cc47b89a712422f9c1ab879b0f121e747c98e5b1f5e014ca7784d3109a3e0a5f3c3050202396c4d7c7270f1250fa460c43308521484199830504aa23040808e5b09921c9c3c486eb00a61d8425d8961135d230602383050052014c5f384c90f1201dc45f88bd11824aec998892106ae0b5c71b86c7064e27147278e5f2bde211c7294be7860a396c16b828f1f261e6c2709346947f1e2416b8a3e953757c471e8eed02021e2451fc357123e14f44dc473b91ee268c39d4521884210cc17f82550a4228fcaf88a9b1c7a1b243c4802903de07c499688f71242581c71a830f187e327411083569537188c31a82550a46108421982ff0a4228fcaf88a9b04b623dc4d189b8953707d40f8850f19be0c3c0748e6c947f57c477686c91cb6096c47d92e5147d1c860f78720947f396c014863503de188c291850f189212b425884c91c4a00fc4d2c0851d4604bc5f3452184aa108421982ff0c6a07bc31180470a46))) (q (ReplayFast.packedGroup 6 0x18d43118e77145604ac28e84c3021207bc824808916cf2e9459c80ab16cd412608481f303ea009c82482d313dd412608481f503e23b943d280e90ee2283a095c2550e5a10842198d5505f21b440954e778c6a18ac7208e3d1cee394c25585349cef133482492aa9acb156435984210866355417c82550d4a18d4311851d0ea610a4aa896069aab18d43158537020218d4311851d014601246aa8e4109863592518ca3114aa087c5344d658de6017c0fa81f101d20c14a4f4d5583ea07cc1268041004e04242868a048203393402481050201340617c87528fcb131c66241019e02028c0fa81f1020203a418287e50de6017c13a8907054e25847b384c71fdd1f96379805f1c9a01240ba8275120223f483941019e0239340518049086607cc210842903ea0cc473b830b13ea27cc013804105f205d407ac2d316bd028e12a804901ea040405186d10c6a188c28e87e5145512ae36884aa95b701dc45f92bb283612b22adc7950ab512ae396812b8f6a1d42051c63503e607bc31181f51ca638747b3802b1aca133c029850d1a020b4c772824d0a3a13dc63c8adb15be028c01380471d3604ac45f807682574aec454812b095534067298e1d1ece35942868053099e00ac31a81f303de188c0fa94031dca093428e84f718f2340456f8027008e09ac74d8d55025a04d403a93490955500e02984cf0056506ca7748c189b623029d2c2f90d4139be368842f0c621cb435d8849107a1fc24d7c07726a64fda460d073255a52b2080c0f5135e012472988c11f261bac70e8101005657f24d7c9af11824e9268bce411e22273473749af884210cc4d782f9118210a41478be78666581a4d7c049135e042c4608255135e345c2b087cb009210cc2148be706660a64a0194309ec3120c2448f60a86313246818b96a8071084214849297cf2f9c210842926e54e9631a862b0a7d2f9e12a87cb00922dee5bd8b6b16ca0d0c5cf4b6b867e0d1c5b54b7b96be2f9c5bd4d1784aa1f2c3504be7869a2dca51fc6eb267926be4608e251bde01242198429135e380c19986ed2c0e528c6f949af8092230412a86d10f9637bc3a881f503e61ad43598027147e389414c8def00920a3c6ff82d3108226ba51fcbe705320a3c7068e29084210bc6ff83a705a628fa5f3ce290d96389421984210852188c21786311c060ccc18696071be6015c68b8047054a37dc2d383a917ce383268bce031bfe535c93e93f697cf16541c78d16935f383421084291c6212543c989ae923f49f413a48c184aa1cb43dc891f11821b443a84ab1805e00ac71e48c184aa247c07a80491ca638740158ab111823b92558c72d15621b645f3807ca71b011caee4be783e21584662491f84aa03d4024843308420be45f3938d1ca61cb4558891f03e213e4662533b80a64cec86b491f8db20404015891f283e3e6a48fc053020200ac3dc872d10623e5c365874f0a12247a504ca090ba2281a9c6c04901ea0954396842108660be455881f503e60934130802718931c8c5764be7809203d412a872d084210cc17c8ab11c3a1c8c64e4ab1849a1084214842f0c62132470e84c50dea0a3c70b82a5109a20eca418e031c1a0f3c24a8e311c5a0edc2428ab08abf14243ab40f5898e157c0248c4900922f9c07a8e5a97cf012437092fd13264cc4a1840f5806257fc5f380f4989300ac624534789ee3312885c8bf2576454a828c32f1da93ebe37285969acb043c0808e4c99bf014ca3240f581ea040471a4a2b8c6a18ac29a455f809237bc2af8e25139a37cc5158e249827017c94c4a2b8dc21c0c0f981f503e24bf44c99331097612dc02e85ab1bf6065c0cf95eb01d1273604880ef20a1157e12a855f0f6e37bc38180490c6a188c4b88e110a3a1e9428684f71b65157e6f780491c62157c70889718a5e51f402c8df28abf1e8c8a9850d021251221cec053097906a60f981ef008e0572024ce4500923cb42af81a91e3e0e7470384e9039250ac1ea899b0dca4c621cec04903520e744adc24d049e0aca1cec55f0352256c78f84210852124c1ce495b80923cb42af84dd19390e760e381f303ea022c1ce8089004d0e760f781f1143228741118a24835310442af81f303e206a40cb8195078e18c42e793cc8353157c75a895b0b9e07cc311863103ea0e7474885a10b1e06a45168a2b004d0e760f981ef0c4618c40ae839d02b5256e2af80491d6a173c796862b0c621b9426880d90b8a256c95d89711c0e13e44e64971807e25c4748455f80923cb426380491e5a157c36080291e52391431a81ef0c463594020803f19be3b647488f250a3a454c2868957116a097498d8f1f03ba304c096808918f1304e0448c129acb0124796855f0052391470380531aca51aa79ec6e30e1535961ea899b28cd157e794855f00923cb42638cdf1c0e014c37286c11c8a00d46b28589280612ba6b2cf290abe01247968e451aca3cf479484c719be381c02986e5006a03fc03b83d51336529a6b2cf2d0d82391401a81f303de131c4258f1f19be381c95e81a1037a05747484cdf83e213b4662479f83e607d435b93a48abf09540248f2d03ea07cc2af80270d4e1ad42108433049a0be41278ef90dce3c9472286350c46147426c85970f061d4a2afcf2500923cb472282550c6a07bc31181f10d4a1acc28e850d149e298c2af87830e9d) (q (ReplayFast.packedGroup 6 0x2d8a1a9c049011237cc0348101022e38846f78e0300ce37ec6ff82b104b623cc93d9155077a20f47164117820201240448df300d2380c0338e07086610a41cd83531c4a0ccc1868793022e20d47184353820201240448df30b2e019c6fd80691c0638344c7890712c21bcc02584bf0b5e0d4c70b439b820201240448df300d2380c37980671bf637bc703807d009618ac214842f0c620f5c1698dff054a38341e683b50f921ed41cd8e170b8a16bc6c247c99c06381c21984291c4a0ccc18689b11a3e12143e48e308e431f2c29a45978032006c37a8e6e87af040402480891be6019c6fd80691c06381c03e804b0c5618c41ab8e250f6a0e6c70b85c50b5e2ef21cdc10106a601221abc30d1ab24fda1a9c019003610bc31886f519d9040602480891be601a470186f31bde381c70e81011c221e9412cc4cd0b2d040602480891be601a47018e0700fa37bc080830d0a5e3892080cdf300d2381c70e81010571045e6fd8e030c5610a421786311c5a0f5c2e685b5077a346a080cdf300d2380c02586f304ea240c49081011c42240447e94fd1bfe1b640338dfb001607bc08b82cf04de10141cd8df703f2068c58a41179be601a4701804b0de609d4481892100ce37ec0f781f106ae0d4c3d287a308fe3844718872104be045c596823d046a2d5c58b92f90d122d542d78e16822f088c11484111629040616b879b06ad022606586350c5614dc0448e0713c60c3c71281011c2e37bc0488117051e38742638970822f01240358dfb1bde381c025800b0c6a10cc2108623085e0be46ff82d30066045c6fb82591c1a0aec42384ab1c520e9c7108523071a143c675425983e607bc0ed829902ba38742c484c729a5045e01982d30492045c45288f329fa096470e82991c19278e024808904f60124044806b1bf601f40f8879f841a2d22080c07d0092040403580898112380a080c5cf0c5618c40f88dfb0147171410685af16a902260248e070de637bc048807d009650b203ec04900fa391407f80ed1c0e0184739407d8216041407c8def00c238d2024c07d01460124045842103de10a40f8808909262f22044c07d0146012404581ef03e210345e4407d81460124045808903e607bc0fa81f100fa009c4f589e7043e278a03ec0a30092022c0f781f113ca27a410f89ec809309540518433084210a403e810105f2098c1308745049a0a8c61f879f0d760124249899e8093095405184210866040417c8261187e098c126879f00fa1d1435d82a3054e1d2c024842909262a5457583511589040612a80a3009207cc21481f50202093436c8041054e09bc0138a4124d629cc54ac1051aa929ce562834b14f52906214926b133f07bc0f889e913da088c4ff410181460404024842103de10a40f88a73020a2a541698a41007e021474481f9165a2c54115822903762cfc59b899f1dc129060f88cc500920b4c5208a97014529060518101086610a4b03852f06660a6c5204a97820a07c46628e6d152e13147704a9783de07c44bc94dd1d123ab40fc820d16592a560f981ef03ea07c44f78b47165e27c4013821f010a2c62549c03b0d9e38dc8394a73809207c46628a932c0e38d407c8a729527028c2198429152a2a4c1994a958146040421984290a5e0cc4549c29b1aa929ce12a80a30202012421084292c0e38d4539830f0616396c72087b9052e2a462498b7a94e707cc0f781f503e227d45988b4913e6087c0138085163529062638ee48e4307bc0f88b65168e088c597407d8202095439087b90f9a028c03e80491482108421481ef03e2021424c8635086618ac29f960706660a5c7b08bc9148757445ce4a418ad60402390c255084210cc051807d00824e92095c4c70e4101f60f981f500fa1a94353802680fb09540518101086607cc21081f51482009c359807d0f960a9c680407d952207d40f98a41004e1acc12a80a3020201242108429025601f43a987cd14860a5c146849514e60b4c7728edd1dea131c53cc485158929ce7b08a78948710cc0f784290666581c7408a4314e602ac54b412b952207d40f98a41004e09540518101009210cc21082f9051a0a8c5498f090de6017c095852f291239e2095c635086618ac214812a952710cc2148a950666581c74084c715252a5621984290f7214bc19884c7084210a45758a93068e124c5624a9183ea07cc52080270d6609540518101086610840f88a9505f20a9c5484a9583e21d4c3e58a918fca394a520c25502020124219842103de10a4126824f0d6a0be43a9807d0f960cccb038e8114e62a445208a95015635562638e52988316bc57c4721898a3dea095c3332c0e14fa080c0a302023554095829b1ecd04ae0518101049e35543608e4d04aa28ac39686350c461474024843303e610840fa8297051a0be4095817529ae23f44ca8721004e1a943a984c70dca1e0c86a472182ea3d2c21081ef085e00fc74b83a50e420e2c62080a716c1355605181010092355414d828d1aca3b94286803505a61b3c99684c31c6f4ab42564d658f4a13647d74d558146040402481f105360a5c1468e531c9638f426c8d55011233126aac03b0d8213640f981ef0dca537c4ca92bb11fa12bc12e931b0b120e140b18e3682573934169817482133b541858e6c820318d431585371aca10842198d5505f20404051804904aa) (ReplayFast.packedGroup 6 0x536a03dc6350c562a5429a406d818a0b3c4c49333097500ae024807d009601b403489cd099201ec77c8e41005601dc1ea899b177901ee024806d00d2273426489af00ce012c03e86e7105200ac7228e3b00f6396c60993550d7e392c4198e5e90531b9c41449af8092012c03e8f2d1ca63c247c9802b135d2736036852f13992ac61828274939b0124036806900fa27345588e531e1200aca144ab1939a01f43729422939b133c26a8f6680f7394c71d8e411cc613544c8406d8092012c03e806d09aa1b944e6806b28421b9426a8e3526c201ea4e6c4d50092012c4e6802b1c8a38d4a0c8e40939b1b9426a882980fa4cf2413c6c1095901b6024804b00fa3cb47298e790056132403b88bd24f601b4761806b1e121bcc4d6406d80ea3cb473c8e53009213244e68f930e5a01f4025802b00ee22f4466933101222ac436c801b00de18d4315816727ce01b47cd86fd26ae345c18288270f7214da413c72d0c6a18ac3c0874f0a6e158441488272982035243bc72d10ee1edc3c04d178992012c0158077117a2334a4c4d0184f60cc2558c07d15621324aff804900fa012c55884c900ee22fc47e8f2d1dca41cc7294ced9cda45d47764bbd9e124bf4788407b80f6495c5de4c418e9e158429b4c3f9a2e3be2459c8b328092ef60d58e3a9707130c7b34321864214fa5b1cb63044608c452a4b63949608945674b5583de07c45aa4b6194c228f411e8a6896ab2d54530823914792d56110822d14952a5e0f781f11862045a54ac51926d929ce0f781f1141626c6529822114cd25c65e48970930f14743504971a64a2c521d1c1f303ea1acc35a802683d318d43159322820718d4315932300910406354875080eb07a40808f6b020638842778f8f00ea3ba436784c1286a07a40808f6b020638842778f8f09da3dfc03a8ee90d9e00ec26081f303de12bc9f885891d3e00fc0b183852325040e02980751dd200ec0f484c103de07c40818f7f074601e403b89870c1207a21d1c1e902023dac0818f7f09d63e3c12ac6e50353014c12a410380a601d4774803b03d213040d48ec7036601e40f4806f0b9e13e426088bf117a4aec998940f21ae040a0d4c1e900de173c27c805300ea3ba401d84c10352496c03b891f1e1a22fc167806b25760a544d88048835307a403785cf09f203cc73e80670352014c0f484c1052a3c343798a72835301d40f481011ed610cc21081ef05f601242b080c481d7071403c40758352010471081e902023dac02980751efe13ac7c786e501d6095654b88bc81d707a40808f6b00ea3dfc2758f8f01d606a40208e2100a600a40dfc4c100ed03ae0d480411c42002c02282551cae03ac54a8e7c80eb06a40208e2100a6011c74f80451cae00a40f484c1037e0e8c07f8074874706a40f480410b9e13e40238e9f0b1e38840df80530052130445f92bb138a0e8c7d241a983d213040808f6b03523e3c27784eb1c423dfc0188053054a3d4c14781c900f250ec78643a3905e22bc02a41a9849a07a40808f6b03e618ac311863103ea25c471084ed1efe0e8c7d2859f0b1a2d540d480810396009c76395e918812d560808f6b03d225c471084ed1efe1b945aa43a383d204047b589711c421b942768f7f07462d568878e9e874707cc0f783a30116056a4b8c9710dca014c01881e909822d5445e946a96ab014c54bd33113c525c60f481011ed607bc0fa8e570ac203020f4c1f1198a25c40f4800b00c2018c73e84c7098a3e3c7bf82a71d8e10cc21081ef03ea2a5c72b80bf165f0ab417d4a9783e610840f7842f152e3a7c0ec815d02b6167442983a6952f03b410681ef03e207e45964a9583ea07c407483210dca131c786805f14e707d40f880e9060a0c8425d94071e19290e5b080ab170507a60f48f8f148307c43f249e3899212ea4d8c03103de031428484c929d107a60f88cc503d225c62648e2087af4bb4a7441e9886610840f781f5054e0ab402482fb007a02fa081cfa5105e3ea2080c5410c4618d428d83d71cfa040c77481011cae07a49b682cf007a388407b84db009a247e36788c180764d2c9964597923e4cb21ebc3d71e6615042cb80691e1a15041eb8f330b2e018471084cf02063ba401786f32185165e31a862b03ea07c407483250a690f5e08181011cae15042198421067a0bec0f4c63503de188c28d80c48207040472b80450a82188c31a851b26d9040605085971cfa07a408181011e1a01a4144825482070f5c26d8e20820307a41eb8e210206165c73e8541014223047c7810105420952080c05104e2019c152810091830f5c710810300560144885807683d30f5c710802b0206165c6f481e91dd223047c784e70d8625c4786805129f201dca6494ec92e30f5c71088c11f1e139c2cb8e7d014201a412a82911ea6070c885942a91833ba41eb8e210056040c26d88c1295a3ccc4ab8295118e3c343e4c05100ed0f5e2cb8e7d014201841eb8255064a0c847d08f0d0f922296376878d04b11f261568f8e8b2f032c2a0855887af07d40f8806101d1045e0f781f1022e07bc0f88a428737243c4a443538bb605b475f4117822e2cb41188b3e822f08f41118b5682033c347638f531ed61bcc2679354811301240448df300d2380c0338dfb02020d4c1528e0d076a37bc70381171c420b5c210843305fe10bc21483cd00fa))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac31880630b8a07c45ba8b79169201fc1a98b1a8c6b040c02480751a022a320f4c1f503de02fc167936d0a1212aa081c07516be2a5408181e90bcb4db403a81f503de02fc167850916d21d2c03d812b123e2b6c77284ab8d9e25b20f4cb5f00ea2a540f4410396be01d454a81031a0228aa081c07b00ea2d7c54a8b6903ea07bc157829b03e6108431584290c4610bc31881f1011a068408180270956210441a859f074e170c1e78163033e078a255c421085212541d1cb55133d040e03d84210c5610a431183a30d16125408143a380ea07bc3a58b6900f607cc210862b0852188c217863103e2210441a859f074e170c1e78163033e15649c98305074618d42558eb11d9e3afc75c84c528a112ae2f284aa8c6b2acc4fc8553157917961da83bd1eb912ae7828efd1e2e3a3426585e482072a5c53940d3811a0774159407b80f6040c520407b80f600ac03a8f2d1c3a2d7c2558a950f220124729806500c2018c7848e791d861bcc048820d01a512ae03d810303e22e0c662410380f618d431584c109561c842768b5f02063cb45de8f090a6e2f9e31a862b193a14d25decbbd03ea07c402f94a11cf235940744bbd80ca018478494a11cf12d7e005803d0091040e0818b5e96d307bc0fa8b68820701d40f781f502062da617b80be96bf040c26086350c56247c9918adb83de07d40608509017e0b3c31a81f30c5607c456d80270d8225b40ba86e529be1e944c98a1113aa4e4c39890510a692b6e0f8824f0ab24e4c1828a910d8625b2548ced5137f017c68d496d807625b248fced900762da2390c07b0056387427b86e50056022426086c100ea14640f78a95018a01141678dff137e20a2255c4c100f600ac03a84ab0e42381c70e8e0300be247c3dc92611c49247e390807b09ed1c86390808300911c863908074895701d4255806500921c8601e874a89571e0c260807b005601d40f780891c3a1b9427b85190e96031402290d5059e37fc4ca88fd105101ee391807a822f1214569407b80561084214842f00f60a3c423829b053221341d38e071c5237fc7188e0d092a0e342428d5080f71c8403a86d1084218ac214862300f61cb437a8e671a0212ac423804905ee20ec42688530e9e220424a82b10a321e0404694dd060a1a440d083a3022e4dc47a241178c4618ac3488111022d0e8e78081751eea3d2c75e8f710dde4c5a03dc721005610cc214833315b60e8c005804b123e0184740807b152201f4219842116be0a9c17c4a9180fa108421482cf055e2a4203dc0750746002c03d49d582ea03f4736491f805601d40f781f50112389470193f7123e240428c88fd018e0b3c17b8dff105300ec367932c874701241d1803d10510e8e03a80490e421b4401583a3109a1d3c28c89d495b718d43158e071a2e2a3631a862b00c214fa4eacbe7151a3c9479c8ef91ce6017c26189d4951b2f9c2198429066601240f9842103ea247c740803d09320abc7b08a8d151e009a390c0750f6a18d43158720923f38447128e03098644523a5c1ef03ea02fc3a580c0805713240154791952a01f21ebc6d10e9d00ae0188bbd00ea30fc54a8a2b187e1e4403a802b0da218ac39687b50e9e1d442848519059e0bdc56d93bf193a247c08783d71e01247e029891e993b07d40f8832f00d203a256dc05300de518c0878ada9883006c9af4c3f80ea00ac64e8c3f18821b4439687b50e9e14bc9974c418da21cb43da86350c56310261fc05300fa01dc45e933124f61e440158d1f187e4cf434b86eb1cb653bc1478cec9a3f01f402480691a3d30fe61f8e8129e5347ea14933d0dd63c42680c01900361b4421984290e5a1ed437a86bb1ab21e0468f852f1a0135663158429085e18c440a888110821fc268fc6350c5635643c047918f22347a5b4c07503de07d406080bf0a120b3c17b8ed90d9e25b625692ad26591e460158de9107625b431a862b0a6a014c2648de912da3c940188def16d23d043778791267a07c407b8e73065e4e4a5b4cf410dde07cc0f88ef913223ad45b485ab0bf212f40ca8963076224248aa4def9e8237bc07b8e7300d2019c77c89911d6937bea0f8f408f2300ac6f4896d1e4a01d42648053009201f4722801b00323e0c79c86f50f2137a64b6806f09e93566072853692db01d45de84c90056347c2758a951e5200c4029807d12da01da68fc4c919392ef6264800b0092010c68f8e91008a3b6401480750056014c6aa8f1f05322ef46ac4d65860a346a6accef91e722f9c4ea8e729aab27340de93e311f5347e68f802b099218d431581f10a6a10842148cc50216159c08b8499109e124a68fc0750056002c5de80489a371bcca4f48298016012402288289a2f14fc5f3c43308522f9a5dec6d10e5a1ed43a780bb0ea1273636794d8935f26bc58e812f166526be09a8131162920a642982b080571324015406d849a0114013402b80da00ac796806f00ea07bc0fa81f110523b9417b8045018e14649a3482980a620a40218e9b02161b3c029803100ee3eac45f8f4f257627149f88f9710963dea414c6cf006201d40f781f5105201dc48f88bf059e4aeca7a80c69053043c54a8f6680db00ac0368031021657fa036c053006201d40f781f500da030454a80bf0a123c9416782f726423b644ab88b5131101b637281ef008a3b6403686c10dca) (q (ReplayFast.packedGroup 6 0x442e0f381df0bf6067a736c0b105e239b401350c385860d7417d49698a9a0d24232875d12d1420e9c9800b26dd41460bf94b2a093018403283309f5f0614ab74fabaa3612527d4c46d092d3e9637e87809f43189c7cdc0b1013d3e5e73e94b2960b160440b87ff16093e4e3a18e530d753e3e408816f1fd13e0e37f885a9eff032441c8e1c9ef717ec2e44f758cda3dc6987806724e53dae2278155016e08027b3d26f15793d8673e82149ebb186c30f853e9ea7018c0ca431187660c427a7c42d05f13d2e01e808c9c8b19947224f4593ae2af27a0c00d01d1220e2c386368e4319ac3f4872111053b3e3558ece872b0e5421c431188ba0edc18894549d7b19b49878ebd24e509ae227826b02aa0e9279cc5fb03c93cce031819a9e5b00f417c4f2988de125a792c43900ce4c4a78fc26d123d3c5e007819a9e230da49354f0d86d2126a784c2bb05663c16032938a8b9701942e54f01807e0eaa77ec18f2ab9095e367803b04ad3be640f89f29deb195c68f4eed816e0be2774c5d52515203e406880f24c93b96772819a938f19bc23d89c69dcb0de408c83a49dc310941bc8edd9cfa49ca76cd0750a693b562fd818303c53b3e37d882a9d8f183c09c4ec38e3a13ea75fc7391b993af60bc8e7c9d73200c13383aa9d6b2c2458380c913e61dcc33942cb8596394a722ce450b893ac628287730e693ab613283a49d4709941d54e9f884e0c0220bc76d082d3a6e0a783a4827b018403381e082731c8c42e4003827a000c09c4e9784a639421ddc867058e10e218cc3bb06313a460bf949a9d1b09b440183aa9d13174c94547d98e3e1f62740c1792a9d39f607193aa9cf3059433944178cd6220a1e0c0e528bd0c5e18b84170781397e0708e5e9cef09ac0a783aa9ce746bc89f83b523f939be12f82b69cdb0acc03282ba921f243c4714d1d9a3a03346584e6ba726002c9c74e678cde49fa39ed2b70e79398e0a28155004d306e39682fa938f271c0348c1a9a6f0d141a88d369cbf036c0134e5ba61e4a440cd4b0586f61fc2459c8b313892c0e5818b050d75395e40e92fe9ca7141439a4e5186f2009a727c71d0fb139360a280269c9715dc2db4e458c5a14d2720d25f040e010c0614e3d840e497c021938e9c7722444cf433788f20cda71bc37b087138d624f85349c5b01ac4e34e29803a066a712c7eb0d753886335887c859b026c1664e1d8cde11ec4424e118ef61aea5a7c64d169d13f6307808b09f9383630295ba9c0f1dbc1b087da9c0711cc21c4bbd88a22ef26ffc62d0a35054e0a985a49bf71aec4118285079d208e40c88230d751d963b287690d751dae228925e8ecf1d9c3b586ba9bef1194ac642578aa6095a515c88b145518ae263862a9be707bcaf14ce180a233826f7c4d31d4537a6269933a9b771b94a6f4d6589ba420a6acc4c728f91d5600687549a3f1194ab04a738ca229ca084c22702111afe35f8f3c82071b340814b6b868a2daa4f1c05313c5346e2bd95d29a2f0914af04d0188a25522676c44f2a89327601d94d291bb015c46e4b5f86ba2d7a438c65b10e12af62308abc8c2f197c30b47e98cd61fa254bc671152d30fe01d94e890ef1bec43b4be780be53ca5efc4df281d271601c89c4977b1934a8c4ba780ba4f9a5c1c46d28992de63c486eb061e1c9c3b0498383de260a5bac44d040918d63368a908ab31b6431a4397872e15625b4c46d2ba92d7e23c877b04fa4a725aac6630c021a3a5a7d25f040e0254966487188ce21c256dc279274d2af632b950e952b198423a8880952311dc073821c951b114caac418188e60ddc0c083ef103e0f4249cce511c9e18da30bc6470ac61a2a1ddd26f10e621bc30b83bb127129ce2e8928a948311c49194a2b88b61d741a3929e93e719bc23d888093ab060423983cc933f1db4064496da4e6331248fc44f2a3a55123f4c779103621f23c8c5ad20fd1d2e034938a8e431dcc35d4673903650ba31ac04505ee09ba315c0310d824af437286c1276e00c44ca899325764cc425785d50739188e5ef930e8bcb00bc36192bc8ab3046c3f4443380a250721a9d2bb11fa45c210cc03b0d9e12ba0f4c0630232072c0cd406d83e607d40364109843e08ac59f410387220972044d34104e9020e2b093be80fb019c0cf407b898a530a015c0830ab200ac03e808900ea040c0058a95005601f4081807b1c2e019c6fd85af00d2380c379862b0c6217140258e0700ea188c70884cb222a08644c88e2512c62584716890913361beca79898f060a383443b88330d1638c47148673138636ec3918e1c820701ec015807d1c2e02240f89393060a020c70881031c06132c4df410397ce020e03d802b00fa385c044807503de146454a80c50052010c02282cf1bee37fc26294ca80fb2d7c03a808300922a5403e829b0bc901f65af81f503de020c02480bf059e01d49b6850916d201f426081f102064e4c18284ab1521040e041804916be01d45b4807d09824db448f81f503de02fc1678509152a10cc0f984290662040c0f4810913e627d401341e980fa13045af808303d20122081c4ab13a9020e041807d80f618ac3188103009201f403185c50c6a0d4c75a8f29025616bc5d3435380f6040c024807d08520194219806106620d4c31a862b0c62018c2e281f102561c8403f8b4e8e433ac41858e6a86a7) (ReplayFast.packedGroup 6 0x7bc1e4832908a63b1c38d8eb50d290ca69a8847b0192218c94b843920be0ca28f6c31d023e52f49c051719df21a52776c2611dd93fe632685a0823f3fe434a847b0cde0c740f7886322e247b49a8930f08a6047c94b8b091cfa49ae05b8149040145c634a847b0cde0c7443191711ee24c3c08f82e388f63be419c819a823f114c0f7811f02320b8c10051719ff247b434a43c9879245c27fcc695063a11347d4840314a727cc2268fa908f619bc98783c71ee24d4406481ef10c645c421c832905c6080419c88c4863b50c4529946518e2127434a905f06393efe9938fbf020a3fe282fc47b1d7a09849354fbda0be041c0868fbca0bf417c07f9004a99347dc3cb91f4a4d727cc40a84110cde49fc064935120ea11ec75e926b0e41294e5298239159949ae042926aa8cb295411c8acea8630c7434a846f2991507e0e8930ea773007400b80e89c4b4a3c7128636a697310401080e8a60b14bc2794ec78822506c15c885d1d8e0214a6e50e7871a0e2c87351eda8620dc28b8c11f0c25245eae38694863b0c7448acc93047236aa3f6c40504ca021415846138fda0e0a18ed3b90d2a11bcacf8d690d2a11bc9dc8de1192634448b8834f044233544f980c90cde4d44404875b24fe4c3c0658d8902ce0b6c69c94312a790b6e1ba844503d60afc22e831d0832245448b861311c225d449581fb05b60e2c1df4f0d810a09a415b46958d2a378a321c4450c86541a75fc40b1e19246e0f581ed186d1a5634a891b1b5608fc2088c2692371a546d5822d19aa4b1c34a8dab045a335411c8c931bc20d4448d93051a721d7475f8dab045a3354336927f0472324c9318dcd0a9a114c5838b0923da5194a0f8d68a3db48548fe85750a5e022cabf4ebf9a721d746d5930506e24d2c8f6866d29e649fc8f58d891d7e0f6c9f28d68aa931b5c40354cb8c1e3312a0fc14b1ed6097c77083a4994b193c0a4954898e331c411c822d186d31c663882211979252e4a58abc92374e0434ac91b194a1a54207956e8d2b112c2368694994b3c3448dd561081e507cab08de109360cf46888cd50442119c32d8c93089a46f424b8d8908d634e43ae82bf019a0c74938891b1232376c47789db042221d40b3880929953156652822118a9507eab0840f2aee5584236959f16d2378424b843b089a34446b48c931b12376c0f5941f283b0afca0e5577a4ae5586ab0956e863f05c418f556f984e089c66a556787fe562aab0d4ed277155760c3806103c9551e2369546aab311b49fd533388c24ccaaa8c44b2a3d0e4e21e83929d7f3afc68855498172080a56dc37d15b546069638cd484e7092c8c08272aa8b205c2c085c2aa3b205c4108742aa334e9c7a550519cfa414401355158b0604942188636915b0afc22188aca97b1134a5e550f86de4e0aa85c4ed12f12b6e1fd8adaa9f3003400e8160a9eb0a6c42d54f3a5461cb4a2247e78fce201aa76c44d08da53ae2068496a9d3373468887391bc1539633681ef252e193c4c1850125223b72a45c52f2915537e1fd83cea8b734dca2d8d26a9b7074c98754d984c60acaa69c2f90e5a1b643a754d1803e006407453f3903a4fcaa65c5fb10b60ab40f254c988961a52a60c3dd077d52b622583692a4d528e22e950aa9431fbc2c18382a93f0dfc1e7549b8ee21f6a9e7c61b279d52661ae827908e24a722c2c5850fe1272e2309333102205bc4e55489877244faa3fc47701ce57925c3cb87056151f600e800f018151ae1ae82c301ce29029b9c46b08960d749b953338cae4ccaa33c7e10a5e1f6aa32c3db1b11518e2978214a8bf209442d545b9a6e0d246d452c388da4b0a05dc26101760bf2a24c03d0181511634f8780a53711b494d543f86d211b42259372a87705bc18f53f38bda4fcaa1ac8111301506e159941b057150c6064832526a150be2359576a85b11a41f98494a84b010ca4b9424a84f0dbc4439382a8471c8c15c5421912a2202399c32506e10ca61948732a83f4b1c69c541d88ba1d7432b9514a8370104ae0431f88c220444e58abc86370c7c20a831aa8331b5417e540f807e056aa03c6f710550d7e235835f0929501640086baa80712842cf42dd887e0b72708c7751c213c5e9d38f1701854fc6361825ca7cf1cbc29f53e3801605729d5c3a9008e0e9a9d3c0150016030a9b8c021002602fa74dc2651d351c4e2b4871309ed4d86968925ea6bf1b5436983aaa6ab1464350534ba60a228c8e553498dae1d429a3c06b06694d0616495948f5722e43d5533d8cce221299dc6d90ea14cce40888749bf70ddc40187ff1bf54cbe4339426a64b1ddc3be86baa62f063c0c580269c6f219471b52ff808601141d5473381361cca97cc5830c6d3ab622881551d593b76336928f1db9190605487390c8225a2726cbbd08a207bc32793e513061d54726876a8bab195c4088abd0baa15e40b7956695e707bc947864f15e54bb623a9584a56f11cc1e74ee18cda3b82956c45102aa0eac02282009dfb11cc77e4e0386ee380a955c2b30576019496a528b807e0572935c71b056d0c66232891306313a8e0a78ea2832b019c0ca441788de105a934c8952b3d4996307871d10b94986232875d0639496e2369272a4af19b493f52338e3e1f828c9c46d24d13b0e2b48ec2a2e334440528c92912f45c469c4417912e105a8b8c0cd19a9))) (q (ReplayFast.packedGroup 6 0x52267d48cc4974b153c2aa8ba4a7c7005c9f14fab88963eaaa41c44922e2125aa3ac6450b3e189434753dda316166c9ee42098c920822932c40f113a4992a2dc00d0016021c53453a18c1a4e82a20d5e70e9e219ca20543b86ea50eaa18c567263950161b4844b21b54ff623b866f26a24c3c0bc8e5ea7770d34245494190c20afc4a08d1e9c1b119c1084def8c9a38323aac02f1bdd19660f7875488bf117c32c4ea3880a3a8a9a0c44d1f513a060a18e8096ab19145aa4103806e040a2c2c0df26810e061c0858485971ddc16548ff80be23fa9dac6650a6d4e0638a94829d2f11447318e9707594d969b28a3d046e28729b2c2250456286278fc6d31e3d29762328a5c95f31a943598756919f233c26c901c95c32be457185d115c14d3671a802695f3175c2ee8af88cab194c32a8b5ca69718a4319853aa64f19942e24cd38c4a334a97fc015001602fa976cda30ba236928fdccd10ba23332136c80304da1b727c9c6bb058e3e4a8f6c4c923ab131c80e4ffd898e3ff28b8c42508360e9a890c01d001e030a85bc8050b4d42d608e815ca1430934850490d848a2432859c5ad27f942be31486330a6942b62249364821319c40844e0383e2380a852ca050a86280a851ce6324bd428612882fa9b2f18f431d8d96a1274f9471450918aca51ea83dc0531ab1417e97f938ea0bb4e3c1004d9d8da61b541d34b178d82304a58acc771b3a029c5d1494d929a30842ec8dd2929b177c2e88c22821325340848671129a2c5c11b8b2c821304241128b1495e318f431d8af09f7f3efc993810702223eea54dc50b0d8e2a6a801c4511d2e0ea41d3824d1cc53f1e12694748c471bfc9c486229d73093475c4f418c7a2ed2794c00d001603a259ccb39172e08ec6354b39848a08f459c4f058c7e18ec6444eb9849e0ac2467d21b09aa404a0ebc1d703a2233a739c14f028239f268bc6711a2e127459b8237164139460c185f90b8938a661895cf047a08c45964c45814e31126e3d2971ca210e26cfd05705b2457a6ccd19b076a448a6aad1c1234a0c349014d1d8c7a18ec6e34d1b8ce22f6468d822b04862d3268dcb1704622c82669c62d0a7d277e00a8e28921b090451248bb802e002c0b146598cb205c410847fd8ffa50121c3d575121a347a16ec4590cb6222c430834d087a0afc68f89d713be25d445688bb05ba0e1c24547ab8f56276a534c6072596079a529ca532979299e03e8bc28d2b1b5cae1874e863b0dd4456407d80fa0cf418e8695258a516c22694c491db11bcab348978c9a346a43dc0311aa9206e32682068e971134794411fa9a24d2c35d409d80c23d04046407d8d2a4b1434a807d0cd6220420d887d25da1fa408f831d10f636645ec841119a6225c6c4809d212a42841db83b9212239e483d409d882241d4297809d0e4633142a991d523320edc8df409d8822216c15c81d900fe4e4c100407d823e1a5418e887b1b322f642088a6903de218c40f881d00fa472c73990a301da03cc07d8d1d14ce4174335900323ae01fc04580851e0a15d48d1864f0a0202cc1da8637004e0484893407d9036207440a881f1b322f642088a6919a634e444b8d891bb6117403e9095090e2b3465e81710cb208444768919013a1c6c35d866b0ee6141429f409da136367c3c593b51a2101f640e8815103e36645ec841110c61d2c03e866b013a079441d82b8813b4ee40f7807f01164e4c0748cc52b7e02742a985870c6e193c2ba919922420ed48df4e7980d64b52739c11f0e9601f46c491a3076a449a6cfc81b103e256c84d92ab0f161e5c131909f213a1cb43394d99889a549a43dc695258a21ea48bc22d19a921ee48b905f023e225c43d811f19a62f642088371063a498c6cc8d9f10b61c8c1568cc50aea154c91284df2035367e08f8cd317b217ec3078d89198a15d42a991fd216e48dc03e94889b3321ec08f8cd317b210441b8831d24c61a545848d891b3e1c8c14a87150e3633142ba85531ce653446cc866b0bf621f43b995450d7539ce85a9171214936666ed811f00fa36648fd85b52251367e1b8831d1b1221ec08f8cd317b21044931885b10aa183c66285750aa6367c85a90a5215e0edc270909305263f1a6cfc11f19a60c749318bd908a61a54335887d11021dcc83a842727021d3ca648d99890e36aa43dc11f112e1a5440e811f19a62f642088371063a498c6cc91ed10f633142ba8d890aa642dc3a5807d1ce536662088723055a20ec662857503ca154c03e90ad09be3f1a43dc371063a2c2434a811f19a62f6420892cf24c647b466285750aa639e443d90a5090e367c2518d9890f7218c22981ef10f64a5c40a8411269a1c840a58eb89cf339e485951ed8116183c27c50b3998a15d42a990b30f1642ba73cc4110e9619ac73c91ed056d334e6d4822d19a54e0613186d7056e0c0403f939295330f2421c4a6794ce033454c534d90c621ec94b8815277241d473c87210c261c6c21c934d056d39e6126826305d639e28f6c07f011615d49dd407da77201f28b8c3b7212506569dc819494d329a41168acea0bf0c7434a8ec7889a11bca754eb58d4a1d3a194c4071d71047e34a8863063a19bc064811f16124d448b8907508f64c3c0f791ed0652500422887ed012a4a5c7484329a3da0c7408f869522e219bc0648b0926a241d423d930f13e6) (q (ReplayFast.packedGroup 6 0x3b2a016c70f0dc62adca158809054210c421583cd1bce235c1b58c031d663c4c02781b10f8e1f143dd8f031e1e139c35e870910aa266c9c683d51d1e00b403c4c039bce014427092fa91af379c96b87070d7a3b247688f0e8e0f1384371870711ae01446ad48d793360f544c988d71d660ee40d88d7b27de300c2d8860f1e0d379e371878325ae4ffc7878eb30d7a013c0d884e10e16379c4cd53ff8f064b5c371805122f249ec4c98ed11d9213849ff52d790ce4b5a768c1b100a23b448bc542b85420c1c70f8e05232a37f296bc2eb267546569f6927b13265742768c9071bcf0f54732470f956e0a84218842b079a0c1c6f3870f121757ac27092d68e1f4654768890b1c3e1c3c702490b9da250ac4854ed190ca218c7628ed10dca20ac2d584bd28974fe4ae8542b8362263c48383d52895242e7858eb303621b044854de7860e465455b82a10dbe379c7858e051d663c6426a8ecb117a0f54998899b01b2529c78388311e293b2e0d88e6589aa512a6f3c6df060e465455b82a11bce1bec7ce8e2f1da213548ac81b1120e49ec1ea8993285601e4a538e65005a3ecc174938d1d4d379e36f8307232a2adc150843108560f343808de7076a37f476284d527363b2a97bd33128c14b5e18384c71c3d379e36f946924f6264c48292eb0d3e0a8418388671d96379c182835d06ca1d4496b94551c3e389c71185218d7a148296bc6df060e4b5c70f93ff1c454b5e34f86df03624b5c97b83e49bcf1b7ca34927b1326241c1ea890525d61a7c15083071d96379c3c1836b28a25154ae88e1ea8ab0c1c26a95eaa8a30c1c3868e1f03620f9403c92f7870a00a41374ecb9bfa3b1476584d525ee529c769882d1d99379e6f384c12985379e6908de71c4e3e5426a8d7c9bcf218c6c6875d1b152ade18382b90e2a2ada5fec4c91c652ade126843108560f3418382b90daa2ff443388650c5218bc35d85cd0e46379ca2894550992383c6fe83b70b6a2adaa2ac4c91c5d51462648e049bcf18a431785cd086210ac1e68863156a2b8c57788111ebe3c641da8ed09b1f13142648e1a97fb219c432862910c61bdc41586bb107657a24a7c4dd09b23d92453c4d11e991b16344849311450c267148c7116ae2e741118b3e860f0c1c2638308890320842e14309860e0a9c18484c100821314a6e8f7c86130a9c1468f0b053e0a8c7a88ec5131e0ed448292eb1e5e3d4424181ad07cd0c1e18482a7060e0a343988f0a86130c1c9988fef051a0c2418393311d660d66372805d09750c263728309114e0c1a184c05f051a0a8c2408001053e0c1c18495d1132e24844ca92bb2662010421a842b049a016473886c5060a0ccc413850909060d643d295ec86b30d641aa8105059e4f8472146c5929e120403184230856124c2418d8f011a120c6c780591ce2018c5fe93b90d8a065a5fec48300b239c40c58e7d144a27fc48681c7159e1824783494f8902108c21584930906253c5fe8d8f180e2c8408883491e0615a46064d8f8856022c6628ac51d792ff6691808b17dd26466628d95180e20440c18d8e929f06e474781e90d8b16ac25b448180be3bfa1d9c05f1e050c263988efa860f0a7c14682a713260c1c797946d1df50c1e4c982a3053e0a34153842b086257447a88f0b00be0c1c404945113220edc8bc83cf1efa3b1448381d312c2484c2d581e91d3a3d44211842b0926120c0dc8bfc860f0a9c14689932ba2253c18389bf1e150c1e1538f9d051a3c2c6f382a31ea20a7c4338865084610ac431824d060a0c341858309060e3e5473d86fb0f0214bca61897d1ed23b141d883b3105654ac2df8f7d09e6120435d86d90db63e442548f988903217c4318ac515de1214240945489531b142c6850b095109ce186872704e54a0694094a71f4d57b62978f02abd7132470f55e58de62374af1d27d1051578616a932ca09f0b5482755dd82ba567c0b155d3978a1ce45da55d18d82131c9db55cf889a08023fcc58d0d961fe2ae3c05d0b6a12faae1c4c30a161b1c25d8001095922ce1c788b281131b9c04455bb88960db424c558fa61e3312934c47b24d150862379420ab1b198c236930ea5d31404974558b80621b1c2575225907620d4912958b053613148dc558b906a20eca835225906a20ec41789a52b1a131492892252a0e0a9c156918d23c600eca7388f324f61bcc02f88dd27ee562aac6c54126b5562e85f95858a5e493298ad31522a944261c5838d2211541e26284c9204d247602f830d27ee24741aa535b898a130c9125217a4fa263a64ec0610119269641e8835193a40449ad91cb021620d441e883b240e20bc90b8c9d20222f7c4ab88c7006256144d2535b906a20f441d9207105e485c64e901117be255c46380312b0a0a548d3805101d5327641a883d193a0ab48e552138de64d6a64ec835107a5614417883b240e541c38d958b24260a9c8b9871f053632748d382cf2546445490a558b906a20f4ac58835105e20f441d92072a0e561464e82d52b170a9c8b952b98a1e00d495c89b8ab0b20f441a883b098a481aa64d4c9239955fe8c29201248a55de01d94e6a6b34d6412e51f982ea47e4ab7c39121d9558680381af1fb9549e2649006aa0f163490b54d1911a3792a64c79d2449531611d8c389b6748742c69230976736cc5d58543176536ce2a8854b1b65) (ReplayFast.packedGroup 6 0x1de3f1807695cf0ddc2279562958313142639007109a402255bc3510f61192e325940295271c8c04584f894f3218c330928e8ff307e40dc800281ef47842da912280ef1b3401d93590ff1013602680f709ce01da460c05311811c2636187089393074479949c58cc61a3a4dfc9bf021603e47e449bfa13203cc7fd499189923ff2491c44d169d0f960e083e49217143454946c98d92578246bc6070b49230e322868c91672d8c5b048af8e5a51143a744af807612ba413c0d91d75203e34688a28f3318cc3149322895312a495d89950f311e8e9fa92a526311c4e2ca8afc8e1f1c7427946db8b5a4b8445746d5845e2ca22afc86710c60c8c7d2455b8062070c95e41178f26045a2acc58d15f90d6626484c31c250c1e3e68498854b346c5ec8b25173a08a45ab4289893a345c5928b9d046a2cfa140c4cd09aa384a133c7e3116500b61ac802d060e0a941338e1b0ab20a3c70f86e505120a2cae88993266203646fe806b0c4218bc126855b221e13e46fc804705021b6436d8e231c56167c2c68db70e1e2172140c307054a00b41478e1f0dca099c70d828b221e37e4023855b1c2613e436083590ab20a24ae88993266203646fe806b132a4aec433886510c6093436a855f1c461c3c5758dc315ce4d5c35d8e2705021bfc3938d7b101e38ba387ce1b1c3e1b9470495d113264cc406c8dfd221e37e408c8e1309f21b043e18e2722ea4ae46fa8df1012a2bb4013455f8f9a157a36ace0f1c12219c4328423085612547198485158a3e0c35d455f90ce4cec3a782f70a1237c401a882686b30c1c152802d051e387c1448e090ab257444c993310dca219c3c1879b1c461b643a78509254e5182133c559005a0a3c18382a51c3e1b941448e090d82099c4b0899b294e1c2471587a3108638ca133c02d05160a24211842b09260934432886704ce0c1c016828905160a941478e1f0ab20d646fe855f1c5e1b5435d8e091c1e120c56b46d58dca382470784230856218c14086fd1c4e1e3c2498483096e1b544088d768dab36543898dae8abf16fc14e43598ab200b41478307054a0d6470f4267805a0a3c18382a51c3e156437282891c121b6436d826904ce38ac9408995257627146fc8d590dca01749718dfd0b12073c9cc455b805a0a3c18382a51c3e1b042ac86e5051238243d28dbb04b226544c98df125764cc4ae1855b0db2388a2adc6e510ce5184ae180011c46209c17b855e8ab300b4147830712150a96016828f060e41ecaf582a4875f14242ad42a5805a0a24147907b1e5e0a2c7a8805300620a9445e88c326624bac2ac86d51f2a45d41d78e7a8dab014c43288630dfa12ec25c86ef0b563e7414e882b106e3b141d88f9f036227222acc05320f600b41478031054a22f499888bf25760a241458f2f1ea20c1c4338865084610ac1268f7d09f22f7c86b8f991f3a1b6c41686ff0d76125453c8f9e875f3cbc7a88865084610ac43183af1d8a06c45d38f9d0dfe20dc24a8f9f090a27241d8882b0bf6303a1d7cf2f1ea2108c21588630386124c24183e7076241d47ca86eb073a16ac14e8f9d132220443078c10854b00b4144828f1e5e042c4df429d90ca218c37f83cb105500b6183802d053a0ebc702862b1e0e0a9441f8f18854b18ac783884b1e2a138436080310d7e4af44ca899303424aec99882a5138a2e9c2c48e8f1d66011ca7d43afa73a0a72175ce1309c6386a152c6c109c2248a14ec02d054a0c1c14e82ea864f21447be42eb9c3e3c2c79795eb0062042ca14402d875e1c3c36a8f0b11ae00b418382b905d63e748bd890707aa0144af5803115810bae55b8307006257ac2ac88311efa338445f92bb05d63e443638c49064e4e3474e42eb90ce0bac3ab938d0a12444c74e4559860e57ac0188ab710ce18cc21186290c4210c41268c031f220bac96b87bb0eae1f447ca8f690a3a2ffc02285591cf60ea4033809502324d32601cf990d9600c455b8423085610c46248d5b0752300c5ef8f7d039e20dc7cf95670386121c6074c0380a2300a6adc7371f3218cc310862f04de011c0228e9d0b4e3954291838f0b2a143c6af4c49806201441748e550a1e12b4601c957118e2b060e18078956f0144183886510c61a7c36c86db04d2099c7c88f99006257ac3798ab728d20ec441585ab0b7e3df40e49106956f00c4480890725760f544e2958b00f23a742c481a1273126fe18395eb00ed1b5638a824d0daa235c43388650d76132462448d78e1e0ebc183824d1c3e0a8436a871510ce219435d88d71c5e26fc41d8d8e937f3824211842b106a1c8c24a8a791c65235e702842b086220241db83cf15811c3e183907b273a3812386c04505d24e3a383c4d500a64e6a290c119039e066a1d7ceff075e3d441838e0f00a235621d7c3071c1e132477f82a11e460ebc37a8520875f3c8c77f83af0a4344547ab43af8e3e219c4318781060a26fa016c307156e0a840168e0f1dfe3d4475d86e709c20ebc37380511326266c93d933107aa455425e816f1cc900b655b82a1060e1c3ca15802d1e163b14028917b0362241c1ea80312bd601e2016cab70e1e50ac218842b079a00b438692d70a423c3c35e87850e0d148638692d70dc650ac028917b120e49ec1ea89930a423b2c764470da8561e0c46b84e10e19235e4c9899b24f60f548bd8eb3009e)))) (q (q (ReplayFast.packedGroup 6 0x46948ab91b3236a46dc367803b2bc20e343f184a6815b0c240498357015a1e0c26390b924721b1c09587c30fae48ec8ec86eb0e4e0c3c5bc89370a2a26a48d884a511fa0a34af091828257131c18480ad0f060d5c85c924106b646c491c893d0256024c260801b002602340d0835523b20aa414f87c706d60d948ff918324760c5428b8a7486ab1bcc92087830d4a004c46e890525d60d54167859304de0a8c1c2950123fd0d5637988dd1206248418595e506aa460c24282a323fd0d6e049829705260a348ff91d9230612142c9882911ee248407c835a8a5b06841f340ad898e0d5c49e812b0612024c356802500361adc85c923900b21b1c05691d905520a7c14991ff230646c401d86f30a2e4cb4479927b266252448aa9179097e45041d8923f0b56067c9a8882a8a2f1bcc01d82490d8e0164009849f0942008416782d920d6030c28b86370a5648ec393831517ce2404481890711fa26344d5896129ce1d843b184bf247a1e1c4059241105a48fa056c30924720d5c85c852d20d60b5c056452d861248e41ab90b9098224f409586190f121e7491d92410a562d8494785170ae902b619e80592472024c83580350a1e024407780ad13e2232417e88cd051a035c18591b086af131c1ab852f24750d5e263830924721b1c1ab8093127a04ac260872712761e243c391d924820a7c5b091830aea14b4284928f0a2e41ac16c825b11ee268c39f493b961e0d5e2b283568a2b48e439389370ec246c44d4828d0a7a164ca2343578f06004c260801b0126023418486ad06ae1f0c3eb84c723b248ec91c86eb0e4e24dc8d88297051a460c2c9882911e623dc4d389a30ec226e4182906b0a2a4e4a49bc6eb12ed145692b92aa86af0c24049851506ae24dc14f84c720d6460c91c82d92bed24de184946686af0c241ab451581264f841abc36b28cd0c2604984c10036004c0108737126e0c2428c808d1276356c0619449127a1e0c3e887b90f9a0b3c17b845306ae145426391d924821cac947864d1d7e12243e5cac709462b22395c61b24bd145604980212892127c25081ff29e10d5e04984c723b248ec9209183217220a418795e511ee46c4490829706aa12148ff43098126131c18487830fa21f2c3dc87cd20d6476491d835723b249044c591fe8613127c395851509421cdc49b8093098e278431b865f0a5a19b4184906b2172283485c933901da27b2506d06b0026130400d8093011a072c87f820301da07e44f4430981260abc15382ad0d661a943a8830905f2109c103849311650c26229844b0611278635986a5084610d40168f7d0ea20ab417c498b890a0414325472b81261acc352893b1ab61e0c3e887b90f9a131c8ec906b247649041ab91ff090a1d5c167891d23620a348c1872b20e50d5e1518297230646c4169805f020a0d5a49ec4c71ef924ee3e58d5a926f024c09582ad00551cee9b28a308e5723dc490810506b51ca616a95e28c97126c4ff461981f228422d9c4c32399164e8c182d52471162e169906c89ff130c263921a894f23e44de87f68127132404943e38d8e00ec16a873b2bc1024e26280930e3e4752049cc1101261314263901d108220bca838daf1af62c3c4478ad7022f19aca1040939822370c04985d71611024e04981170982300c6088574822f192c57e40938982300c60885750126408c2ca8fd5094e162435684c7203a300c5ff8dc30b5630446c780250026127c35b84a107c6541c27f816302c2193c0d084110c6e401c42b852b105640841d890331fe20a847fd953d022d13fe35686b7080e401c42b882b07620ddc27f82a1073e3feca16848515a62b3c4448ad889ff401c811802500263fc41d3903308a206840ae43e38126408c2ca8fd50b26162c25385890d5a131c80e86cb1b8612d42598c030a82385470c8c110d66221c4278835158240943f185b309fe4c344c28619126e0e141f18ff10492539c39488f3252a262c3c0872b20410f8e150828f1ff63fd41db9179120a4bac24183e28e531a9412494e711e6262c395872920424a8c80f49378d4a0094009816302c20684931826f1fe20e348198811155d13fe81286a50d5a408c359802500261adc5818b0b10222aec50684ff02c62aac1c6926304de3fc227fc37719da2a041a78ffb052a0a848b892f28127128c6088d8f012619ac5798d7b141a2254a324093a046164c2c585950946131c80e86cb1b8612cc60185411c2a38645ff8d8f0ca236dca839225261a213c5609025130a1f8c30c8af71faa162401280130cd64a3c28a864f0a2e407c0ae81631f821ca40d08385012613fc49d8937127a0fa411e89e09b6f16246018bff1b1e36dc335928f0a2a193c28b901f14b23f045878a15014a223c3ce8a8915ae0da47fd4dc3960212849e68c11098a131c80e8835244a20746bd8d959b2a2c3a6ddc59507222a9a6dbcafd09462bda6d7cb0f161236564448b129af701f45064d5f876e4c52608c4c51821356e3598eb49893146417880c2982313246c78bff18062d84a838c110ad6158c35986a500260084a9686490e9e030480f8fc10a1e03b457a8fc90f0e14bc8104c1196c2158c32f8a052a0a128c5034c038992130c8094bff8992385a5d3c6472bb51cf6393873c96c7197c71a4b61893e128434086870c6d2d5e93e94e692ef017c186897727ed) (q (ReplayFast.packedGroup 6 0x2a9e3a58a1d949e287412089ec949f08bc11589e49463091450a474b92ee1d2c1ad48c994de08c456b48b388de28c23a5c60f1372218c338866b149e2a042ba89a710d219c413988b3112a103c3a588c9154b08ec4f64a818cd6006c24f8021192214d2527c60f26a229e42978a4f137229d4335847b29b629545764a79819220dc70e4a7594ea28442a88aea94eb15542a78a0294e32ecc2a48ba494ab131cae64a4f909a20ec4f94a31912a56923a5c22f044a27fc207874a937322444dc4a0d893e1efc3da9436937319ac4dc49e185c64c3a4dcd5bd0036127c01089b8937b08ec50a49b98eda14fc4cf80e8927b056449e49ab88f60ce24d4c63d15ed269e0f7864f251d18fe31f863d149d054e402860702a524860a686071241268e25085fb061f19a4187498b84f20fec159497f898e132480449778c1e2a4a49ec4a10c9a42da49dc853201524de423884b201124862508ff892070fac847476388f6575239dc5b522891c4e3348e508ab315645848237146d15662ac8a188c071d8c53082351439169e23695868ab3295412089e8885f293456f80ab14f510862aa8a0483b7180c947842103b607bc0f8873b0bfe07bc0f8802500260574754859514ca294410f8a2c884312842cf85591f15076e301928f084207bc21481f10e2610bc0ec81db1c62125c26488b30c163312217c42103de10bc0f884a107523aa42d384010b2a2944564822314c91c4e301928f0942240c75485a70e25240e0f78429004a004c0ec81cf02c638c430284c92b1d180e218842b084600b44818603123a24840ec81cf17fa183cac74921805a3bdc2508eab0b4e36ea48ec3ad03b60e9a301c02d084610c401280130c0616242ca8eab272e0582301c903005a3bdc431891d0c0617b44908931144e2bbc5718aa5071a3d8ca1d83fb156924c600d8013011a2ff2490c02d084610c49cb491d805a108c218891d272e2a9a48ec02d1dee009400983850722058475549038942167c2ac8f8c91b3127c2508fb51f6e18da3a5c9e90e96285a464ca3d0e9629c243bd3010cf5202e049870f15891fde34d8acf047627fa3b1c763144a087c52547638452088c50c47618c8e158c98e469b86b650c4324869b0a2b145450a473f93da566450b469b8d66159c3498b630d5a4dea325c227047e298230cca1d045a28922d9c9c51989164e00d801326da012229eca5904722b5a296c52d01fe042c82c452d9ffe04147e140ed81da03cc7e145179f9603fc81c451594b2088453744ff83de192453c44a7a4c61d42242c02d1dd63e447d18e59282a3cda1f1c80710b90d6e5768093898a024a1abc01b002602321aac46d248d0c3e0c185c4861305347fc427384e608e411189ec84e727a41168a3c8257198c056c6490d1d024e056809309fe0abc09582a726fe0ab42d9829b098600ec8d4805f04e64874184830f090a4d6c912884124460d5c910430f853646a415782ad0d661a941aa830f0de6017c41488f324f64fdc13a9179243e0c141a4922310ee192a1aac6f300be1acc3568ad306aa20a448e8a8511e6487ca56927b15621e021aac6b30d4a0c3e1678750861302b438f84fe84e702b404984ff0536130c8d4805f055e04ac153937f055a16cc16a851511e649ec8bc922309061c7c39b883529920f8a095c4c323e502b60498309015a0a9c14d82af04e604ac8d2920122de1454187805f11e6429c93d93f70a2d04ae139812b012602b415782a7055a0c241ad8355230a46343ce8485094e1efc4bf9186894f126c569435586b6017c139812b06120d549248515061e23cc85f927b27ee56121aac2730256024c05682af054e0ab4184848506aa0b543ce871f07c72b4c7d58a8486ab09cc242835b00be0d5404980ad0612130400d8013105e01548bc83b7120a4bac1f381a101190d6e139812b012602b414d8309236646e43ce8485055e0ab424d871f15a50d56139812b012602b4157829b054e0c241aa91a522ae46cc8da91b90d8e0e341ad879d11f20f8c4de869b0fed0d56139812b012602b4157829b055a0c2402f86f30a5a240446e8355094d14b615782a711fa0d6c8c6852d0a790d6e1ad85150b2514f68c2879d161d14b647e87830f7e14b429e897f230914f647e835b0a7a164eabb92008a7b23f41ad86cd0a7a0b5446c452da30e145492143558de609cc46e805f27ee024c05682af244a0d5485385178a5e480a1aac6f304e6237402f93f7012602b415383090982006c0098485131e02341aa908b0a5e461a1aac1a106aa0fa449888fd2aee0d6e28a924486ab0e2c1c6910103964512139c12b012602b415782ad2382478c24d848715ad04ae04980ad055e0a6c15382ad108220d409591c122be466c8ef91e10076017c1ab412b812602b4156829b055e20d418482a7108204ac379835500be129c48088fd06b61b1c28a908b22de46248c587e3076e14bc13991868a2b0b5441444a7a7ee09d425391791aaa14bc85344a7a49614bc85e435ba30a0154900924500760d5e5ab917886ab0c2404980ad054e0a6c1578841106a04ac37988dd120223f4abf8309012602b4153829b055e210441a812b061e0c2404980ad054e0a6c1578841106a04ac37988dd120a259c97580cb004a006c8b7918923160edc9ee87e3102616ac241852d26890c3e16a95e48257) (ReplayFast.packedGroup 6 0x13fc49081d504e6268c4644273864a2bc43ad82571372145434281d5085e091456481d50d0a145432982731596174433d442f8ca61284502851f13fe18f422d88731192090c11e89dd13ca27a44b5867b0b9e024c5018def0e2628220eac2570ee2165c31f888703aa103c9a08ab483ab28f419280210026030431f888704ae1a14197846d0cda56ec987867703aa1eec21741d5910e095c2cb81d52af110be049842f20c518fe2cb86850a2a194c192875b0fee18fc51e866d24fe24f443989dd12d619ec2e780930f76293411d8a028f7711b42cb832f04ae13cc3dd84f50f7a507c24d47f78eb60c9434285970a2a194c2268b7513521fdc2368b6924ae25d419782570b9e2b8427987bb0f7a12623fbc32504ae26a42cb8b750eb61a1428a8653065e1a9400d86b70042240c07489dd12f625ac94387f7136b201c93249758cf626149378873127b11942308a8a9207566452e88728fef19ec66285cf01251f2e3e58ac48f770dbc12b4685864a1a12394d0a50a96154456f4685942a152c57b432f84ae26e4394832f15b2091450b432f8e520cbc46489a3121a2aac4ff432f8ca61ca4342832513520cbc2a082730cf61eec122823d13d22ef450447bb8b9e2b2c3fb85d1149624f4564427384ae1d6c4c2926f04e51ca6342844904ae1f1c3e187290802126a3dcc44912051ca612b87c70f8612642368a1c8d0b095c3e387c30d0a28c4a9e8ad68d0b1a141218a368d0b28dc11b8685148a1ee45504685804a004c342872902b62b5c3dcc2570f8e1f0ca5e8a1c8e5319c42ac864d299a2b5a342c32f04ae1f1c3df87c3004a004c0b0868514a22b24a5e822b14c91a160989105098e15a4576432f84ae26e419784fe8a3f27fc4468a16865f095c3e387c327050c9612b89b9064a509c27f4325864a142412b8783093e0cbc5068685286e1edc4ba432f84ae296411d82370a3e1f0c3e3832f2a7a279228fc2570e521f141928a590f72147c11b823b147a0cbc9b887bb13c91ca612b83250f7214243c192350d8e26d43e0922d0e521b94a6380310076406c14f8174936b0c9412b92330f73142412b87830f6e1ee43da8975a45a1ca436086e521aa531c4c9800125ed21e6360803b298d1a162b28256864b127c2a08325286e1a123ddc44b25351a164de8a588a2b095c4dc8b12864b0c9455a44ff9626223456b432584ae26f452c87b70f7652f450a824515ad09ce439845b08ca1dc4547425784ae2a9c28a832513c213fc139432584ae11ec3378325154e009400d930f136a2782192c975064a095c5538879140e1a144f04a0790c64a3c03a873f093e146c34489e092eb0c9435986a50ea114564ba8515064a095c55386b30d4a1d449b88863093e1d2c5848661140e293c94785230e7e01d2527c6831501281e012801b2b1a26d630682e292eb225412b473f961e2a2439c8af68a2b145412b4597942a14ae1208a36864b095c192851589fe2782209c74f218509ce3068272864b095c553832508262264335846f1102112c41f84968827104c52c44158c1a2862209c60d076608e450a43b393fe08cc512432f847608f44ff432596121d2c12b42df95622a9212bcb0f0a561ab435987810a2a0c14352849f0e7e0b7c32f8647174e14dc39b832f064a00ac9478751059e0ecc088802d1db6095c77d43b3805a3c0c1d981750de600ec367859685bf1cfc29586ad0d661e0428a8abb0eb62c2458985551112194c51e822f093e193c28e80a1286e1cdc5608a0714b626d41a78975253e105420982de940f127ca1b8ac10e6e296c1a787ae8e7f1d6c55386b30d5a1e0428a852b1576285c4f6865b158e2c24444873f13ba25ac527860f0c0e29d4501930d140d2b1e00d8013093e197c3238ba70c1a182429b873714060234192802b06b24a3a295c6ad0d661e0428a8aa7093e14ac32f8537065e0c94563801b00261834304808d15c62bb452a85470aa62bd2571ca03142228142a28a54958f164c00d8013158e13043068853011a0ac4016928f0c924dbc7df8a14958f18245764967805a0bea295c5150d5a1acc3c08aa70a562c2455d94cb1439180e30793648a5736bc58486b30d4a1d3c28a852b0c061ca44518aa7106e210c428847f0a2a131c91591f524521f8c35985150d5a1e0455d8305004a006c24f896723560cbc13c93b51602067c2da913892cf1bbc012801b00be09d41db8905120e4bac4b3896107ce204cae381a10b56065c89c4729898e48b2301c5150d5a1acc3c08305154e20ec4269237246a1324377901b05360ab415391af23ae05d402f872904e914ae2a7854315e9145635686b30f022a9c2958ac70ace158c96386830d121acc35280210e9e2bb428a928f0856108c0168ae3159e214c306849721863904139c2730c06292a571c01b00261834046451583de1452563cb090d5a1acc3c092c7158e28f450e8ad3889a4a82567c4c72bd52b1e35686b30f024b1c4648b089583127c32780bd0a392aee24f866d01ce14da553c69b16121acc3568aa70f024b1c55aca6f045e2852558c751286d2a9635986a526e21d4428f4421884228442a58af4947b2a944f4822f14792a961128aa4955f11342494aa78d362786584874b804a006c3a58aa70cde11ec557889513c12abe5578ad6884315242104aaf8e962434555c24313c9))) (q (ReplayFast.packedGroup 6 0x4a6a069c46901a50fae1f592f283ab194c68f40e988964a82063c46d2b75008601080c702ba1562069c3eb29c5024e1b18aae80431284049889d02ba2c2406980c7002600840618a1d089a009400985a702c2573a049c4a102ba2c2424f80e906c6034c063815d01262c243a585410ade09045148a1f146628b451c8641144103a622681d501a6113406380250036004c01087132b9e058420190ad092611b4074449f8e963652069c0c70c9a07bc069928f02ba2c243368a1c85bf006c00984ed011909be0ae8ab5161107560ea80211eba3902063c0c705be024c0ae86ad0d4a004c010850f01865004137849f0a2b25dc2ba450f818e1286069815d1612269c3368ab4893f102c1b781db09361f4c955435b88ca250216fc40b08d60d8c55780c794b205744de8b0881270b7c0ea80c706b6024c24f80c70d4a1adc250864f1bde4a1c4da449f818e057458481d528f62872242d2bb187d024e04982df818e1acc352849f05bd108638f87de8127024c06381d506b7004c01080bf210d024e5768093018e193c226842106b62852210c01b0f810d6e0ae8b090aa21c7c52a41db889a436a063c15d1612076c394840d06b62be4287817500761b3c24281db00260084210829b052a405c8e884c900a653bc83380c7089a124c2368cc488430d6c57c850f02ea1b3c0ea922f090a46b402f8421055a47449fb890111fa535c301906688430d6c57c81db0841143e1ad8af9090a076c1538421a02e132421044858d661a943ab835b03b6489c263842195be29ec009802101864ea4501435b8e6e07541ad873f113a1f721adc36f0e7d076e35986a50026008426081db08421d4c28a84f7090a05d4146829f018619fc287868520ca0d6c8e7450f83aa41a48e982d70a1d1a1635e80130042030c3c28af5150a284405490551826414a33fc1d5245e489c8d68b1723a1143e0ea8013004229fc28780c320d1180e9f08538890b145427986b30d4a10843a981db02ba1cfc242922710a2210c8fb867f2461145635986a508421d4c0ed84c102ba145427a82a702ea1cfc242921d109e210441a86cf23ee36cc02a81c70db5164e23592ae890b1acc3528753090915be5028a1713e228444fa86530a471ce46fb4515909a1acc35284210ea6076c0ae848596121cfc91a874b1b5d10860ea86b30d4a1d5c44e8e4e86b71b1c95c41db82ba2c240ea849f0a6a4e1429c866d08424ac49f084f703b61c741ad41db83aa14e49c2842125624f8427b81db0e3a0574584822b0c1e28a42a48a328843075424f85350cda076c0ae860316110d6e531854914d5076e0ae8b090e1e1082069c1d5215e034c04981db0ac22bb20edc15d03b61acc352875106b6034c04981d50e261cfc2428f910aea13e41498d5900be3c3a0edc56903b50c1e016830686b71c8c0ed43079dc6163477841db86b6034e314862110c605742c980d3109a1eec6d7884703b5034e2c9842308561acc352851501a60c1c3a840d38a2a1a142848593005a108c215801b0026148c2b784c101a515be28481d50ade1b1c0168f951dce3cbc3c48c3f05aa1cf22b7c6c7005a075400d86e50ade3b6c79d803b0f0a531a2b7c6c70f3621e4a63802d006200e4700950b1d15148e01681d51e6e3e8c7758f910f1e1bac01d86cf098e531a28ac6850b26188424f85150f96148c2b793708f971acc35287d10ea115be2118629085618840ae8b090036497c4bc8acf2b1e280c0e78241144d145628a85930d0a00b4431815d0d661a942b784ed0ea236bc7118eeb1f223eb436788510ab63d5228ac5930d0a158424f86850c421cdc29193710846006c28a87c192f2497a342c15d0d0a0dbc0ae85930d0a075435986a50eae1eec44e87da8f77108c21587d30faa1262389c0130042030a342c6b30d4a1d5c01688631b5e1cfc7758fad109a21444218f911eaa3e9c33fc38d2825034e56780d3052e124a31fc02d02ea0b54793459383aa42ba0aec1d5093e1a6c0ae867f0d1214d2192c43512cd05760ea869b093e0c940ae435783aa127c34d83258d0641e20aec69b004a006c21785f3064a19f40ae81f12b1a4a3c0cd84232a3d057634d83250cfa10bc30483570be60574012801b032e2bb42c9928f1d0e28da2c9c42b08462b3c4298496864b07545b1415d864a1a6c01280130c1a17fc0ae44a7894e1d3a192c44d285e0c9228acacf15d90c96226925f03de1a6c0ea801b093e00845b1865f0a7e159c94780e915da25e49a08853159d095e44d869083ab0754584869b0c12095c44d85150cbe2bb40ea8b09064a19240f7928f0d22095c00d80130f7e023456741db83b62362192c1d516120c9432382570ae22e9c3db93c6864b0c9431f825703aa2c24450869b0d0619f43e38593251e10ac21184988c7f095c0ea8b09064a228400d80210d0a544cadd846d01d218fa342c257064a1acc352875706de095c0ea8b0911421a6c3f087c110a651da192c32515ad18fe24f934e8a3f147c243848323ad147e8fe8489237d14560ea8b09085f183434d441596120cbe304869a864b0754584869b04e608fc11c841484e71a6c4f482350c1a27920eac2570eb626e419285150d0a07542178245064a0cbc0ea825704e6345c405860f0c0e1f2a139c257064a0754139875b13721454342890d085d09ce0ea82571372) (q (ReplayFast.packedGroup 6 0xe7614e8f9f04e21bd40168ef710ce218c14c82af05563c6c7198f470de6017c909802f12c6242446382750f920c1408787810f7e3de214ec02d1dee1b0c14e8f8d09a20e748598fb8873b0e8c7d8829d1f1a09c426886e5005a3bdc36188330e163edc4ca899311fa4cc408180d922ea3aac7698e85039a04641e3806711fe066c78d85ab052e0e7471943a3853a3e3426886e504e2219443183a31e361bf41f283c5052e20cc4158e331f6e16ac1ce93f913850f9614e8f8d09a218a43178fb90b860ece2d68dbc874713440168ef70d86017c1d193791f710e8e02f802d1dee134437286c302e609dc4c983b1266214aa14ec271107e0a7471984d5005a3bdc3618707276d0a76138829d07660a5c1d143b3855209c21d1cf1b00c609c40ee802d1dee3d1c2638f4b1cd24fa4839429d9f723b4c14e91951e350a7614b827084ff0abc71942719ec609c471983a31f3e09fc0168ef70d8600bc26a85e5276e07244ca8f8d11fa0eca13fc02d1dee0e8c7cf86c3053a09fc7b182711c663ee437184d50bca4edc0d081b1037a264c7698eab26620464a47839c87470e8c1f2885700260f947dc82711c663d8c1d18f8d039200b477b802f10ce219436984950d761be44978f1a892b0f947dc82711c663d8c1d18f8d053a093c78d83b709be2aca1f2c0131ec600b477b886710ca108c21886f70e3620bc91286bb1f6e0e9c1c68aa287470e8c0098f63005a3bdc1388e33005e219c218862f108e3edca7388f324f645ec78d824f27010a76009829d049e09c47b1802d1dee219c21a8865084610c41f28f9f0df21aec36986d11b3a0a547db8bfd1f5a3d1c17d838d05aa33a21d9c3b304b90f960168ef704e238cc7b181c30bc90a761d88f63005a3bdc1388e33005e10ac2188f1b092a0f3a13fcf63005a3bdc1388e33005e0a741d883e504fe3c6c24ad1551202241c47e83d529ce1d547db8f8d105e0ecc9f88f9e84ff09fc14e43e5885610c41e7806b07a10a767b182711c6618a4317829d00d63b4c0d883e51f7217341dc85b517fa35e21f2ce33005a3bdc43388650dfe310438d85e51f3d0a7614e8fb91e363d8c1388e3310ce18cc31488630de60f944838be729220c1476980671d0a26b418a8f471f621bec3c087c70a6d0f9678d86f3053a3ee47b1802d1dee09c4719802f10ca218c1ea87551f1a20c47db94e711e649ec5f394911da6019c2df8e8510560c5437d8fb0853b3c6c7b18271076e2ff44be42719ec610ac2188271053a12541f2883b05360f3a24ac02d1dee0e344238fb687cb0a74138802d1ec6108c2188847074e004c41d8fb910ce10c4317829b2702314c78d429d84e200b477b8f631f3e0a74a0983b3805a3bdc1c688311f6d0a767cf8271005a3bdc7b183b3084610ac24a84311f72215414e83d12826074c0168ef7070a0e2c755803f0b3a4e6214ec02d1dee3d1c21a886508460a74755803f03b216741f28385100e058436b81191f5a0bec76982d5077233c41f08be287cb00b4a098ef6853b00b477b838b282509c61388f1b0026093c7c6802d1dee3d8c1d98f47084610ac24a8867086a2194314862f098a0f9414e85c30dfe0f2c35d829b10ba1b5c7cf8fad05f60b54a098cf307b633da14ecf8d098a0f9414e94f487cb18a4215958e84e33e347b1827100f63b4a138cf6307663d1c7c684cb120e258448292eb04e2108c2158495086a0f9429e8fb106660c3426284831a450f961388f8d1ec600b477b8629085610c43178fb9079e170c1db81e91d560e2c1f2453d80be1bcc7a3852b0762120c3fa452b8df62194431882b0b5612f426892251f3d132e43388630de6017c5f388dd27ee45e41828e851f623ee437d87810f0614bc7bc84cb022243421d9c2ad1f3e131c1d9852b055a3e7a295cf63005a3bdc36186e70e1626544c988fd24f64c6c8ac8eab1da613fe01f8063085f072c0464415932a05ca1d9c2931e350e8e41d8fb8865f004c324865f01ba0cbc2158423261e260c039925e865f004c2b185010c9207bc32f8637065e02e473e8359823a4a441abc41b24bd0cbe324851c85bf15ec2f5859e84e7004c17f82fb012a4b62036c42d083e0e92024d0c71fa2068c7ee4025802601b40244021801e4f4a00dc14b2ac5004e0098b0914621542009c42f0042006c0098b090e9613fa009c021004a004c34d83a3065e1a0c33e82df251e10c4211802d0c1217fc5768acf108e214c1d3816124be0d5c29e827286af00841d1869b065e1a0c33e928f0846004c01285ff05be18245768acf108e10c40168853074e058492f83b314950cbe010832f06ae28944ff822714c10d5e295832f8036221c0ae80210746198c1ab928e8037165c58486030c9207bc34d80210036004c20a89ff13ca08a44f68663251e0cbc0468359140510562cb8b090c0619240f7869b00421054512864b0cc64a3c304859716121a6c010801b002602341ac8ac4882b165c58486030c9207bc34d80210036004c11f86190cc64a3c20a808d144e0d661ac8689126110562cb84148c070084301867f149608fc50c467f804208e41d94603804227fc4f2823513d115be2a7855990ee347a2a8c02115ad14ae5378229146d143e330887c82bb1884314869080432854010815d0a562c22250c34904df1194a9b402184de008424fc44b06d2) (ReplayFast.packedGroup 6 0xaa426e8e1a82071b9c314842b0e1626544c988fd24f6043c4b6958f00ce0aa471581031bf204640e688fe821f00bc219898901130c14977404f84e200cc428804d05220aa4702827f0bc9013601688631db6124442887d71dc6228c41c8671009e0a440268ed6809f00b427482a91c0101360168ef3055238040e28051278500ce1d786c1006609c40878259073a0a7417583af009e022402883d9005a217c0268173132a264c4cd88fd24f60f54219845d10723bcc6f6802f04ba262403c8375115a24a41df81b310a23e22026c3af04e2043c12c839d053a0bac0198089082a096c1d78271021e09641ce829d05d600cc04486e7049623f4026898c84b70bac0278863101a3712026c271021e09641ce829d05d60ebc019808910c63714373802d10be1c2c4c9899b24f60f54219875f05823dbc7778deb005e09744c4804d08864f7a044c02d10c63b5c7818f131df60924361802f0f1a1b842488709132a265c47e89651072262478c82cf011226343938f0f0f9e1a8445185090ce2155a044c7e3108a3c52027c033075e0bac138839d021e096414e802d009e3bbc78986c300a209da027c033075e0bac138802d009e01441e3808910723bca027c3af0dc200cc1758259021e09c401686330c423b5c7818efb005e1e343848995133623f41ea8989009a0b3c242804f1d660fe4721825b07ca3c3a1fcc01304b239c4138810f1df61244781803305d6108c3108095198a04345c68a01172e0fe498b92850086497a242c02d1dae00bc370878d0e12266c1ea908c878f1b84016805128d249ec4c986bf0112211477840898d8609da019c3c7075e0bac138839d021e096414e802d1c12384c7028e271c021e3436180891bea004c0168e010dce1c244ca88fd006602544c9927b1c2618a431088391c5e4fb46fe884510a238ac3468e1b020619d46fc8ae50a1500ce0168e010c6618846f8803304b6262471182cf07cb1f3c4c343c7875e0bac138839d021e096414e86330c520f1c29d4089862a015c04443c7885618a4ac7806103a20aa40468efb1e4e3cec01e88a51c8d0ebe087839d1e5e0ebc1ce827105d621447be8f690c5218843468675038a104460c42eb84e20e7408782eb1e5e21447b48f7d09ca0ebe1548e1e85d709c408783af10a20aa417543af875e3c9a14ec29d1e5e3c9c1e383af89c60eba1e3c29d1e5e00b476d86c31df61b9c42288390e163cfc7a18995132623f493d810327da3a4c75b8119039a12a403188fe853b18a4310886309221f1414e43a382e61c2c3718f1885d70bac27384e91ec90966087839d04e242bc12c87c50abd0966314842b1e5e3c9c12c83a312d90966314842b20ea09641e1958e875f2144795428185023da42678e1e8747139c183c2971c110a76428880e84b33cbc2668f2683af00b40eb829d1dd5075e16a82d31cb1043e1ce802d03ae3b9c7b486cf04b20b3c1838e1f09b6043c4604307805a0b3c77386cf00760a5c785932d11e6130c3984259873a075c7b484c3073a075c1d182711ed2218c66282590f061e547ca92c729e50966215862912da04440168ee71216395401d83af1f2a09641838509090a25ba1d7c7b717550c1e1d78259a7c228fc70f41d787460cf4138802d10ce09640ba803b03ae3dbc370878f07ca0f1c43c85090eae1b5c7b987a3060d0f96016817500760b3c4c488fd132a131c97e41d7805a05d443387b703ae384c27083e5059e1a849a485091ee630fc95d89950d7e20e47bb43e589c21edc01681750076219c25589890a1223ec3a792e50dae3dcc5ef830790a23d920ebc30710ce075c35392a30e9e0b3c28484c709550c1e01684350c66108c310830684b30e8c19e8271005a10d431984230c421e9426c851b04b21edc57481d7060f14749d241d78f3210d4215849507ca004c01e84310c5e02540eb808c84b3136412c853d0b2e3e1431486210d1a0444a5542598aa21b8426c86c10f4a00b412c8e3f108a165c18392e3052e4a6476b4597807a18a4215896d2722563a2a8c6e109b21e94433890b10f21c24284899511fa20a416787570dae15449e5934a8aa300ec31986290c4218bc73087a310a224e229ec02d1dde242c72e451b84e20e8c26c87a50a3614f471387b71b8114f60168e010076219c37092fd10f2265428488fd10520b3c3ab86d71c561e8c295c8511c35146e08784d91759142e021807289970cf4254c02d0569125601e86290856218c45793bf00c20234a0f939287cb0a5c19843c790a2253a1d1c6210c66146c19e839d04e200b41d186c707ca1b741e384950f3612a40ba863f007657e2254c495005a13641e28ef1095221447714495805a10d419e842305f63b9c7b482d50a16341a1e3c0130c4218cc28d802d086a0cf421182fb10ce219436f86bb078e3b9c7b482d50a1629f21e3c24f0dc61b9c1e38f030a162b721f2c84504e10f1e26c894f107e3dda1e2c79b0d8e00ec16a870487473db47c884d9108a004c7c8802d10ce219436e8fa707461b7c37386bb049e3c3a1d1c02d1dd600ec3d188511f010e764278270853b0b5c71f427f9e0e07147024271853a3e7c138839d10a63e34269827e873b0a747cf8271073a20f44298fb90b5a3e321cec29d1f3e09c41ce8fb10746258c48482991e36017c9fb82ab1e8d0e8e90982991e35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c40268077021613fc0b9882d02063c6474786e3221d040e08584ff00ee05cc3738103086210ac08584ff105a0f3c03b8173126606cc26e8d7c83670edc4168ea682e713fc7a68f071d324c6c479927b02e60edc4168f8882e74554783410b8c5210ac98787e48207443c74a4077805a3b5c3738edf1dc6267475784ff221e3a2a026c02f006600b40268edf1dc63b5c03b810309fe26747574077805a3b7c76b8ee300ee3abc0da83b505d901de0168ef11dc610c421183a70c4218bc27f85a31d1616442688d56809b00cc02684ff020600bc019802d0862108c1d384c71ab90136019802f0c5210acac788a7009a13447838ec1035a23c2026c4d101d500be0268077055a00ba075cf4d071a3e1a03dcd6119de1ce46b5402f809a09c403b8033005e0a5403d88411c5501ee702802d1c02383c4338865084610ac21887f3071a0e9c03d88351c5d01ee0098809076e0f3c54f807a805f0134138884d009a01dc0198295005a00bc77184df02163bc40168ed700a22c7c76f402f809a01dc1388033052a00bc6c7810b106a075c0758f891ebe05cc78c40eb805e20d40eb843108560f3c0168423074e03ac7a68f07071a0edc6a040eb81d607240d9838d13a1075e7ac8f871e2a3ecc670935322f506ce3d08f1481d700bc7ac8eff00a2504445f80ea82e7539c47a8ce082170134420827080ef013403b88650066219c0098eb900f501de026803304e200b4211843100ee21041d3407784e200cc026884d106a2104085862f0c42167c0b9807703ae06cc2418f4c83af120c7ac41b38b1a13146ab4077805a3b6c7958f3f00ee3d0a0b9c62f0c42167c21584230926352c21584230926351c4318d530c5210c431785c31a9a174c7c488111a7e0a6ca6f411590ce0f5a085c84d070a2104081803f0c4218bc41a810b03960464a5b410b9082042c14d862f0c52171c218842b07a204542118493005a06cc0b98ee31d5e3b5c2d78483295e35d20d9c62f0c52171c218842b07a23d3475d8eff1ebe0ef42d88d851aea0d445c941738c5e18a42e3838d1f0e3b3478a8fb309060ed42d88d74822b00b47918edb071a3cfa085c6290c661ef43e98534820700b40818edf1de20e3c745410399960e341c88e9481eb00b40eb8edb1c8e0b6479b407b8e2a0a1a026c03304e2013403d80f50206004c74e802d0862108c1d2895b1e5e3d44314842b0c42124c92f84830372316c5fb81f9010a39545bf80f9044239ec65480951d224c3a081c0f500f600b41598ee71ea23cbc21186290856124c241810b03960764ac78f7d02e6045416782d51f22135c0818f68822b3cbc24181a1005a3b9c08a882882e73cbc0168ee7086a108c72a82f905a604145b2410b807e019404640f5805a3b9c7a8807b056601941c58e9d01ea042c0ec84c51ef9042e0168ee7071616a474e40f5807e18a4215842f2b1d01ee01682ba809b00b40198271009a0adc314842b00f6563c07a8f5080f701ac127802d1dce387c0178f5100a603d403d81a100f222fc45e88fd2662539c7cc887b1d3a073c7be882d281a3e7203dc07b1ea103d60168ee71c3e00bc43184d305023df43eb86891086228c7cc81c308fe0e3408a94e680f7004c70f8053005a3b9c314842b159e21ec74e811900f639540218027012a25b203dc1c301fe2c8a026c033009a01ec149802d1dce3d447859329001e00fc74e89cd11e649ec99880f51e66042c7ce805f22f1042e2d585bf1efa131490940f59e160ec48aa407b805a3b9c0198f5104e2108c2188ec500f60e141d382930d9e00ec785805b04ba23cc93d9179105a3e7203dcec5009a00b477380331ea203d41c6838b1f323a7401f82931e16023401f801702c2167403d8f7c81eb013401982931d8a3d442158431079a3c2c1da81ad17e9013613880330099028e90b94e6809b00b47738f51084610ac218804d1086074c48e8f99106e17ec762838d1f3a0f442da83b91a8501360168ee71ea2108c31084310c5e3df402681cb074a3a741c585a1098a163c6ab404d9efa18a421584c52b1d00ce138839d006601340858e1f0552042c70f8f2f01461044030802d1dce3d2c14b8e551e160b4c02f882911e649ec9fb852f1f29028e79781731cf6042c70f8629085618bc07a81d103ba507c76280a31ef903d679781731cf6042c70f802d1dce10d4211842b052e3c2c198830b0366018c7a58e5505f203d20d9ce7b0c5210ac762821d0f3d05ce07c8e7a8217218c0858f2f092221443eb88a31efa20e43388f9d038a043e02984d32785042e41c8f9d064e00b4773802f021637a2026c4c70099040e3e69354809b0134081839d04e220e442886c10746264c998810f1fde3c62087c4cb074626544c988fd2662043c3988f06821f00b42d6940d2426012c2088ed71e9653f4721410384e200b441c8297021e380471786c30dc6040c42893b71c36264c2d69331096d043e26a8271107218a4215958f00d60f0c087842b0c52563c31788510822170c60b88c5038a06dc74c410f885618a4ac783c3009a042c1ec8863080e10445c08baf171a50ec591410389a214aa027c629085625b2026c271009a013c77d830710721b044288f431e5613a479e89932662435a027c6c10dce214446d84dd1e5501361388033009a1b0424888510fae2114027810309c2) (q (ReplayFast.packedGroup 6 0x1ab64eb865b00461ab451a822b160d1ab6a9e953f110e347c586467391ca5422295c3ff12b503662068a87092610ec224844d09362ab44ad871f14ae2c340f58887049e094c44f8895106a2c1c58894df0ca62afc1ba835b153a03641128a6c833b191c2954023833a28d4008819d0c32006435b808d033a186435386b90d5a201c008802302c21aec2f986bd10a620ec3398049a18e01240d681b91f991af630c840d1f8d1aee44f840d0936217415686b28d6f159c3ac46b38d6606ec0e281c71fa11ace359900703723f52359c1c3036e43ba0d7c1af0d6606ac0db90ca8d6706bc7ea81a31fc11ab630c86a58cbe54320d7c1bb038a06bc7e6467f838606ac8954673849e00640118253032e4adc0cd46198c32284a31fc42324bd18ae32494308c33067451a823f15a90e4e11f823314910dae3068760833b284c306867306d606744438b0d11162c44257823914ad06760ce86730cfe284a0cec19d06d619cc2088a130c1a1ad43579521258e2ab45868619157e2a7421e83db06ea115c2458947124a08e452b8649259e114cab98afb24be2c443c081270eba0e4c2c6920285a31ad4353926308a61d3c850419d86d619cc2088a130c1a1ad435387510c7e1a1411c867f2a4218ac0ce824d155a2a1c55f845707b60dd48e2915b09163c7479082d1266d18ae33188870c551a6e1ed8abe8d0b0d2c1a88a828c7f0dac509863f06e219cc963867f845a29b233ac65f2a090dae33984111426183435386b911361c7c1b5885d100e2d541168239147519ce56a863f8822183435386b9113e549431f82ad10ba197c2a8464b94ae0884536463f8822227c30681e70c7e54b228bc0ed0a2d18fe00880230c8a19240b1462b815a295a1b5c60d0d4e004435c801f11361c7c349895b10ba15c41b58807018656fa30cc33d06a2168c5864603849e004400c824d170e256a2f2c89313551736408855a8b7f13242618fd28b6306b486545a38e3e256a2cec65f0ace1a2a2cbc66727e5036606c947e8b23004400f80bf27b6030a2afc44d252d156e1ba94c0837b021413082b08363574c5b641a5834a3f7c89481bd219106960d28fd3036243b20d2c1a7034a40121f7c01500160302041c66501050ea61bb83ef07511546a8688068a7b11dca26453b8cc220742f989592ae5133623b84cc867f0cfc99a452b8cbe158c34844e7889a19248f484e724bd14763368277a4e63dc413b4093881a024a28dc583031a171a285cf33001e5372273d58d090a2e0a272c2c30162037caca44e3a6a214bc06444d98812078a269c661113211bc44043378efe0cda266c663289a004c98744cb8ace1a4a25bc09d20fd12be324959689571de43b9804e8953539c3f188f31382204a1dcc3b9076a468224ad125076e4462123c07d141502060438081004d062641281891ef501463608051048e3992242c0950086004a219d2730836081a217c81f1529108644d8420865f158c32f832f277d01ce32e949c8027004c03944158026248a1fcc01327f90f96009945a87ab004c85143d18026400a1e3c0131d2d0f160098f928787004c73943c1802629a21dfc0131b8d0ece0098e62875f004c3fe43a380264c5a1cec01320a10d4e0098e90864f004ca8e432380263e5a190c0131bf50c1e009932485db004c70842eb8026393216cc0130ec90b56009872085a7004c7b042c1802639b214ec0131d790a460098ee0850f004c1e04281802639f213fc0131cbd09de0098b4e84e3004c339425b80262a3212cc0130e85092e009876683bb004c41141d78026577a0d9c013259505ce00987408217004c966410380264e0207ac01326d5013e00986ba804f004c013403387e24bca017c02f098e00ca026c02d1ebe3bcc1c68fb28067013c026802f0e0600cc01684230c5210ac310896d2b1e0adc08581d3040e3074075cc7d04662eb203bd285180e2e5c1198c6a809f040c0178703006600b415d8077009a18a4215804f03a6563a027c10300ee03ac1388033009a18a4215958f005a219c21a8633084618a4431804f1f4a1edc3e182fb0a6e042c07a8d04809f0194027810b0c66108c314842b0c4218bc4bc92dd092614d43448288821700f49c84103852609c4019802f009a210c360802d02063b7c2ad8e008207504c081907b1c1d040e360838d0ab638aa075c6330c5203ac191832081d7004c1388033005e01344328867049e09f435d80eb215e1c0c0168843084610ac43186890926228c3e686dc81d709e483a8033009a09c431984230c5210ac43187710d8a14da06cc36306ca228a026c077005e00cc138804d005a3b8c01d86c310ca504c9db838501d6265495d88fd095e30fc4148589100e1b5c7c082d5290a1ce479581b31ec9013603b804d005e00cc13880d902061b94361862b276e443c707899513263a540859331104d040e3d081030c5605ca0d9c7d71b8105ce314862f1c5620b42e183b31c5d040e5ed87a10d862194a0993b7070a265495d84af0b1205cc752882d100e0a4c36b810282e718a4215958f021704640e5803f06a50366360802d1dbe036476d855b0526380206cc6e50d8200b476f842308560cf49db862b221e264c7008e8b266203642498eaf038e120c0e58c0682073a847498ea70dc60f1203bc4c7005d01360178703006600b415b802f0066) (ReplayFast.packedGroup 6 0x19249e2478f913e02b23c6c5ff11851de60eb94b88ecf00bc31b476588f60a1a3afc54126390fe622989cf0162497c05b83f88eaf04fc19347558c92114c4e7848524bd1d4e30e93268ea3198c32486908e7f1824a2147278c1218aa373c6692a851b7e1bb83ed1d5a3bf401346bb858610741be82fb0e4e011401346b98ac64d7235ac7b1136e566210cc05f098a5034a0482188d5f0d7452043538cc60d4c98746ad8e2a097c93386df123e0b1c3ff804e8d4f10fc9dd468b8cda1404327827106b210ac211930f0026497a1acc1ef06b218da23ace1d08ea4cf40104685804e056c0b080b11035192e22982068677109419d450f9126143a30cc60d1389180e32f856328f1164689985ad2255157e2af859117a204d460a4591825a04c463d455f98ba2fe40978d568a3b1cb49f344e7807a01849b7811f1e950e461c887fb04b9133636b872f009d0046008873e8957004428e448580221212040c0110101105600884aa87f300442664277802209da197c011065d0f9600884e684e7004413940138022004a1eac01108290f4600883f8878f00441f243c580220f521e1c011078d0f0600883c48767004471243af80220f0a1d1c01107810e7600883b2872700441d7435380220e8a193c01107390c8e008835286430044193430780220c8a176c01106410bae008830685b3004417642d580220baa169c01105b10b4600882d485830044169429d80220b02143c01105390a0600886e684ff0044143427180220a0212dc01104fd0966008827084af004412c424b8022092a0eec01103b9075e00881d6836700440d94173802205ca085c0110215047e008825a82070044081404f8022013a013c011004d03665cc8b3b04462d4201bc2010406106c011c61b261d007e40e8e1c8023047c01b802301b219c4008801f0d09047e01b80d915a901362329276804700dc583804d00461a2cad986028023036402682d1023e0042129c6492a71036602680d90d760b4200fc04d003d00de01b8ad5081a00dc56a804d01b2112c24d849308da227c1e88a0b13d608944f34251857e498208fcb0715aa223c586404d823e0dbc026411f84a2284c08f8ad484a3094401b956b009909461288a1314360e4c324804d0cc6094c12b439384a2284c1c98a2284a715ac0264251aad201360268b0c849f1824a18411f848a2c1a026c04d14262b54122823f160e00dc51a95b30c310136509811f160e0da432586af0d4e093c35c825304760904117855f14ae28d4536844d0b22102c5b48b7513aa094494b8807155a2bfc4158abf16222044026464b88da08bc536411f9426157c08f846d14da089c1108a350d5a295a2afc1f10c95047e1b18a13023e2c4444c88ed0045047e54e86b50d5e1a9c35c88690eba1e043a8811f14da03341108e830abe295a3a8c89f0b4e008a325c1ef0c951d2e30594308b2311440a5859128011d0e13190c28e8322345e345f18be24f2239fc0e101b6009c1d18ada8e7b0ae402082b28e63529c97394e68e571cac987450b83a6142a394c57d25d11c9e1b092888e43003c005819a8e274f5c5f3470f911a303a385c1fd28490c861f88320812711ac04945a78892169a384c3dd287514ae322852a83ab22240ea46bb86de1aea039c5eb00e5146e334851a86bf112c1af43eb88d20faa16fc64505bd1c1e32d8e0c885f224c217432588460c92382c02d1d5d0c4618a8310858302dc16046ff9ee2396a373c1f11db90c5e22e831685bb07b416e46e388865072370c9df1e2d0c86238832087ab11441ea43c585b20f1236fc6d11e3d1b6e6188c708d8f0dbca9546c5880a3a6a148c25305211afe0b39326867311bc44a83388aff15fc2d046858d0a27f45e98acc8d5b56cc011425184a2094c431846f08711a6e23c8438892b11e424a468b880e008a2d1c60b0d2512563bf833287a326c411d822f14750f3632984a0877b1eacacc424d86021f4417c4247875a212c1d2403794ae08e4509401f8822168a00cc5f10d25004606c824f00220064129824d003e1ab40d0841112b63ae438f8723092a00dc1c2824707a245c41d581cb12f20f341de83b9106a2694912916b23de1e848f14247849e0934420882f234645ac8e591f1076e1b3c01d94e0806f0364356841112b61c7c24a8723049e094c30c868b006e21048d191cb048e47c41228231076e1afc4f5468b906a48941238245140100de06c86190d5a10444ad871f092a3ae4127803703960f4c1dc89f9048a2ae201bc0d90c321ab4208895b0e3e12543918eb9006e228c34586c50d362aa412289f68d8b09348e390df22b60e4455643bd93f208e4523403781b212540d08037077a074c42b46bf93aa27e2356c6ad080e180a356c0d90c321a12345c24f04a611d4a6f46858d0a28bc5054685848628d2295c65d0bd61a2a18cc861057e1d7418c405b907e27ca01bd1cb049e093489391a322d643ac02d83b5071600dc9b4903323e220bc8f74495892a1a144f7834d141d12564fe8ad1069e29da1dec0d9049a26949128aa315864424681916a81b3094c12680d908361ab420183a70f4e14aa1dcc6bf0772125488f43b9877a0ee48cb46bfa3920ee489246bd8f6a459235dc40d0b451ab606c846d14da03642378b1101b211ac54e86ad10c207b406c846908aa2ab4543831d157d))) (q (ReplayFast.packedGroup 6 0x84243fc22f04822f82040c5f901011f0607a8438879b08bc12080db17c208bc93180db199213645ba822f01b6333406d822f194e036c26c83392a82152c20785fb10be08bc66c8cdb079a0754329873713ba25ac9868cc50f8202c4040858302fa4c9a040c027010256e23e0c3692929136606d8277174208c45ad42bd8bf6136213bc24501b608bc66040db83e219a4aec887f08a6498c13b8477058649cc98780db03ae02dc7b582010c96011c31082f9060210e41b0925324b109de43f891d08da0af413b88872b761f045298891978e1ef64448bc484ef09dc3cd8bc68bbf0be417e86d124e909de334926304ee3474329893116fa2ee45da85df0f7a22445e2493196d22ca215ec91d08da2da443f8241057a221cadd87c114a624a66168921911230aa15ec241123a0af45b4833918590af6120891d057a21fa3e0c7c106a90af6334846d261e06341aa8b690f7a194c065845318562fcc2aa83cd0eba0d2439b804d057a09c405b95cf008e0c0248ec921123a24965d0892384862ca2373c4530c9a17b432586e724bd248648e93068f831edc3e047418e822e8248ec87f11fe22aa481c1831ef522aeaea84252bae060c06e83270eae56b2448c1d50a9221da00dc453003521fea1f88231a2d153e32981d50a9e4c049864823830617ec20881e5010a17ecaeb81830cd203744558326903f091463a480d8cb615342504801802e002c0b047eb8cda520414047db81e640023d3c0b7004d1dbe30785748e57205416c46a78fd60d9e090858684d70fb412f83771c0601b477e826b058a051401342db977e208c16d86a7124234341a08d35069e0d9c6ee46a785b60cf45df8da506a20d146ee8d350842200222bcb5f0ede11e438f88911c0e21fc40a825688330cf4a9f425b88ee0b0c22988ff06321e9c12d83231f4249ca18cc179027e1caa16dc2db1206203216dc80d124234344118bbf1bba0c6464784571b4a0b6c6ef8931103e111c0f589310eba119415f886108da2e0ca9080cb1b0e10641ba8d670892568a16dc4571b4a24846868bbf0632323c406882305b61f6c69a42db814a24a449895b11ace134c404930b0eb65634a90816705b6361a22bc319191e08e45df43199bba20344908d0d10462efcad98d670632555c1f2844d1bbe334422b89251a69115e233865b03da218422182bf0eba033420c804d06ea221c8de8d86863324846868823101a56cc6b384431bba2efc6d2822d19a254846c3845707b61e646ef888b0d4e251496383191a6920365df8ddb123a2004411880d1bb62efc491893388da24be44e95a4901b376c5df891d10022efc41189211a1a376c6ee892f1bbe20344998ad31a6924ce32985550eba0afc6fb804d0e7203346e48cd104761f7c647492f9bb62efc48e882311662002494c0cb019a4d44668492588d6568a490cbbf104624844928929191e24bc498c22119a124be225846d2b4524a641189212a6224923c7c60d0f1d24966d2892110462efc492822d19a124964828239191d247611d8c8e9003376c48e8bbe85a320041688827882a209a490cddb177e2484491c22f19a124864118bbf093e376c48ec2451b492436351917e9217018c0cf4909a74214bc98549058c9223fc229811f24be00543ab4903aad2208a47fc45324d523d642181e691e3221c3ae804c91db1f3c9594515881e3ea444e8515089a103c7d4846d24ae19b414392730292021471e95cf03ce187c022884d1db20ada092c0b10c3a0c9c191812486cf0d9ca9f47df8cda3294327868b29661f7c21942e7881e11b47338895138e1fd4143871b1e190b8617082e70871239641a871b082a387246dc61b1c792366236885f050d232639184f890bf052405b95ce88431dc42b584209047308c5df885f1846208c5df8233044e323c1f28cd09187066c3708119287922be43292f487f319241fc48a788a61ff2440d497032d21f63ff880305a521ee36884a690f30da43fd459d8c12167242fc23f1b4920c62838f9a904f20b470e48239046376a16acf7505a9208e5df82411845207e9638d349037101c42e480f88de2254ac3480d911237723cdc8950f351e66324860d2ae512bea88864903de218c330930b09a622644aa84af0a4e1e64ac98636901711dc29e930f02f2096a3fec64923d2497c021835388e60d4c04a944c8d77095c35d40239ed64a1ca00814b0c3a02c41918023084a049419347fb88d20fcc55747f7902a0f023fac66b1102205416847f388123a323f2c89f03391f8644d86188fbf02cc19147dd91264b123edc89925891f5644f951e8fa7208440b804e8f930fdc9e845978306165a3e1c46d0cd21f0c1aa4185830a1f3a373c1570f92121437347d18ee21e8210ec66903ae08723e7c0b30172009a09ec09503c204f401e80268f9b15ec32685a10f9719a42bd81570f9237cc0eb86e68f9319a42bd864d03de085c939843303ae10aca2c47c7857e0132345c0dd0d151f0e242930e8f833dac13847bd913a0db4a5e47bb830617ec0a584d88f6f160c0c68145297d08560a68205194a08523d5c46d050d0856adf841d01663a0419180270836181c09e82148f4f11dc12d82148f4711cc9fd410b821645f23d0c8a300f909de226846d04ed1e7e44e85a68f37169c52947998cfa1924a6681ef10c64c2c29380f08f2b) (q (ReplayFast.packedGroup 6 0x16e22f2c8930192179432489f492cf253c2f989672971285661689f79856222c60749f58cde11ec43193510a621bfa488c9f51b351b0e337847b28163dc477245238486148a31ec243046e320a121c24312221b0c31e824113552446488863d143e221ca764911942a24444fb863d110e3b1a51ec44d29d5244636189110c79267e224951e8d8718f444386c3133e346c20b86c29473128c6624a1b82de05b465746c38c7a287c50d86c3147128ee0b788111dd128e61208740946f4ad47744a358946364a31ec2430c7928ce1a38345178909ae431826a946305bc65a4a2f93ce2dea516c3ed2abd18f6120863c944b1e6c5124a2b82de05b45a5463d974218f41158a250f362d6a514c239193518f6121863d128709045d0463d8c7a250a4ffc46d06d227fa31eca1f08c60b6c1208a1b0c7a286c3cf846305b6090451487091711289e4c2926f157a2e5231ec5d90ca618f4515867b258e289a515c5491789289e4c2926f144e2df2361c46d0d8528a636a8b94944f07545e24a1f846e28761208b42942f22346e849218e7236b2231c463258e285c4908be0942f08c44908c0f08c624840498a1693ff10345574921848608ac4904025805a00924b5ccc1111a336a490ccc108c6024c50a4911845619523decc9b1112325a231c9ff0672118a288c7390a921444488957488c7118c60f852384822ed2231ca23143e27fc3de846306aa032c6168081185607544ed891904a22fb2231c7bd185a1ef450f89210ca61ef450f8081143a148c3388c2508c51ef650f87bd128709045e347bd84821ef43298241010206c45e285491bee2db2288c63d12d6250c28845238a92148a512c2371685288e5f9824116f928865e6823b1639287e4ff84d908da287c3618a10943f27fc26c846d046e09043618b42943b2c641178bd6943708ac50cc24116b5285e1128bd4942b08ac11b8c3a94272c6411d8bca94232f54507c23b1651230639c8c968dab1134ac040d381a6057a363c6d517c1150e2a1854b17590c76232886106391b0e22686c689ab1b0c26a88c0941b1ce45f64a0b8e7232824fac88f1b9d027e07a809e84d7114c13549f183e65452273c4e727c11d5e0a487568d5b101c35649e793e227d21cfc45313cd0e561cf83948e53113cab2401b880a006a210c411257d0d961b2842084a30d0c12845cd90ca1ca2230c4610b992826324874a901f112440746af85861aba188c86106210a7617b829c8b9b05bc2e643bb904a0eea503c0cb0a7119ce15f8672940b02ac5b24a03825e352a3d7c7390f5d280639c8a2a93ff24944fec243048a2ca24fcc1d7261d0cfe21f833e93ef08ac6604925981e09044924673888e07ac1ba86728f5f0d0c3d749f593ea34a41a78cdc93eb0d241a08cfc928f49cc21389470865200e5828803009d27c61a88b6b06963392134c2690db9268e2fb871d134527be41c88510b9127b641c8851289d0146270805085670acc15c80410119009616180248f83184c3e0470190421c02396c72d0dea1ed43c049eb858e306a1bfc38d2add0096141837f004a10e235dc06725a50dfe1bf82850d7527a6368941893cf4df43d349e584c23cb2036c25f00da4a4a4f0c57b13ca278404649e5807e16824f0c0632a852756332930f031a09c24e8d1cd09ba473a418c4391062184c2e345958b2a477a4e1c8650e8a0c92240c61d0c361202034c06900c20ae24e0c69f177526f6318883093734bc417e49b7a71617224dac3ef1e9526c631e8c1e87c752941f149ad8a4e18da36cd39300ce172217fc2ff0db20be2418c62f294210e204fc0270f4e027a162c2c510610eee3e9861307751be642688350df239e42e449ab9742223c5e249a99352223ca6849a99b6222246d649a7831a0e0a4d2cd731ae2128c6b749978c3a37fa169c2d3132d0af60c195d7075e0af24d1c56909e526761a883451a75266e38d94d88b2b165487149978a02159429a444188822d0a4c9c0410db9140e0f992f8816b140c05a8026931b26bc5dc469b90c60b0c34d498980ce4b42365c45324bd0e46915922921f2165436587e30721261e1a2835117e125f65dc8975976a128c5d647cd8bee1f323a6c57b264d1d163a68745009d140e281802692df20f42e443ad875a20cc1d2496d87761d3a1cac02d0729253e058894e92cf09c44b1c583264d256e01f84f8860300b4180450381ea140a4a7c0b703ad251e30f809e92830b0c1ae89408fe316043f8494188a63bb249eccd3264d24e62fd8a92923b061c48e47a781621e9a1e6c7712931036e161835d05f1020604083cd044a036c5a14931830e55321e6c93901b7036c040822f04ef08ec61d4081810209dc1e680db16b609de06d887f010302040748277126209dc49cc0db16b509de04080e904ed24c61188ba0923b05f4013408181b6020426cc87f0421020604084d92a82247419c8890923b036c26c80812a8208bc19c865599b6222466c446396b208ac59343cd84562ca2040c0db079a0204108cb2904562d6a040c4d916ea0f345dc83cd16fa17ec26c840f0d7e036c1e683392a822d6c32a885f24c6118c5e2891d11de08440408a70923b2774acd8bc684231afc26c885f01b623bc4b5930d198a020610880b101011afe0be813f03c5084642f95cf0c9604fc30e861f01020b1404f80cb0d7e) (ReplayFast.packedGroup 6 0x288e4468dd88e1f1c3c6164a21898a47b202dc85100b5287681285b51fc10bb699782ec9433211c1d54a13a4aa16d48a549bb84ca3c024aec5b5226d250e224958889b3008c26c48778ca2155443b8ef492331a8c34f882a91eb218c33589ba90fb21f4607488999b2223c6604765845e08945a1454f8caa336466d854f19991c36a628b5884ef09dc5ad46df890a07921f8ca1917c10f0e13383bf84620eb61228b5a87070fc4a2f4267998208bc5d041d58e3621620c0d0931a35031e3ae87c68047008c06381811a321c3469541819446031e0c080c703aa099c011849f16fd031e13381d50302008c1c180c707860eb2063c887018e0efc20792c2818f221c0638d508707099c0ea818100460e0c6a883c388962254aa3438384ce02040ea80230302127c6a98d4d1b4e0e0c93192cf1b2e498c9678d491a96152c2e8867b24ae26147b38d3e84cf06041338b88877f353c4448d52870708ec62d42e58fde0e0a133c1d5077e06041e182e50fbe1a8403d846d2b4a103c33887ab0292021421081e70aea29c44268843106e47dc87d92272462015426382668d87029c0528cea87870754ad783bf83020eb60118d5085cb08ec63042439ad622246b641d58302008c6a8824303aa0a46336844d13061a2c92d426b88da2aba0eaca21046e09045994181830207543b2826a83030754135926904d6075414883710302271c23d87ed050d0a4671d81d484d7075440781d50cde11ec43181f11a2e4d44a058f7108a2539406e8463073a080436f826b1ed60a441df82e50d860f0c1d6884513e51b7e37091210dbd100e2918c0e83ab0754386802303aa100c01188ad84762e82201c4030e1b11b4acf84010f56053c751808511e9100e63a8451040a368c9f28d9b0296108451a42d5930a49bc55e8d7683ab008c0ea82d5181e250c16ac44908060b545ea87c3115a11b455784490cda496c9878f7101ba0e74ae7870d12ba3b9216ac46d0a460b5450e48ad88da0b523e1c46304a3193ca6687c3040d07560fb866d115a08ec11b8d1716562c9c23681d524e6276c065891904a23c4450948cf8eba2f12456c1f70f3e345a121cd6104862fea43ec88f1855209e01e93ac857b204455e937714e5008e12289fd057a2e240118a488ecb4d4423d84090eca0a1c1d78e770fe61ffc41342bd848a2e2412289fd08fe102415e8a4927ca052ca0092870c3621f493988cf27c222b40f389ab06e228bc35081b12b9121f623d8bc6857b27f4122847f0ce221a4329888d14760af416d8a49250e186c93f8a2710fa0dc451788a30d4206c48f5487da50e114410282db1e821024525887d149e19ec2e88bb8949f15049c24a4b9a024ab41484a49848a08f45a14a3b848a08f49f28b428ecb11ec3fa87f3029e1d9251bc7df1ac1233e9f2905f280122b671d8bc68a6f1594334850104e214da1c7d0e507160e3c8b195c123cd14961ba845d115a149226bc4d7119d2836007800b033d259e80581b721e5252e06488351c39135e26b84dd13e923a64749377266523be005815a91d3195c51d48e391de1c1a1bec37d0286553a469c65708c220440b78a36914322840e181ad1fcd228680681ab226110fe223959c87cf0774027421d8a0e087219fc43f067d00261f392eb0011116e22d894a863f0dd41ed831e91331c6c13182ba858f0b1c75847ad884237542518dbe8be323a422f432d8282053c0134051984e0cb460f8051113e18542f986930ace30842518c1c8737159c1cd45738692013218dc75d06921ad2171c6492b51014602888a129fe307c02888a105c62ca46108bd50be2029c52480c50ae6169c60e815f17f6151c09a856b20790b8ea918051983e1a9461582e306362e0c065889f0b4e0f9416d8657165230845ea8bfb014e190c46f926f258e2fcc232875d00a221d4506955114950c6e2f88c210c92093c51c42e386360f9444f85a702be198c2368f712b1a2e0c5948c21185a2f545fd854d26160b8c053813528fa14bc81e431b8be212bc61640518692153446f88e31226234c45c831b022601443d645f196522f841108bd487374e142f8432d981e0cb4613956b149d0cb660f8c0f184e0cb4615839b258e2fcc1cd92c709a6294c5288a1514ae293c3ae8649139e093c05b889912ce19241278c1d165230144e780a108a6497c16d8a4b266627644ed892b11a622e43d8870314b2032c270811294b352e4a43816709fe01ac4c08bfb080e39ba52bca53185929463318473289a29449874a53a6a2502c528c755149f2f5411c8b28949b224c064432d984e0e6c6158c1f181e2fb45068b29047202a45ea832d185a28544b485e5a58e2fca196c64926a238f4228832c871310bc2f2432d981e287c9a8940b17f64b1c6078bed087e1a841b88bf31e623cd482c8459057e0cb4242938f21ca01141c4916292d315344b4433f867e55d21cdcc0f17c208b4594433f87360cfa4fcc66913f1292e60288111845292645080c6948f198ca8641dd88e209e41fd81dd293d291620f82c91c81184605487390c220e1a51fd3c50d1e14a42de4969894218463088968943f0d341a88b1893eb486c26f901492ab14a419a48998a8a153459145b9979e302409a8bf689a7134c5f789871635134e1a38349164112be44c84d30cc24c2c43181ef0c9212bc05689550a4e)))) (q (q (ReplayFast.packedGroup 6 0x8bc4484243901e08ee11d94270306221c1218cad004703243bf8022847708bc118cb89030708c40c189a90476060c1188891048224a211dc1830462221c448840f04764d0411786548477060c11887bd047622420c1c231284e060c3a082410e1d060ea1382310e8208bc4b582d903060496092813f0eae0c6400a87a6824b23fc143842508a60804092925e830708c4a138741045e25ac16c821514461f7c0c1871f094622342b484fc863319b40a4813f0eae09c44a3421588220814303814d042a56fc20d81e727c2145414042d98462509c3a0823b147509a66228cf88307285c6cd413dabae22ac0c1813c846308c41e18863070a221c33889ab0cee19e4122822f048208ec444887d0a8619bc4f980c908f63be49a887df0632205483a873312221a842a7892108ba279c1e882d90e3609a4208941a88bb476c3b791d0863307c42298f7111fe0c643e04231910e4b142c58887042227cc4048ef90cde1e6c0f8833910c60b6c3288597261208c42ec823718ce31641ba845d02de0f742ad8555125a32244b98e4b25d1165e5a182371651162e52c8211842209dc459887e842309dc45982108787105c1e1456f86c24a721e1ce3b07851556aad8a7282c728340b1454f99fe223c689454398ea223c64b452382da28c2288c5b914061366096813118dd134e51a8da2887f128c6d1432d803a10141968728878f25fc2418990875b247418743a98f06134a112c22517810e8e5de8658871f11343e142e1805a0b820eec6a303b90946226825086fb26c402842e5870a1362091c12305c90b460d085228463068431e409392b60582043c231010e2dd41c7408785a208bc049808719990b465dc809392ee021c1be82312b5e024a0f9cb5b178e200c5ca4093810e08c41c788b30c7607cc1178bc7178a0b440498b7c83e7021c1c782311166331404981f2844b1c34117822516810e3e04382778eca09da16bc38f1b3e0b5c827438fa30a162c8ed43878dbe079a1bec5dd19890c3e2078f3885a3194c2b78cc4846308c40438266846308c404383ac83e7153c65341638232058a0e9c17b06f9038ea84890f087d031e0b181f328e1021e04392c705ce031a043c0c71c760b440e9808714e2031c9a880e301ba06cc2104309871e4712043c67103a6031c16892c7145e0dc423d866f010e053430293511ee256fc8eb80dd27c2235c42283a2810f074c06382d1258e0dc451786a10b2e0b6c30380c508f619c41438309239a47442eb81b11672021c7df430988f60a1c9a885750a5e3dfc1e342d183a6031c0f8866f0b9a11ec168847b0a220a1a063c1d3018e0b6c2f7857b061d0a063038308818f031c0e983872b7e4e9c102841d1d02108c20d864d0502003401e83a8870f1f7c063c3872b5e031a1c3c3870476207a1c3c0c72b5e2e8411e881e818f074c3388543018e2dd445183870c0a1a842aa82451b5915561228cff0aaa48d439c86248c0b081420d814d0aea0a1c30280870b4a079c42484f88c4b09146cd4387818e150c5e38bc516da074c0d895bf0142081421d8b750ca20e1c9639257004628bc5b98a4f16e1150e3ef80c78a86031c92b8a48818f150c328881f08da19b4963925724e62cd46348c431b16313c065834f018d150e96380230a86074c3038625081e1eac0a8808503cd189611e81eb14a608ec5cf8b650dc62dca2a5d13d0b5e488a2a1c1d30cda207c236840f0f563dc400680850745145631292728a23054446b43a988220e8a16ac43d149d074e44282d503a61e6c1d48da283a74b1c011888505aa1f7c3b1879b05b617440e98e3b0a2a091467f8d9b1b5a110c05485108a2b091469541d3910a0b543b182db0ba21e6ca058e670cde11ec9638e2d0fbe05e49a88e3b04e228bc1b886a1036205248ed919f23d643940e9805b106e210c7ff91c500aa26848f342d594c2221433882d5089a145216ac54305aa09146d1454397720b564428a5714c24b1c16a82db110a575c0c185fb115604f60078149027a00da16ad2570a86091416a85550a96373c4998d9a85ab09142e886530c7619ec4c282d524de11b455e892f1a4221dc6c54543a4ae289c5da8b950a860af40b394b301ba1d5c2104a278ba2194c31d8a270cf5295e52e8a5714ba298444282db0ba24b1c5e380231b6234f468a8dd108da24bc22180a90a223792530c7df110929761228bc694af2da46d84a4f87b6116a442cf0514ae08ec442823d14b22e82442ca57047607ac52d8b69177e4b1c0118a4f178e2df492b88851729296e11e88ac94af295c40f8a59a58e0b9a52bcc89103e2da452c95af14ad1dd63ba8c6694b3174416d4a57903e2da416d92c71936325c62c88771685207e40f8b42910b0c747a24775991e2af464d4329998a0bb666484a319990b269f29401274e4484943861b02961144204847905da1dd4885819f007a078c06182c9065238dc16c95b5106e22120a7c14f010e079a529ca53168a08f45d14a538476091463b4a51a58e008a527cc4d04762db2401c17105791dee165804e875309145dc42ed829611440f7837708e20bb41d4477588122c142fd881d1cae1dec3ba82d910064d7c42c4a4b8116079249ac067268d074e0e9940a87430e8449a4a4984762e52511ca231b4519663278659078922366c9888d1b8928ee64d888d18e9) (q (ReplayFast.packedGroup 6 0x392118c22f2a4207f63cc8cdb1b6208b45e340e5806e08bc1fe82310c1a1d84324931d0cbe16ac07286a1059607f2118d43d23d216140a4813f046107f61178649006e29141fe84710c1a16ac0f79121046e079c0a481fd260622bca994237807a4c0c0ee888281cb197c238864903de114c161811f115e10e400b828301ca161c4d6833a8463009c20e8fae845f08ac56980368457008c01b8211178608b48c04037845656cc01b8d19045654c4117822b0f321924ad98037046218643f089051ada4f0467788871ad6184451b4231845e08acad98037195a08b46a8422f845656cc01b8b88845708ac0118bbd27ca052c3d68dcc8457008c01b8d6883db33540f68210842b008c6b441ed845a2f0a026c41b1c7900de026803703da54841f286490c321e643f089051a4234ac4438d3d145e0b520f6c0231a7200de0f6804d006e54841f286490c3218343cc87e1110e45b42a0822b120a1f7c1a282150cae0b546c58cf51402360210acde51a2a36346e880a907b60852115cdb11b5a195c250822b0fbe366a115c921024a33fa10ac739067d00de02687df004607b4026822b045e0d146f181251a2221842d58dcd0152495c6c483db10220b544438411042a0c64724803702ce149210ac023042a11fc3d0871f0822378c68892571b120f6c430823127c202543ab842112fe36fa118c3db070a52cc0b385251cea3d6c07d80f312323d2470583e30ad200f4a6e422f804607b4026822b0fbe373471d80231cce36241ed940b02ce0d1422c843d00fa3784443854d091625144a48927117226044048e1d0eb61ebc0928d108457008c1158dab1bc62dd423689331baa56946f08887024a344432087df1b9908ae01188b31b5501e6260807883db2df402681d30c921f840f681d30c920134a9086190f322e54519888705aa2f1a0f6c04d03a60f945d041d380462f0a0c2c14d287a181c1fe81d3030a078a043c6012a590136026956b03d901360118087009907b602681ed16fa08b465341ed809a10f451981ed045608bc1168cd91116183416a8cb507fa49e408f8ca10c2208c2117c04d03da08bc3cc8cda84631d84664422f845608b4026422b809a07b45198b5b178a1e645e3888b05aa18345ca83fd24f2047c5b682dd0ec2574a0f6c023010f245c5e1404d8046013411580872a4634e2043c087009a08aca918023089a2f0c66a80cd03da5504688889d237a362418e85f0845708ac117819d009a227c117c0230456498c04386571786378466a8d391a2201f4066875d057e221c2b9422b809a54c4011804d010e195c6e68bc31bc2335469c807d0eba0d242a68467019a221c938929f1b1221e4a74404d810e195c1159263045e08442b88cff033a221c69582bf17420d0466080cd009a1d6c280865f0a6908be931836b004628bc65e8b9d1a4e33ec0848da9019a0afc478422b8456008cab58daa845708446608ba11a56366c6d680cd069208ac96795bf0d420dc47358cff0e724272115cd9b1b46282451a4211804636aa043c023010e22cca988de28303008c53340878046021a084c02300fa2e72043cdab0f3236c2040c023178e12bc5e14023804609144918023048a08f45a18231077e008e0408023046e283a011c0810212008c043849f030107ce92b8b94830307dc13b4109915a020601181810212090404081f314220b9463a41f383e6249412086c705b20b6c236844d004619b4255930f1842059c15e86d5180907ce01180872a8208c41334081821206040408c750482284411d82768103090404089250d8e30ac2f282410d8e0b64236844d05220b6c12086c700460df443b84ab129902060118087259e498c0408d1d05b607cc1ac8231045e008c66c8ca723f621da0f9c023010e020416d9263259e34746d6826725da092c43b8d2a821308440848b4283b7106c9874109974204240ed82c91651076e084802311b2021a084c10900462d6c1158b29010e2dd4040836d17720b6c0ed81f28497008c12d8086842306045a18ba104222ca4168822b05220fc2108cbc50ca6008c043821116ea0d640408f41176a2ee45be82db0a9217442ac4181830208bc1208109193630b41188cda804b0b0c23888af04960d841618471115e15bc142802504ae0bea1acc02301d2021a172d541010d0b665b4838e85930a44168423b8046127c0434181978e0426084818114b6207a0c0c181047608c44fe424386960d4464f423b877e060608480230476199c0408181010e193c68d847b28164d447b8801f031a1f3c297931e84770424335823b08f608c49a88f7101ba090c085840301721a2a121c109047638ec9a8940b046211ec33581ef10c6100c32792630a0223d434583590dfe161cac880b908ea2434a45423b8212099a118c023024a021a108c02324c6021a0c1ca1f164e0d2c5f541818046118c0408086821304241208211144a0426a5681090f36008c0438a10821322542378a3d0046021c0844023847608c44d48231030208ec0c1888700462222118c3c3030208ec0c18a5112d506061178181047626aa0c0c22f030208ec3a04181845e08ec0c0823108ae0b9410588871c52052c3f9904d0fd21fda0c0c231041608ec54b8e291a360604a0082c9250e39ac3b68f5c8303060411dc23b284e221c12182d90b4e195216cd4270486) (ReplayFast.packedGroup 6 0x9ba210c3db0d424742205c3b906d5101620e8f4e87a307041e8440389b62a6a1f8c3b70fc612a4409800122ed01461f282c48047008c02843e780461e82087c023021d01f6011807c87b7008ca7443d1804635921e6c02325810f1e0118bdc8787008c5f443c18046338a1dfc02319250eee0118b9c874b008c5d8438f8046178a1c4c0230bcd0df6011855c86f3008c2f4436d804635fa1b5c0231b110d860118cc686b3008c658433f804632aa19dc02318150c860118d90863f008c6d4431d804630a218dc023184d0c660118c188623008c68443018046343a17dc02318fd0be60118b3e85e7008c2ab42ed80462c92175c0231a4d0b960118cd685c3008c5d4426398ea029c6cd4025804a52641ae83cd04c61bd44f4817705c9098e012949906ba0f3416c82e105ea098c20e827905d60fec15c42eb84f211c415183cf0df60b9616583e685c30d744c542dd96ba30f411c8cc2804b0094139c47108a60b0c0f788af06ba526413c83fb13360baa012c279004a0bcc1ae86af008a0fec1584045812a5122012c6af012a0d741618273004a0bec02280c0804b1cdc3a4802b004909ce1ae94990d5e09e4161809507de51f49b7944904e60984a0b86d105690b6616194d325110b4666082c980462e846d582270442303c63a82c58c924a1c12b42bd90ca219c02742858f320e220a0c89302820a0e23c914c82831cacadb40e98836517205ac023122901a62258369093e102c96494051d7e03a4212842700d2097c8b886c5074a499c14181412a8221049559535016a2702112c0231a7103ee0118de080d3550407492c908de3afca02849f06d2006c142822506920af43ae80fb00d20b2416287db213d0b26011801b093e03a414292c908de0af475f888708160da415c94230e0633142a9831b19a90b1620586fd25aa01acaa681df0c0e22ea034c06927263efc297900101fe416a034c40b00d2019c426954c81f7008c00d849f01d20a14aa08225259211bc15e8ebf0692221c22a840b06d2022c662855301f6525439b95370cb6335215ec02319ae088464a40fbaa82006c24f8225011633142a9807f1d7e03a41428349110e4b24213846f280a102c1b4844b272603ec15e857481f7008c48d80fb212e033461b8cb11956335c2228a070622172c8cc42bd8692006c28c82fb054e0a3426380231236426c8e1919d019a30dc6588cab19ae1114188428580463152141d29327262104034401b822200dc202801b02960b6c1bc940111fe02c43d3891d00fe077a140c4c927d220a213bc3c71989099e41e916884b700dc16d85fb04b6095c3b08a09176a2eb444b84a31771096e0118bc304af00dc16d85fb047a1d84125423d806e0b6c44b824b0c920444026813d141208f4662424b827a0842026c03705b6575c02695d4827b00dc16d85fb04961d84504813d112e331411682ec849700dc16d85fb027a091601189168487008c66a42418046378a11dc4c9204508c60118d108457135c27084db13e907b604b8830822300dc16d85fb023e103c35f954110be498c75f83691262227c09287a72b9e24e42ba81d30222072c7df41118aea17ec5b4830f054e07b40888cc5020a418c26e906483db008c66289d10aa6151c6e541e1804634e466a8de11bc620346e64185827e05f40f0412588a603d43d382f8823f00dc16d85fb11fe04940f6865d0c92047c3478187030a20e4aa540fba12a03ec8df41ed8046049401b82db03da20740e987a106c20c8447f85fb09ca08ac41c883d293508ae011803705b6247435f827f03a61f4449e41ed806e0b6c09288ff030b139411d4125824a00dc16d81ed104a207423e82410642205c41088ff08a617ec0f783c1030a4ee4309823104565572118d3b9262608c20c2c41111fe00dc16d82c5123a07b441285fb03c6079403f8184848300dc16d81ed103a114c0f782410c92047c00b83bb2746061c2fd86650d1e4c9c41c862d2aba14fa120c0230f42074a0f6c023006e0b6c48182410bf61b644e781ec848300dc16d88ff058a08ee48e8f7a84634e4c18087c0845f008c6df422b8e3620e4419946705c21b720fec0231a6d061622981ef029204fc0c286330f8106160a4813f013d03965198b7c806f00dc072814d08a24a820a6c0e52b6608aa072c037045e569c072814d006e07f4963818483fb03945c44185845a32b20a6cd5101cb08bc01b95a7045e18343249553045e54bc117860d0ec21044117888701ca183401b85ab030a08c4963814d03fa090411d8243045a32d2121c22d04860b52120cd93047b10fc6cd414d829a56fc9d3823c83fb00dc11792c703f908f6a1e81e32242067a11bc66310150616117811f00fe08bc08f860d03ca01ac03381670462192401b82c307f2221c072879906ba0ae419889350e0611543ad82370ebe061432b887313b2276c49588b9286a362c55b8b9484772e5418f8b5a846f08bc967860d174226fc6c985d31b4508c6504822e840b0d74a1140e5845e0394a974185978e08b466d40e587fa00dc238822f2a42183432488870462195c072814d030a4b3c10295bf03c6079c522841d02ce4f8450482810aee334c98e827914821d6c2a083cf067a202443689d913b622dc45c85b7046e331426887b119b208b45e24237998a13443d88dac81cb08bc4438a09005e))) (q (ReplayFast.packedGroup 6 0x213c9d54219820a0fc40dd85e121d2437410c90d28a37150c0dd84c720d51406322919088f30eec00f43f1898e47621e4c34906a234921cbcf4b29a90e560d8898d21c905ce0b990af003e159c017862108f105ce00f8603289a19a498780dd047605cc0f88439072a187c9c286870746125c16083ff07910e5600f8603289a19a498780dd047605cc44f8265803e19a40f88a3e847719243aa8e4082e7007c1dd801f289a19a4987817313aa0e6c7b895d9258e07c421c88230c06008c2d58529074609942e182c1137a01dc2688395072e16a442c86f9098a08eca9381c31fe2070c7fa90250de20fc2268c6b31376210423a426583e2007c334930f289a14a41d1856b02e627541cd8f71258e10e441186030792170431186370d0e099403b8281804613442d482b12a0e0dc416784c50502121c63a823317410a068d2916f0502401a268c3ab105e11d623a81b90376131c8ff447588ea131c87f4475838e1344878417383e205cc21c43bba70a572a1d1c6830b790b4e00f866903e20a6414b84d7144214a434185ba82e7007c334930f0be655142038172858325643474203899240120ebc5470aa6373a0b9c193134d007e0e983a300aa208c2a4801f074619a40f885010c9e1594101888703ae18dc0b9858105a61f620ebc3a30c9e140400f83bb0cd218bc96e80b30172075c4f8853682e7007c3b485650746193c280866903e205cc31b4203803e15941d1864f0a02268c33481f1005e424431b876902e716040b98996803f0e8c02a81d3104619a40f883e710c611ec108801f040611d4280864f0a0616f4160946301724c7a101c3a300aa074c1f3881d0b92064428d83bb0cd2170c30e85310f9e080a298c3a300aa074c108882308eb08fc01143bb9046074c0aa83bb08ea106c1d186690a62015410b854913061a2a298c41b29f201540eb89830a9111d61d1805503a619a423a803f0a62153c4d184f92a8a01f438c88a3082a252a2a7c22f0a6211d401f8a210a62153c0e9807d07460154334954511ca0f9a2a7c53108ea00fc38f8a208a6311d401f83a300aa074c2fb853110c608bc1f38acf0e221c5c15e45318cd249cc1d1805503a6208c2a785f708ea00fc1d1805503a619a40f8930f0b7a14c42948a7907ce1c7c26b822e88eb208c0aa83bb29f227e21ddc3a30bda1f2a169c74705a50e8e0e98823275d0c86a518d6a8513029c0548c4c82ab055419c815508f6208c334821103a608fc144847500450c7e430824082ab074c0aa882300aa4eba0aac8230cd207c40e9849d0f6e15540aa830704e206440eb92730746141c4a3842b004607fc11f86370b7a0eec9ec8cd3063e15a47a587bf14420c822aac823093a1dac2a7c64f0a934dd40114543898a40fa29acb971732128c5cd43cd957a1d744e9410987761e0c1e6810887770eec3c183e687db0fb4573437b889e0dec3ff83a68a4b224c3fa45158c3a300227ec7e30d3913964458c9a89c316b42d7914889b7106c74f44d789862952177c2ef12d905c630f94ce810f12ac011820b01f656cc26b899f2b62567c5e2846b0442315c6c58c99010e323430a8567176e28e46e740878cb62f14066820b02e2204422f88eb0ace22dc6628e89010e2eda26bc4ab004603ecad98bc5045a088463944ab844e2f12254c8930cc2541224fcd6b0262321a21ec649006e10f2249c44d0fa912462bd858302c1122e07d889f1b5911f626484c51ff511e6443951688eb3dc41d144678c1a2172231c5290dfd117644f85a688af24245c14455824618da043c645010d10fe248818087d70efc1f2c22104850f561b18225039f10fc1f583e506d20dbc1b18ca70fca015462c83d508da56345be8d2f0d4203142a6873920ce08cc5f98b6905b6073c8368a471a66174c2b38d2c839f1a240e786012ace410469981351a3110fe1b18b7d0442089c62c953117e510f6a8b8bbe87d70da41b18ce68383410483081c120d9040634f810087cb0dbc1b18d3a87ab2df462c80a519cd0f2e89c91f5034e43e21cecd151bca1ce46e84355941633221a0cc4b11823202180c16d02de32ca176cbd9077608a41764291912a060202ac05507ca074a135c34906820c020c7d0e5036e3ffa02ac9ff08da01541aa89d5031e094601f803d2b9d063e0c7840d04d5063e02a83e5031e09441aa846d13aa2da4011849106de0f6c350809300860a442fb88c8852315d40838071045d041e7e18107202d063e226846d07ca01f40c5c36f0931015616d803700aa55644ef89ff03161134148866d0dc210f4100418b80aa0b6c01b846d089a1c844c194b511b64c3a02ac46d27f60b6c01b818b031e4d1416d80370316063c476802307ca0154ae787a727c20fdc36a83db0d42024e4b381c303723f6202ac46d089a0fdc24b889d10f20154242818f05b600dc0c588ed00460f94049806f03863ef40e9409387ca0b6c0c5818f11da0f54242844d00aa11b424b86a107b6124c01b80230126074c0838271007e3f0a049d1f7202e071c01f921d05264e6441b83ea80ab063c1ea82db006e062c476802307ca21e436a83db0d4215d406e82710a5e13041ce8029007e011c0c083f70e460adc04983cb1086015421f8445205e402c7f990290dd21cc2222c1c320f6482221fd0310386483a21ec46d24b6004c987426f8cae) (q (ReplayFast.packedGroup 6 0x233a1ccc89f089a50bc113839905b6227c5b788d30cea2dda1ccc3d52a5101c60388076810f0b6c22f88eb06aa24ac2308649278a0d54a918399010e35aa1ccc57109550d563f28022850f0d5466c4245850e50040a5876b07320914200845108ee2abc1ea83051cd60ef43e287d7279d0ef6143814b0d420f6ca008399048a100423b8aaf07aa0c1473580fb0486033483b90a9067a1144443803705b6203c2fd824121761d741e883bc88ef0a1c1228451110e0e64237846b08ee07861ed81e088ef56bc12244518802126c1b7807c848b0a1c1cc824504210e6601b815505b50a1e05a83eb080211b41cc860f029e0a1a21dc0dd06450e6605a839903af01dc05480c50d420f6c2ba81d720cd0f160c18c0c87770eec1e243a183de07c4190cbc907422d3410f8b36863306e40d690cc862f079c35980228407080c03b43138a8a01da173c5bf00ed0b86443818081cf0684073422fa4e64c3c37f822f090a18fa117c9df0e4202fa115c7212651080e261820283f713ec1158076839f13dc26b807682e7288403b414d894601da075c069046101de03b80eb029a31f40b9831904660b82075c173113e11d40a680ea82e708bc9d0856b198a2da411784512a7a0b6c0a6840f2912112c30685b30c8e05cc5c180cb2b1a059ca908d7d0c7210ec2d3833d18fa07ac96382e70f563714ac18085039e1194408865703ce049c0fd88df24de244c4938875062e1d74189832088a3227c117410182022434415432f8af651020a6c07700aa331203bcd93198a0534411847f00ee1144117832f19890536662822f08fe053403b8bad047e0cbe1978022829b11fc16d814d18fa08e45d64475833a008a228c23f17590fc61509482878b2ccc1448c5e87771b0c52143a58c4e1a3a0b9c173188d0e8e83e912d27d644a208fd5b3023d0e861148235165901a603481d28687033412142bf857e0d0c9b142ed84be0dea10dc649287a497c7a58061043504f607d82ed0636074cad78211027a02d21ccc79f07d502a614480a906210bb61768397842208fc0e942ed85da090c02a81a1275e074a176c0fb072e543c1764397872e0bb60d0820b05d90e5e44e80fa86e70dcc36287aa872b12743b186da87030bd401142fb8c8a52eca8242f982be03c4a8142f582be1aca177c7f10702065a169c23f06350a0601b87bb05b502a605483a501560be2054c0a9014a0bea0b9c2cf02e62d9c0528c7884cb075401742138dda51ba0eacbc5009f2e844458bc6801b007c10985390ad6159c7ae86690a7e0754005800d009e11b423b841b084a208c3018023296609942f9951713da513c41682df27560fc40af86b31e960e52134cb73046a2cc2132d1e9129e3902109c01f0be6084a10ec1a321ed084e10e801f009e0e6c10981d508da11dc20d88230c0619a4aa18e45264e15ac30e925f07e2497ca968023035e002c7a589ef0729087600f804f0736084c0ea846d083600fc02191e9043a1724993861d2a5a221c1f89225144108762f9801e83ab075400f86690a7e141c3bc41d5809e007c10982710b0617cc993404f809e27540278669043a14fa0c7c28904d2029463640e78a22136462d404f803e0eec00592c703e2007c07384230cd24c3ca268529074615ac1cd83971046180c02781d504ca1d54350818e84cb007c1cd83f083ab008c02a84490896057c2af86a103aa08cc63e41d5818a06c45b39040809f09940f8801f01ce108c334930f289a14a41d1856b072e107c411860303aa0154224844b0d42394c2b586a102be008c1409545009e1c6c4c98a208503551444f855105821b4c419847483ab19a498781d51046007c301839b09fe002c7a5943d04310756aec800b258e099496a81f1003e039c2118669261e513429483a30ad60e6c1cb88230c06008c0ea82c10256288441e86b3008e0a040af41d583e2007c07384230cd24c3ca268529074607544208a2083ab576400592c704ca4b540f8801f01ce108c334930f289a14a41d1856b083e107430186870c6e55142e081d5009e1cd451086a105de0bd442782b083ab14c40ea426583e2007c07384230cd24c3ca268529074615ac1cd92c7072e002c41186030732120431b82650b82227c4e0818f0e2a1c041698858831f008c1f884510eaa28bc1b8818f0b520e847ff81c523b50e866e08db50e7234120c7d43d09ce063c03d83a1026236e21d0cfcf038a438a1ccc1f1003e039c2118669261e513429483a309020e5c00f839b0c061a7c0f880e7084619a4987944d0a520e8c005800d083e208c01182650fce0f1422e83a1073213441f8439781ce108c00f81f10a025134294915c81cf007c073944c859b35ac096849e847708ec817878b206908ee3c28797206d05ce1448b6681cf007c23c94b102e6180c41180dd0476039ca7582198046064e216854283232e6c11a8b3c81cf07c400f84350a52140430180dd0476063413880e70be615ac2b381910326208c3348687113e18dc2e0821925aa1be435489c1059a0fc45108293072d0fc65d68d93047231f210cc89f0ace180c1f8889f0ad6159c301802309fe3d2c0208077072a0abc154851b0432150e5d08537846a2d0a1cac0410046134423a82ad0bbe1a845178395085b08fc1198c7487e310b403b802307e21acc298c84f14410fc60af8a211082) (ReplayFast.packedGroup 6 0xf9e261901a87c70d5418d43d18c8e27121e0cc2d07820c6a1e2ca5f17890f06449847487530ea45e2898718190776402881a80230d7400840bb8046498c4b8401187f61abc0ee8279002202ec39e87150e890ef625a84c0869f106c9b34183878a060c590834f17c90df623882c3209103f61be80fd0743152c2d6895c86fb0df42da879087130e2c87e437da17a16bc840437b98de053463643799fba214c7f0437589663f02183c4b3096a42e2175c0430ec24dba141c4b5096641aa135d5a101d70a0c13580fb069e03aa141c41904d504f63c1813c84d708441a8813c84cf052c1f3425f806e0b6a018c461045a00c212ac4c3203107f69f28244837b00f40208404835312cc25a923e821f0144ab4810e80a3043c0d4833d258e28bc41182db00a2502c0bc9521138e4d44138841103790146963899d00a207f41a4848a83fb4b1c0d48d2a82ff0d2469540518b564b1c0d48a2f021e014419e95210cc6183420881fd0c320e9412f844f06f60cb4323825510b61c5435685df0e5a0fbc0bf92d50fda0c1a12ad4071e110896639834918a107f630c86470c1a0e945aa95210cc610440fe891907c61c8c38a882b0d621aac3a7817f29724c3c0f284e701d107f620886190c8e18341d28b552a42198c42d88570e2a1c6c40386b10d561d3c0bf94b9261e078c06e943901d105fe0bf817925aa14fc0de827083535684087d2c703fa043c03481a883fb0cf4a9f81e9068a08420f4d2c7044906a60fe80fb06920baa087c0fb04d60d3c1e040cf91260a0a03cc3871f8216b47e2405d896641ba018c239187100060678fed0002457c01881c900f2456a018c0cf1fda00c4000915f02aa13d40f49161021e008c8b4856d00ba0ef203cc0cf1fda014c000915f02aa07a48b0829922a21bcc12a84bd12be01e40d4425583d24584000915f0b5a099a03cc0cf00f23fb20f4c703019e00047f6915f09f21272067c10d019e00040dfc72309e506a696f8388821b033c000915f09de45840d4915b07a2434c0df85ad0b5e04348b493b3221906fe000915f019e13bc8b086e52632033c000915f0352456c4cc92df038e0e22086c00122be16ac2d7810c8353033c2779161052e4e748a8410d83d24432067c0010966457a03cc001038a457a018c00122be05540d0800122be00c4000806f09f206848af882f22ce16345ef92a906f1017638e883500f900c60879168800301e48b0810d000213b47f680530062068412a8e648063043400084ed1fda014c03c9161019e017403c9161021a00042768fed00a600c437281a8819f00c43608e65004622fc28483a080bb03fc07981b70356412c1ba9084800305d403c81cf037e033c03c91610dca0434045944b06fa265495d84bb22a6412c000805d00be4c8488691510a12121414b802321a606e48ad437d80f257448b041bf8bee043603c84b522c101e603c8fed09e204342558174821b110c08681bf0ac6008a0dfc0791fda214c8ad84f1035a06e488684ff21a50436306844280f301e40ba84eb098501e602984c500620df4305810d0d2e1bcc8a8829922b606fc2568957118e070c03c41bf8a12070c011410d898a00c4029810d035306a40df437d821a0df21d0d2bb09590df61be82e122d613140188053037e22f4998883522d21bbc25d437d821a1e0c1d0837d22c61bac35e437d8f0613141be933f13c5110e426916b0e3e0b821bad0d3090a443215fc37508860afa0adc5910b5e16d49024125807e046403181cb024a056a28dc5ff0c8a15ec2d045118992287227dc02125fe220218ec31d044e0b9227bc5670b45135e22591bc89a3134439d924e88f350c42b3897a88bf117c23c8b5288bf088426b40d981b208e422f44e988be08b461944e198de30d41168b3c89bf19742e289ef0c3a1a3a26ec4b323050e9630f83a489b3415c2d7904289af08e465c44d18b5e16b48a744c1896647621c7c4c1071d0e26260838886fb13041be44ad898212b21bcc4c106f112f626084bc8977130425d44b9898212e2179c4c105e501de26e8076899f151c03b44cb8aa601da252c4a500ed13262ed8076898f174c03b44c5899e01da261c4c900ed12d626380768967131403b44ab898601da251c4b500ed127e2598076893b13a403b441780aa090a17dc5ff05f5098e1318ba08807039c2dc4291882e0a42132c86304c90e86018840284b711fc12d421383420e8202bc057042505de3da8176865b005c19641dd8d62077223ec5c10d4d0c261c2830887670af41d943958c9250f401f92828673005c47742a580424ef212bc47d00ed052e29d801f03a60ce41ca81d302960ce412b82a48503498c011415589be01da0a5c53b0672052c0e9849d0ed6193c108822d047e008c140824282970ce429d814b02aa0a920a5c53b0672052c24ec39503a512064db82b088f32cf41118b9a88ef2d141118ba288c331cc1108cbe88bf32dc1108c6c88a308e41168c3a81ef03dc2d785ad2249100627091410b6a48fa1eec5ff0d0619f4a7b43bd8ada074a1ccc05505c6124c0cc42c18cba0b02066c89f0be6132a043d51105b60e641de8159010e1d7493888e9019a2ee2043c399113e068404380cd2a462f121dec3bd07320b6c44f83dd0eba548c6b543dda4e223a4066867517090ef61cc82db06ea0f744e582272a46))))) (q (q (q (ReplayFast.packedGroup 6 0x902009c1cd00aa090c009825f044e0f8a009c1cd002617ec2fb80f280a74f940348244802707340098227082d004e02980cb0026073403780550786008c1e387fb24c60dbc04183d480a7004c0e6806f00aa014c1e18023078e498c3fd836f07aa0d0c041c18105c203ec44a831c80a7004c0e687fb04d611e2009c1cd00a607b4009808301e701c418d401380a607b495980b3089a260ca4681cd00260c6c037807108de15844b781fa80a7113402a805301e603fc0ca8e3d0c3a4c9c9ea898920b903fe07981cd01fe014c01180710ad2060403781ff038a01544c481ae83ff073401180710ad206044f7846e835f008c226805503de0c5c92f81af091a188435d8f24832b12b401140f3839a014c011805507aa09ac182846f032a11e2029c0ff0cca16ac0e6806f089a01540f781a116ea03ac0348245030a56bc0c0857507b61a84029834304d6123c92e81e50292247428380f3040e145c30e862101362a649e640f3870e025c73f89bd0a65014e03791db01e614b402984b9213a257c71e92df03fe0e3c2c790e481ff07340378055075a10fc075806907b61a8427a84cf08420f541a180ff060a24c4858939320cd10fe037802309ea01c21d6c06f2b5e008c761807084d70dbc21f41eda56602cc226898300de0eb20e6c06f2a22192425f83552a5e097ca9c8689078609ac24681cd04be1924a9c952f0d021a244439511027e56cc0889211089a07bc3b0874b1c8200bc0f6426b897e0d54037825f0c9254e4a978689078609ac34092112a22010c08893032b6611340f781e5123a025c3a58531137a123c12b44bf80e21d642b38070895b01bc0e2c1c5137d11e60e280f30386429a237c1c50cfd0f0e12f83f528650c761a4831d044e196c3ae87c707850d0e1a183d4830f4acca468983016604649cc8027030e097a22bc5f9149503964ce80e48833366c4458dd082ff26740bf8dac86270c4c2678bc4806300c45e243e7829a0e9e5da80d909d10dde25a906a85cf12ac1f340e383a61a94071415987ee227c224880506ee1ee42b282a1074d038e0718b9502b2074c44f8bb503a62ee427b814c82b3056417381f702be26340e9889f2a3e112c06281b10d420db4820415982b2038c5ca42e781c610645ca40e383a6227c33a8bb903a6227c07184570045038e0e982e717061174071889f17122f1c4698bbf0be61a4c230c52f00190b9e17381d3113e115e27b8974888b103c0e994532a4a183444f8467055a1adc75f81b10d421272173c023043e2d6a071c3b103ee203c071844516b616240e9930b1706563422b89af02be052c297873f26860b9a222c0e303a62ee45238b5a81c7074c07184a91771038e407846f03a62ed45c4821f0046549420795a328a6112c5e28b6d01c60f5221ec8230045096ead9825a872f4f8c4bc436d976a2d0c0558b6c86c3018c2b9433b86c202d41b642f3896a402216bc4b5241900d63249431077a12cc25591cd006a0b3c08882af05360a9c8e0919b00021bcc02f803b0d9e4cb4479927b266252448aa84bf22460ec42d584ff04360662088d5b3022100d601a82a7000200ec16b856b2a220bcc16281b10d42476a179d51928790b5e84c8059054e000412484ff05360b5c01195190b52415c15780910676470216bc64904be172441a953a806b4f8490882d7007e00d464e84ff058a097c1de843d106a3dea01ad3e120ae159c01a91cc85af4f84a1e4035806a1434050839700021b3c256895312ae259445a82f310521e0c35082d6872f0a9c14691d9260a466c45291dc8677466c03191231b3245543798901120e22a44b08169097d0b4e10885670ac605346cd424b835a401a05ac0b50302092c45181d324ae092c43493750781092e0e98055077e08cc92b83e2816b106412580b503a5092e0e9824b05a60e5c19d42d383a6092c169423b8c12073c33e86830c6e149c28288a10e9e12ec11d878508890e6e23c93050735056623081d2810f15b4344856e810302040e995b3004654440ac8055089213c4171889f2a3e2e440438b5289e311240e995b30046020428984f10299144e0e9805516a20b8c44f951f010e2e3a278c72703a50b9644a82e486af105c113831a86a712cc7fd422f845e214441c80f6845f447c2d785b5238220dc8e4418d895613c205cc6490cc602e43e7851306a604640c68357045d15de119823f18d908de04282368ae7191404687210bd627820dad04720da06d4830456f896a12ac913456d896612d491c44cf8996133c6e745658bfe217229cc65f242202b4abd842b0a71157e1a08221050d15762618fd08ab705542a3441f96862d6c1118ba086670ab414d841f08360ccc297834e8ab31e24259924c8aaf12cc8f145558836546a2a9c4b32485154625991da8a9f130c7f94545896615122a5c4b323b9152601d84b08a8f130c80345458986408a2a1c4b3238114ee651822118a114e602185630cbe4c0c06180f129f1138626184b32025117e22f84e08a63221c343876689e712cc92544f18986405a276c4c31fc913ae0a68dc8898b32ec0b58d748983214c50c44bd9116336a25dc4c31fc5127626184b3203d0d061a08c4d0e72320a096cc89025a122e6b1812f18c111c620d92f288c3227c4cf41bb837206ec0d1912a806720940194443896a47d220cc36f0f91) (q (ReplayFast.packedGroup 6 0x28613e835d064a270c08a8001005a197432480a10575033e000865d0222114c32481ef0c6e140c24887a70411027e000827b1282044414d808d07360002009c013016600042f9865d016e09ec13c811108a60fe432487a70b064d842e340138002033c05b827b04f225049b9811107f20b6c0cc809f0202004c304808d24c6008c0588149039e213417340b1800204441ae8941016e09ec304808d24c6008c44c827d057a0fe413c819926e60b6c229864903de19f4344925f0d0a18dc08d8505020609dc0838a1b04762f12009c00107f202dc13c81110332004c931802300d21c8c0764013820202dc13d845305360a3442c80db21861b5c05880bd0e9e1ac40099548820300041fc80b704f204440cc80cf26e6114c14b828b0532036c05e802300d20b6c1678851020e07545158a131fd6135488b409f800202dc13c827b1282114c161864903de18b4317812308720cac9ca809e81f7555400040b7827a05cc080810b00fa00042298649040e02dc0c081110cba0404347810b02e604f43599399293a20d407d4181a4c600041fc82730222066416d81730202042c01181810002044401183f904e64dcc16d8a2b047e286a0c0c46f1fc2081426441738202042c00086492a5a0586427806882030004085811108a619240f781010cfa081c92f80b70bfe058408e811b02e6214c1ae82b5005a18dc293895482e70d7407d82b102060bdc165410180020d7408885ff0c120404400813f109a2144159414983aa03ac0a4807102da3f7a0a4c4cf03a904fe3ca8000821700040848609021504f600081110501042e0008941021204442298649011a042c92f4113896a44e2085c001002e250408885ff02c10426000811108a607bc32f810907b225041ae8365022632740468335002e1df435c82d9027a0a74080810b02c2529449f857d0a4e14c209ec2a702ee430a089c62b00010426000811112820424031808d0ace06fa084c00102122504088932709220402085c7430ef5042600083f904e604440cc82db05860d7424a894108a6192408482a3055e0d9406d90c3017a00d408594171232100407e9305193903f600080fd0ace12d2085c001066a50c464e410980022504088827306ba04243158c9c8213000416d83f9022206640ad865f08a619240f78337066a1ae448c87770efa1dc40118035282e0ecc8618527054e148c1d14107847e089c65780eb19861c2465440fd81fa0e843d28bc482030004229955481f70d7415c40ed8b920b6c261851081d7330425e8cd8816b133c1898bb480fb01f4237810680fb071c03e40b3939e0002054c1730b3a0002050c8390d1d020e127800080fb11bcab040018002074a034c4f902e5014e12486cd09fa539a00fc819293d000609e80008027042c01e839f0185000600f831b010601f403480130002123c11093fb048500060348001016a0f92000c0a900d2004c041840f00fa02cc426800103be0aec02380a0800301f42fd82db1086004c041840f01d6014c0ec836b07720a3400090e7045d02ce0548083081e004c07581e501160ef414d840a8153020c03e80690026103c41b81e503c600fc050c7ab07c901a60098083081e01a414883bf0142097c2fd830f0d7e02a403f88ec8153020c1df8aaf08d6015417081e08027020c207806901d6014c14880b30d420f6c05483bf0142004c7ff825103960c22054c08300d20f6c35080eb063e014c17080fb03d607dc0eb80a9018a41641ea824112d2022c11080ed0eba0cec15f83108167014c1c2808302020efc14880b303d20f92059c3bf010601a4084824316d202cc16d410984420efa059c1eb00a603ec10580b304821b8c1184101889a2dd40c3408382120402029c083077e0854084801f0422014c18d40838212007c03e81eb03ee0854108831b07d601a4118844701060424108801f063601a48c983d516d20b6c118844905c203ec32b837306b5042600f807d08fe228c13388690782097c11c83be8167090c05a836a803f08cc1df81090166089c11983bf021201540c0801f05b60b841ac82e500aa17543848ccd177a0cfa084c23f0203042407d401f803e4e7a059c7fb0137026c0508355044e02cc04d80a106aa04fca889211002601540808493022503ce07986890495044e16d8199022628c444f8fea82270da4021811282030dbc04d80a1016604fc1b4835505b6132490884af0026113402a88872a3e0e642068cb502020674a8c410194623f747f08185029206540808fe50f2e33620cacf8f19b5061641d82951fd20edc7ed414994623f8a09fc2e30135044ea8c8c9d0d71041e1258fe081ff3fac0d6901081e706b480240b381361824315809a814354c404dc36f00aa09ac0c080fb091e0da41a1835704be062404d84cb0141026e0fe825f16ea004c22681ef0bf2022c22b818524ba061c0a486a107b624747118fcb013626f421c8613279902861b4835703fa2dd402a834307aa0c141b78013089a02840c386a107b615d485890171cd6072cae740a186ae097c1b4836f014203cc9598ca5291a02cc09f802700fe0c3a079c6a107b615d489d40a186de0d5c12f818900aa0da41a1841704d60cf4009820f01e6044c05092b306d61a841ed8575020e47dc14983b5235903ce1ea836f01f60b84468926f1a3e22cc1204083912a) (ReplayFast.packedGroup 6 0x581a13bc14d08bd0986034851d07ad0546350832104ee147443d806880a7058418b81870d422704929811b020e04640f892c7276201a400686d1106a210416d874f0a8a1c94397851d06c209c42c3802904c2054401184c90a8e070c24f8ff100a64092083c1e5020d0f2e25a83ca85f703cc0bb82fa885f07ac0e289e081e712cc079442189660daa20fc4ab09c1105e1e380a9087a0a1a209c23f05a10c861908970881703ac44582c887f3130c81043a18742107a1f5d51f08d249b21f3c239190d0f960ae884f062d0f761a8834716910f6e15482ad07290f4625990fe872b12d425991fe844308841ca43c989661652181c1a9096a12cc26e90ff23620e2c6af42dda42e0972110c2dd045a088463b425b853208ec12d8b7e83eb07ac48e85c103ea0c0a1dfc371145e0ef2148c1eb0522061410382b102220efa1e3c1b104420d021e1d1b124760c5485c43bf8116075cad78b6906d21a842b683b98abe06c21c4c1d701610b0641788410581015eaf1805686ff0dfc1c443b5830a216a1d9cb91029a062c5da43ad896a43fa1c6c38d1a7d0e961e48d31068b0d141b743a3896a12cc92043a188a20b421cfc58f08bd0cbe0f5832e873715ec19d432f838a0cba1ccc3e708bd0e5623b8b5c856b060441a82b527990e3e0a68bb881b3117c1bd814d01b10e1e2a585510f0e155a1b7c36f1b410dce25a923a86df05346e7436b89564732079c4ab096a486a000c0f3000105660ac800084b7096c00040b9817200021b2c539000100d601a800086c314c40004237846e00021adc4670001021e043800086b3230c000435786c200021aac51b00010d0ea978000867f137c00042eb85d6000219dd18f00010cde34c8000865713dc000432587a2000218fc47500010c76453800086371adc00042e385c60002189c39900010336066800086230e54000430f87ba000217fc3a500010b06160800085f74e1c000411f823e0002129c25300010be617c800085ef4d3c00042e58a020002170c2fb0001086e10d800085bf510c00042d9948e0002165c4a900010b1622e8000858755c400042bf8926000200cc019000105c60b880008577293400042b98a4a000215ac51500010ac6a9d8000828305040004299858a0002142c28500010a463c78000815b02b4000428d8fba0002145c50f00010a063a8800084fb1e34000427b89ce000213bc755000109ce35c800084d714ac0004267938a0002132c42f000101ce0398000833b067400042518a7a0002095c12b0001093e16f8000849b50c4000424ba8ea0002122d3a10001090e30b800084832d54000423bab660002118d5a3000108be9088000842b545c0004211aa0a0002107d57300010826a968000840f54940004205a8ee00020ffd43d000107f649f800083f7457400041f7a5b600020f6c951000107ae32e800083d319f400041e18bd600020efc5ff000107662fe800083af17d400041d38be600020e6c65f000107163228000837f226c00041af8cc600020cdc571000106562b380008317158c0004187912600020c2c89f00010606349800082e71a44000415d8d1e00020a4c68d000105163448000827b1a1c00041238d06000208dc6810001045632480008223191c00041018c1a0002073c3b71349033e4fb83c081631d84000409f800218bc3108629086e18cc016809e81530d0411981b0805b0004344810b005a02c4088402d8002045408080a90c1a17fc0af810b005e1a240168435085653ac0678571004626d412680e71c720a242bb4115800202a4306810b0d1210ac08a811b29d600bc067c863019d046e0008115020202a430685ff02be042c344842b0ae2062c01180711bf2039e11f80e6822b00043448621278e00040858689022310aca7582648217182400041038ad60002080c00101521a24215958700021834304802f10c602c413280cf885a2852058c0010d1218849e340a980021a2421580a92b66182401780b12b0e55f400095b30c42497c0a285f3020218240674101800218a421587fd261e3dc40cd40cf805e218c13280b7844e03aa058c00110c60d5405b40a9800217fc0008609000217cc0008621040e00bc314842b24be010c344952f27324c3c400950b29f20b6c05483552a3e125c24c88531892026c1b78a2b178a12ec3cb8ec8815300040178863016202a405bc023185a15c44fb40a9815200bc43181ab00e21c1425d804f19bd02c643384310c5e040a054c4b51c3d0286000802f110e057204fc68f286214c203ec6d10dae2162009c01306ca0002009c001139e02dc13e8279013e004c05080a910561ac448c8453017a02c403e828d082502a600084530c9207bc431866108aa1a6a03ec001022202f401183f904f20664324807d053220e405440b1800202dc13d87a7013e004c1ae89410222114c324883b0c1220fc0468899039e050492f811d0161028600083f9016e09e4088809f0332004c22986490c5a189c05980bd00460284861874305160504146807d106e02c434840a180021cbc3ee89190e9d027e0008013016e09f413d835d1282114c16185f3102e027c05080cf02024a2417f874528e504060008941016e09ec00985f3013e028406782790222114c1fc86490202430c14593610002044405e810780fa008a080c0010be61cbc3e9871b00d1))) (q (ReplayFast.packedGroup 6 0x12d4814804309da06b449d40438316040401184b5205214a47e580ab0a0e051481a80c10f263ffc0218fc30a2e024402b82951fed015e02c83150e26035a021c4b52052051481a85070a52062c08080231f9602ac06087931ffe046415080432606153c01382cf00d6015c7fb40c1831604040118103178a373c11f81f50a2e053402180c10136077c6d041f59ffe14b407c84851f9502ae429809280a7008c0d681c72196042c01181c3035a3f340e390cb095643240918053136a1b2ca8c4053804606b40e390cb03863f3425590c9028a433c24381e907b2014c15684b50631014e81d81ff0046431424d81050642014c59b94b3261e02ac64e841b084e27945b24077896a01dc261902a80ef07d491f81a1095601dc0f4814524aa087c8a4806309fe3d2c88181ff20e206e40fc920b055247942448105166e0ffc1f983571319087e0fa923f028a49540b381a3035a440c905950b05520a5c03091e523764304a5980f9061612241068b49169a0d3ca1741f58b9e06a42e780b100bd0746172838e80bf12cc0d084c3204a0ab414d82a723c246dc8c584ab00be1bcc91181d111e649ec46e93f7217a14bc27941d1a0e620a402e82cf2a3106ee2558254836706140c0415b84ae056c01281b282b7056c07e41b3893a1e240a84189870e06240d987930aa506ce259924883131e742ac417d84b238820b0c1eb038a15ec08d4047a64e515caa190b527c6011c240415b8f26054625983f8820f12d4083414383be074c318862f061e4224024411b86c218dc0ae802d884600b2083c4c3205903f625984c3204d037e642881118c90376255913e81670a1c10f8340813b06e47e9407fa1f206e48fa4079896a43e203bc4b52455014e2bb8bb4804b06fc012402f80424ca2015c2ad07c900a625a9140804b014c014811b028a00ac017802503e252cc294836129660374208808503c60474193406d8d420a9c15685de804b014c0148145005600bc350801b027a494c4e08185030e00941108031074e01b416d882b029a117c03c884102ee0ab42d280770b3e021466980f70286204413f84f30eba031a03cc4b5080101de0c286a1005e006c0298029028a00ac1d3806d05b627040c39253004a20ac25281a1109e2104153815b09a240cc2cd406d830a1a84017801b0052051401583a70236550c13b4025805e00ac1fe8053004a20d414d83d2804b00bc0c482db0d42006c0c381851382014c014811b028a00ac1fe81e3027a494c39b888700fe00949d8806d0a520f5c9dc83610b0e166442c8809044200c403c89db117202d404e80b3018e01dc3d940b384421d7403b87a8813b00c403c89db117202743ae8372813b00c405a80c7096a1eca03cc6571dea21c4ab68ca280db0e9c28e8cd30e9e579c13b402f805600a409e81450236014c92989c10d4206140c38023005e01e403683fb004a027428e874f0da20c843258f4b002e0a7203cc1850b9227bc4b1883506420a74325406d830e1a844e0925300a600a40158023005e04f40a2811b030a0b6c41583210c9609ec178851d01ee129c07e86d1080100be0a2811b261e52cc20d842708e6018464e846113ca20ac2d482db055213240ad81bb0b6100ae02989c1030e018c01581d1011a0fec00787211ea64b1c9d8800c8057014c03184ff0052051408d80b524a61a840c281870e6e221c01782db0056008c7a5808d099202cc007872100424364a3581f10a520d842c385a510820ddc036833d00f201f41378bc501974cac11f8c7280fb09a4119823f18a101e658a8235047e2d12036c3bd020a2f141348347174100ae01780530052051408d92531382061c015817924fe20ac03e874f0a3a0214138402b805e014c27f8029028a046c929873700da1b4442082ad0b4a1d3c015872f06ce0d82036c18700a600a40a2802f09fe04f492989c10d4201b4415890b10b20cb42bf869480db0614350801b0062061c029808505b6018c0b38029023602d44e08737110e05ec01280272762141c29f80cb00da01e45ad8ca3047230ba03ccb7d045a14ea036c2210cae3bd425089dd11c62d6a017c053005204f40a2811b030a221c03c84ff031205f4350801b1daa068403189c1005e02140fa807d0e9e147413d827f25aa01b4156829f06060f6a036c3550d4201b434a803108be0f24063834705a1031e0638b491662088c5b940c786a214ea03cc05309fe0d540318029028a27043508185030e3d2c04680b3008201e403680c70d2a0a6c42c93b31e124b1c19040c780a6018c7a5808d00821a840c38185138202cc03c8405001e0acc2ef883502ee106c00683cf1ea501e61ae93b1001a0c82014c6a1016a014c17d810103be214442688371086008c03c8979011a00a40208175096a0e4203cc01700c60f2c945829d0621014e0298145109a073a029c41f0236058405a86a1030a061c39b8887020e059c02981510036088401883a704c2032c03380690e0620d442080df00f20cf43d989b311ce1c1c5ad8ca712d2029c61d4079910e04f418b811900ce151406f8f2900360bac98985290a5e0e9c08d802f04ae4a4c063824f05b6067c1d8843100d2068403c8105094a06cc14784b30a8e3fd48108483061a2dca0d9c4b30a8e40cc7f840df80360e9c18b80df036609da218c55b09060b421ebc02b06ba) (q (ReplayFast.packedGroup 6 0x94c12f401f8162005600f801510a2214c0858101005a014c024831f00b702040d18078805b007c00a8853039d007e09180150216040400f8053081a00b419086cb03fe062ca8c402d802a042c080801f081a014c10d818b0431007e00f8093024607a400a8851109620fc429810b03a604040ef8107005a0b6c36581ff01f601d420e807700b601fc010930302364224177806704e64e9a02dc41b03d200540e9810103b63dc41fd80b906b100b600a885310a2042c083810100ea007c00a883f10a6042c0e9810103be01dc016832100b60fec16d809d015604bc061823f18ee204463140c3968a204459a40ab8986037a04ec19104660302016c015107e214c0858077005a048c0f481d302020fdc16d807f03324a342368462812700540e9810103e207bc19083e307ee0664743401f802a214c428810b0202041c0e982db107e077c20383fb081a200400f88c500ee01fe2da80ce80a70054085810103be101c029407587c6007a024c0150216074c1fd850a802b00540c58015009221340ce4053900225e2024c1cf009200540308272809304040858f4b002a044498f4041860236140b58cce802b042c020801500a601d442680dd00fe121c055883b0092077c38f829b016a0f4c89e80e7223501fe255912880eb074c03a810b03be13ac6e940758126014c0858015107601d42da81ba80eb014c080802302de01d442380150216077c153871f072e02d403f8175013a3512049c101004605b402087a30216077c194407580a6213400a81010046042c0e981df05020b6c0b6832880a700540e781010082042c0498053007e008c0d6811300ea06fc05a4075839e05c464e82f6802b0104080810b028a03ac03a80d3019e005408e8053804606e402940158216040402480230426040c016814503a6077ca858397007e005400b880100c252cc18880c305da0a74136830f0a0a149c0be80b7816e0752067c4b5097501d607581010046040c020810b0b9e033c03a84c306f101d60a28049038601d407f40cf908e012408080230426051408581df054e0ab407881b900a6542c1cb803f019e005400b88010622247c06140f1a26a447c244836f0f3a1e4c8978177226103ae08181d305b601040808023034606b40d580f11076049c2da81450092486407590f4824f16d480740f18202008c0d581ad0346040c0a280410092042c06980f105e603ae0e982db02da542c093806129660994075412783a60b6c0b7816d2a160184a598cb4823b12d489640f1896a43c2069c02300af0b5c0d684b52295010608581010046077c020823f12f90106020804900ad033e01681d30da2494c3a7872f061d01d6243805783be0b4c6d140418202008c08581d300ae018ca6e850b09fe3d2c020802108e607fc03a80f1108e20ec156871f019e0a6c05a83cf02ea034c0de837f077640f2078c1b900f1034e08081b9004501d608581010092077c04980d3109a0ab438f80cf00ea147c20140d3895643b202bc10b039e213417382030e3e040401180490216074c0ef805701a609940ea842d090e0b241408cc081a71c840cc82812621033e41d8847098228b41478470813b0dfc8fc409b8782222c6154059819e05b4075404981360164aac80490202074c1f1810b03be073c41d82db013a02ac29182bf01a502ae25584c31fbd027625581a4813708140248185027e042c08082ad03be0e5c02c804902020f8c08580790126069c040c4ab022501d616684cb1319016602481850202074c1f1810b03be0164040809b035e126c0b995ab022202d415684b500e9026e01094dc80b304041898049030a042c0e981df2b5602040af8057022205cc0d781992a3e112c27d81f68093061424d83630202012418981df0102057c0e9810b030a016424d83e301364e2414a8855021603c40dc81b7096a24da04dc18b009200b409181e90216074c08081df01364a3423680ab0a52422423e949f0dfd026e0ef810103a6042c0c2804900b20c4c1f1819908d20272040c18503a60404162899f0331016624d8293023901260c2849b0202042c0ce8049053e0da4a8c822f025a01640938449048e1094ab34059830a077c080810b07c60674024849b06d254641178059025901260c2810107c6067424d8049028607bc04d808106d20d920a1c18502020f8c0ce95590263038c11382331875038e0718b42825b061424d810b02020da40ef839702025564ad583e303161a8402980b321e5047609181e929ba142c01083eb08fa02aa078c55d0386037e25a8fd680b3122c1c281310259015e01180b500ae016206bc8111b05030606f8c8a80f312ac03c40ab83e24a34294811a813b56ac24b844b0d4202a400540938956110a03fc2a7075501d603f803f23ea01fc0d693992271016604e900480af06dc0e190ec80170634261800a8087062c011401f8046066c067400b893a388c03a81e9028a048c0c58101004612d4814801f0a4e14bc4298637108e402c04981d30422050c0d6811d0fde3f94a43800b27c620049418ced274d007e25a902903160404011812303d240bc021853f00ae214c03a8e230c6e402c04981ad023a03c47f285bd00ce42240fa8521032e0a54239801e80af40bc021818b0202008c25a902903d2388c03a8bb5029a214c04980f11771010e0c581010046) (ReplayFast.packedGroup 6 0x104403d8395090600a44858a0d003a048419d845f00962cdc01c81f9065a02fc141404b80d203e408283070506062c0224039966e04d45bf4029800601a407f8103000e003c2088395090601ec12f805d035e01445c58b3703f20a0c01e82370646025404c93510a7e2e8c76788110351003e1f1818304560ea431a80ba800f001403481a1022613241ca83ad034600a4031808d001e272408983fb072900160348003067a03fc08180cd0b5213fc00b806500c20c1c00282db0992001c05c802902da03e45e28a2b0ff62d341ee834d06fa2d1a003c069019a00fc00380ab030a0c82003c069019a16a49f181dd06710016066810307c6060c1d48023252a0424a0740038182005403482db05520e5400180cd0b52018414f800509920402002c06905520e5427f84b500d203342d48061060e019402584dd228246c412486cf0076263c4808907257623f4414825d059e0e14400858909621424011951902d20a0c04888b08007045c07f810b05b6005403480c1020612d41e880030946127c04484dd0716273447988f711f249ec46588d5052646c40029179131e51a418281a922820ec4031822b04be021401c906b000e05e4a3e93b904e5001e1828027033e02549a88ecf078500165f391b08007005425a83d10182045c16d84c700d2022426e838b0d9e273447988f911f6233446a92eb25ca04ec0018549000a001c28487f9050609ec18383e90472088c06a4089853e01a201cc039020607e43fc8137029a00140038275011202ba08bc01500d2030415481130729042e00a8069018201741f182a9072a042c089c1c703720eb2085c015018201a402e82a9072a0f8c27f81c7035a00a2083c4b522090406139802281ff005407940f182220852075ca1b098903a61668c2a81cf00540d940e3a7c616a2040c075110e040c06f80e30102138c1d340e380ba008c00a8bb5110e073411981ed02b900ce3dc846907060a5401940df802a221c045c1cd015901d64438074806b022c01a80c1802a0ef201bc053138100d6066801500ba104401b82db07123b541cd80c101be13bc01a845f05820f2206fc01500ba00b48e6839f21c1030600a8541056900de0458037019a005402e80df018202c407183988183022c00a85ab0822150c2108037019a0174029829b233603041e4814d108220bc8f1826713e6044404040c1a4ae005402e80e7108216946d18015106a061c8f083b7018208e41d940e7802a01748f18241090e368a071c2e11082169206fc08b096503360e5807a810f0734108407b811601ec0438835002a172412f80de810f01ec00a80b1004a0334043805d00a60e8411d823d003606c206fc05d0742033600f94b3035e4c3c20d80cd022a006c71e40cda9660114045807b00a601740d78a91261e009441182db019a0dc414f84da819b01ec01281af15224c3c074805300ba28bc00a80cd106a03da066c01500ba014c1df407b80f618d403a819500ea062c06640d980ba014c20540cd839a01741a18211073101ee00a82090222022c0e2861b00f6017416d834300a6033425a839908024c3ca59871b055a0a9c20d804501ee26e451740cd882201740458111038a0d0c0669257073103360458111038a01ec02e8343019a1bdc15682a701b2502c1cc40d98222017416d834300a620ac35592531eba06240228031178a373c17e810f05121362066c34303c601741ad94a5072a0e8c24380d9281652cc1d78919100d01ee0eb87530561017600a8245032a0174058807a80bb081c156805c80f7033412f807b014a0da4103407b819a097c103828306d2031202ec06900f6045c0668053030a0914103825f063603f41b480b1018a1a8400580e3073a0f1c143928d0a5e05443c3886b00ba373a03dc207019a097c03d846924ae0fd40f381e5023206144178231133e135c125870b2bba0d8c79480b1019a097c02984450d420ee428b407b819a091412f8053030a103c38d882f0496079c0f281190636039c07e8ebf07aa22ec0cf928d08da0c9429787f50d420544005878700f60d041ce8dcf1a26375c43084650ce6362a066c0df040e061415882ad0222014c06682e31d7e1a8420b800a81cf06141f840df8522075c03440dd820601d2054c6a101520702067c46929510326121802281871424062828906e901be081806f01862f1438d9417019200540ad40c9820601bc06186a10e36505c01282ab06ba0da400a8103178a2df40648bc703aa1d7492681c9242903265d081a1002a052c13280c905b606645158b9509920f7c89540c3819e040c00581cd01a62e840d8871b0e2a0af400a86ad01860a3407282568187040c00580c30361034e00a8185015a038a061c103174208d45a1801316fa039406140cf8206002c0d8871b0e2a0af40d08015067a0d741b48b7d01860b1c15c814b04ca096423d819901d9030e5d0845902062ed43818bc50a822f1c0ea875d0d6a1ec45ad89b303e249bc77a886f177e2024a2781d08173086c01f84ff193a52ca052c36d01720a240528c8281730db41448d0a815706bc64e808d042e005c86c409f8846027a04ec1e1085d024e088815c810310646e7407f83b2093203cca05166d014e081805280bb0a2402e4053802a014a03bc39b0e9a13fc0344075802a0602029c1bf0301012600a82de805b)))) (q (q (ReplayFast.packedGroup 6 0x174293800d001e104a008c01f0022002c01680230036333402a823f1b4500460e680150022052200dc22700150046005802d002a02c4011800f047e0b4a005c00f1742014c0268bb9003e002c011801110462efc2bc820b00c6006c220801508fe2f14963802501ca013c5e382d508b62af432b881117120f644ec8033008222dc0b385b7098e06540fe404d80a6007c00580230022082c031847f178a054c1658b89009e2f1c41192c7177e039416a40418066005421d83af010a0c5a012d351057614bc024401b822a006c0264011803e002c011802b1686088c5ad400b80a601940d0801f177200540e2800b172a08d45a1822916b604ac18e81b10049002e29b804100ca2ee40338053076200445e381ef0342007c5de8b890e120b6c37380610f9a06c404e800a802306840a58187050a2efc0cc8a2b002101060e6806500822ee2032c23500ca2d0a033c22916b5019608a801f176a020c0a640258106009405c800a80c707cc5ad406183c20cba02ec16103f5016e00a814e80b3014c04d4057880e0bb2028c05d1b45012e0298d12808f00540f3403f80ba366a01dc015041d00ce00a803e805f027c050402d80ba0a62015c05d023e014c1a1801501620a6408a8083007603340ff802d03621a842b680fb0666096c00181cd005600f45178308804f005442b4021802a216a00bc18f00f22ed2007c00f0636000a007c1cd030a084418d81cd004e00540c280ad00ba00cc071815f27c6112416281850042017496880150b26005c16d84c90a46003a00bc1cd030a008402e92d1002e0054056804706d2090c0e68015030a02b40408051005d00ce00a81850066009c35982ad093500ce0048033251a118407340338066073400a8185004e02b40984033839a00540c280928043061400a805d019200844128073006606140108825002a0ed4156829b019d00ce0e6805d002a0614056802100660bd2010c185002a090c0c2804b01ba0082025c1cd002a06140569551018900860c29551004100be0e680d2804307340178021004e00540c280ad0d42029405981b4805f07340138469002a0614056805d03e24a34073804b05b20b1417f849700a6027c1c082f90896209c05280a8804300bc010405180e2030a017c015030a065419b8015030a0174033819727720d7c010836312861c8c13c941b0271008602e802f002a009c35981cd00ba008400a8185015a0a940ac9310807f01ec0f24029832a060200ec05d00a64b141a18195002a03145178371006a415c0aa8fba8007005401480f30966000a002cc7509ca325a001c029002a01a400e8029002a1044154840d080e0fec002803f193a4f54001403f803a104414b82a9069e0054014840700120ef4183803f011a018c19f403f801201dc01f803d075a0a0c10080ef131900160818251017203842d483ad00120ef403b898d000a100a025c015030a0c9200ec051003a040c0148015055210340c5804b178a00241de80770689012e00a8009077a01dc1a483470a69007600e840d00ae012c4438029042a002202bc029002a015c09e83a280af00540148051080e0aa4151810300120efc19f807d024a1b2a001c33f00050146014801500d1012e08a807c808708444034041910e084201dc0250362002a01cc081029a00e2018c05d00a600c406c82208053104401440399bb2375c4458da28053213c00a802900720322014c71b0e3e0fec20682af109e20f400a803b05b60734121802300be01c42648029204e0844040814d074a035c0a08dd8807707ac206884f002a00ec0ae8115032500ee42780f1004500e638f884f178a00e400a824300de060201cc2af109e0054014803905b6132412190270f3a1e4c0058177204100e64278849049e03c44be402985560d4a00bc039005200440d0803b002e068c0834017807e16a400b8009013a524a01dc057007300a4008803b00720abc0d6821c807300e4014807b008500ee01480cd0076008c0c58038807700a406682af054e0ab401f8039193a0a6c0818011296606b424d91a7239645cc85583c52bca083407c834d169900e6014807b063e00a400881ad00720abc03d805b001209ac161811501c500e625591fc8053005407e402780ba0f8a00ec41100850046008913f032a00542599146802300542a08180800f001c00482af055a0812003c009054e0ab401782db000e0044011832101ee060c1d48453017a036a008c0070012008c41a8242800f00bc004829b054e0abc16d84c9000e09941e98011106a20bc02c918d240e46e4928803b014500461d883d32256444488e882f007645545ab9144800f0b6c264800905360a9c15782ad0332001c8919111223a12ac24f803b0d9e44dc008890111fa1b24a6b88292286411416785192a3100465f388dd060a12da003c2db0992286c003836b021a150c8cd86cf07c200ec16e400f89863f82004c0150007000c16d400782da05bc657804106a228aa002c35101d1000e2598007000a000c07f8103075a003c00483e30306008c1d480110175002600180ff04be012c001806908220e5424180ff0206017412f9257006201ec0bd80630762001419e8b4d166e27ec0fc8283007a009c0478095012e0c1c5208a2f018e0fb40688b7f025204cc004400f800e0014034800301fe040c007805d04be) (q (ReplayFast.packedGroup 5 0x141c0164037910e00ec001802700421c6c00a8243006e01542668041089e010a020c887002a090c38d804100b609ec016401f910e000c0138021002a090c007841b085210ac0278061006e0154266805b007a0bc414d8063022a00ac00f8c9d19a5018e4da8045006a0cd40054061910e000c01082a7055a155202fc0030042005412195c50516013e153841b084e05dc597403b910e005412180df009e00ec0a5828d102a002438d8259057210542828165083600b4841805a809f037c44380150486003c034871b00be0a3440a8259082a1414016908304c6013a02fc0df0075013e2618374809703ac7f040258002221c00a80250116013a019c00f00660c8201dc031001e0c82012c001004a001200dc19500e900160078887002a04ac00d8004801b003401d804a80a7052c132819880870734021403980a600e202ec053016d001e029800680b7014c036405580a6494a005c05302fe002a028c0530169013e228800a809b01c400540498512002a020c053282d0016029800480770d2c005402f80a61e02016c1cd0a7d007e0e68636803708e4005401180a60dc2006c35100150006007800d0002006c008800b00a6045408880cb0045006e029800b038a04541f38da08023014c0888dcf12ee0532006c00b0002071408a8111001a004411c8c9b004a01240ca8398802300346d8802505a100360058001022a003411c822d1876002c0008111001a08fc01183510472208c16d865724ae208c4348001038a04543ba8c671912276440882d50af222dc63084090066059c2db8011098d00360008111001a006c011400d801608cc006401b80160b449638869000207140888d9b021e208c92b80510a9a0b6c00680a71a563bd44eb88e10c8635442048033003600460ca805b087625ea006c11518e90006007800d05a20034007800118ea002c02992c70022003400f8083016a00ec00782330046208c92b82db1b5a006e6d88d2b1aee12d41e6401180a6002c006801f001e000416892c7021e08941198022801b002c029801f000208e4116823f004600341a8810f18710036041801f001a00ec0008011001608b411c8c3b001608fc011882305b6495c11c8c6705aa31840a9814d19110046514800a801b000400f800b001e366c11c8c8280030734008807f0002062c13e4001801600b401180010172003c00d800b004608fc6604001802200340e6800b00a600b401182db099201c405a802f177a0054007821100061acc8038001047e055c0a38fe108261fac1389345086611cc4df806b274e0ba47fa8ff1056e20d402f8841076e0e342a2400d801600b401181ef03f6) (ReplayFast.packedGroup 3 0x994029804a803300540034013801e00e2005c8870016003c6d1801504860534040400b832a0062001c0010006002c4438087110e0054121800f007200260a582bb13e6205420a871b0011002e00d8000800700044438015005200044438003004a00ec0058013005600c401580210e2a1c6c013814b04ca0a2c3b984150726015c0198163008d007e01580308027005444382430046002c01d800f01da014c02e400b910e00ec0018021055a00ec443805f001e007c01b80150486000c0108715054e0a6c35682fd007a00b400983ef28fa26d402280f5006a0cc4005401388a6004c4f5802e805b090c0459449008a))) (q (ReplayFast.packedGroup 2 0x54121800f003600e2003c00b00b2221c00a800f051a0034008802902960b6c00a84c9009a00240038ffa8017221c00a8029001e221c00a82430016134c01f400b910e0054121800f00160b6c01184c9009a004c06280171f820dec071903f025e368a009c023009a003c16d84c9110e005409580190026) (q (ReplayFast.packedGroup 1 0x444380150486001c015800b00a20024024800d000a007a006c015048600ac062800f051a0074006801120a90026443801504860202003c007110e) (ReplayFast.packedGroup 0 0x2221c04380030002221c003832b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38987 : (runProg 6 (evenMask 217) (s38987,get4 s38987 0) p38987).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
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
  have Z5985 := (m.poolC false [3, 27] [12] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h34 h35 h62 h72 h80 h84 h98 h99 h103 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s38987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z2986 124),Z6825,(R u1 Z3 1)⟩,⟨(R Z718 u80 80),(R Z4010 u72 72),Z7713,(R Z718 u80 80)⟩,⟨Z1451,Z4996,Z1451,Z1451⟩,⟨Z2281,Z5976,Z2281,Z2281⟩⟩,⟨⟨Z176,Z3260,Z7066,Z176⟩,⟨(R u84 Z971 84),Z4352,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1617,Z5161,Z1617,Z1617⟩,⟨Z2469,Z6154,Z2469,Z2469⟩⟩,⟨⟨Z365,Z3500,Z7275,Z365⟩,⟨Z1146,(R (R Z4688 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5464,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2626 u99 99),Z6418,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z544,Z3733,Z7545,Z544⟩,⟨(R u93 Z1299 93),(R Z4828 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),(R (R Z5678 u62 62) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2835,Z6636,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3033 124),Z6865,(R u65 Z30 65)⟩,⟨(R u16 Z779 16),Z4068,Z7800,(R u16 Z779 16)⟩,⟨(R u93 Z1487 93),(R (R Z5040 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z6010,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z247,Z3310,Z7116,Z247⟩,⟨(R u84 Z1028 84),Z4428,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5220 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6216,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3547,Z7335,(R u65 Z447 65)⟩,⟨Z1180,(R Z4740 u72 72),Z1180,Z1180⟩,⟨Z1974,(R (R Z5530 u62 62) u126 126),Z1974,Z1974⟩,⟨(R u84 Z2673 84),Z6451,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z565,Z3811,Z7576,Z565⟩,⟨Z1352,(R (R (R Z4857 u62 62) u72 72) u126 126),Z1352,Z1352⟩,⟨(R Z2184 u98 98),Z5734,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2857,Z6674,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3089 124),Z6912,(R u65 Z64 65)⟩,⟨(R u16 Z795 16),Z4134,Z7822,(R u16 Z795 16)⟩,⟨(R u29 Z1503 29),Z5089,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),Z6050,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3353,Z7161,(R Z295 u72 72)⟩,⟨(R u29 Z1057 29),(R (R Z4508 u62 62) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1818,(R (R Z5266 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6268,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨Z488,Z3596,Z7377,Z488⟩,⟨Z1204,(R Z4764 u72 72),Z1204,Z1204⟩,⟨Z2030,Z5588,Z2030,Z2030⟩,⟨Z2763,Z6486,Z2763,Z2763⟩⟩,⟨⟨Z581,Z3850,Z7636,Z581⟩,⟨Z1386,(R Z4894 u72 72),Z1386,Z1386⟩,⟨Z2231,(R (R Z5784 u62 62) u126 126),Z2231,Z2231⟩,⟨Z2873,Z6724,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u45 (R u29 Z3121 29) 45),Z6987,(R u65 Z115 65)⟩,⟨(R u84 Z921 84),Z4212,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1566 29),(R (R Z5125 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),Z6092,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z343,Z3452,Z7230,Z343⟩,⟨Z1122,Z4564,Z1122,Z1122⟩,⟨(R u34 Z1834 34),Z5424,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u49 Z2576 49),Z6374,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z509,Z3649,Z7506,Z509⟩,⟨Z1231,(R Z4800 u72 72),Z1231,Z1231⟩,⟨(R u103 Z2057 103),(R (R Z5623 u62 62) u126 126),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R Z2810 u39 39),Z6530,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z613 u80 80),Z3902,Z7671,(R Z613 u80 80)⟩,⟨Z1425,(R (R Z4935 u62 62) u126 126),Z1425,Z1425⟩,⟨Z2257,(R (R Z5864 u62 62) u126 126),Z2257,Z2257⟩,⟨Z2892,Z6772,Z2892,Z2892⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z2999,Z6833,(R (R u1 Z18 1) u33 33)⟩,⟨Z722,(R Z4028 u72 72),Z7718,Z722⟩,⟨(R u124 Z1455 124),Z5005,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2285 124),Z5984,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R u84 Z183 84),Z3272,Z7087,(R u84 Z183 84)⟩,⟨(R u84 Z1016 84),(R (R Z4364 u62 62) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u16 Z1626 16),(R (R Z5176 u62 62) u126 126),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2478,Z6178,Z2478,Z2478⟩⟩,⟨⟨Z369,Z3506,Z7291,Z369⟩,⟨Z1153,(R (R Z4704 u62 62) u126 126),Z1153,Z1153⟩,⟨Z1924,Z5476,Z1924,Z1924⟩,⟨(R Z2651 u20 20),Z6426,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z548,Z3763,Z7549,Z548⟩,⟨Z1315,(R (R (R Z4836 u62 62) u72 72) u126 126),Z1315,Z1315⟩,⟨Z2136,(R (R Z5700 u62 62) u126 126),Z2136,Z2136⟩,⟨Z2844,Z6648,Z2844,Z2844⟩⟩⟩,⟨⟨⟨Z35,Z3038,Z6869,Z35⟩,⟨(R u16 Z783 16),Z4088,Z7805,(R u16 Z783 16)⟩,⟨(R u93 Z1491 93),Z5050,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z6018,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z263,Z3319,Z7123,Z263⟩,⟨(R u84 Z1032 84),Z4450,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5236,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u113 Z2511 113),Z6230,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z465,Z3574,Z7345,Z465⟩,⟨Z1190,(R (R (R Z4749 u62 62) u72 72) u126 126),Z1190,Z1190⟩,⟨(R u103 Z2007 103),Z5538,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u49 Z2687 49),Z6466,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z569,Z3820,Z7605,Z569⟩,⟨Z1356,(R Z4863 u72 72),Z1356,Z1356⟩,⟨(R Z2188 u98 98),Z5743,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2861,Z6682,Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u124 Z3093 124),Z6946,(R Z87 u98 98)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4146,Z7826,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1527 93),Z5093,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),Z6057,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3372,Z7180,(R Z299 u72 72)⟩,⟨(R u93 Z1082 93),Z4528,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u35 (R u34 Z1822 34) 35),(R (R Z5283 u62 62) u126 126),(R u35 (R u34 Z1822 34) 35),(R u35 (R u34 Z1822 34) 35)⟩,⟨(R u49 Z2529 49),Z6276,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z496,Z3617,Z7386,Z496⟩,⟨Z1211,(R Z4770 u72 72),Z1211,Z1211⟩,⟨Z2044,Z5599,Z2044,Z2044⟩,⟨Z2773,Z6501,Z2773,Z2773⟩⟩,⟨⟨Z585,Z3857,Z7641,Z585⟩,⟨Z1402,Z4904,Z1402,Z1402⟩,⟨(R Z2239 u99 99),(R (R Z5805 u62 62) u126 126),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2877,Z6741,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3211,Z7012,(R u65 Z126 65)⟩,⟨(R u84 Z925 84),Z4236,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1580 93),Z5137,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),Z6100,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3462,Z7236,(R Z347 u72 72)⟩,⟨Z1133,Z4574,Z1133,Z1133⟩,⟨Z1838,Z5433,Z1838,Z1838⟩,⟨(R u49 Z2586 49),Z6382,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z516,Z3672,Z7510,Z516⟩,⟨(R u84 Z1238 84),(R Z4804 u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2062 103),(R (R Z5645 u62 62) u126 126),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2819 103),Z6608,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z618,(R Z3980 u72 72),Z7680,Z618⟩,⟨(R (R Z1439 u20 20) u60 60),Z4961,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2268 u60 60),Z5935,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u113 Z2928 113),Z6777,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3018,Z6838,(R u65 Z22 65)⟩,⟨Z750,(R Z4036 u72 72),Z7725,Z750⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5011,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2297 45),Z5998,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z195 1),(R u124 Z3295 124),Z7095,(R u1 Z195 1)⟩,⟨(R u84 Z1020 84),Z4382,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1650,Z5183,Z1650,Z1650⟩,⟨(R Z2485 u80 80),Z6186,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u16 Z373 16),Z3533,Z7313,(R u16 Z373 16)⟩,⟨Z1160,(R (R Z4730 u62 62) u126 126),Z1160,Z1160⟩,⟨Z1948,(R (R Z5501 u62 62) u126 126),Z1948,Z1948⟩,⟨(R u124 Z2659 124),Z6434,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z556,Z3774,Z7555,Z556⟩,⟨Z1327,(R Z4842 u72 72),Z1327,Z1327⟩,⟨Z2152,Z5712,Z2152,Z2152⟩,⟨Z2848,Z6656,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u124 Z3081 124),Z6875,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u16 Z787 16),Z4104,Z7809,(R u16 Z787 16)⟩,⟨(R u93 Z1495 93),Z5062,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z6026,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z281,Z3325,Z7147,Z281⟩,⟨(R u84 Z1036 84),Z4472,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5253,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u113 Z2515 113),Z6242,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z475,Z3582,Z7349,Z475⟩,⟨Z1195,(R Z4754 u72 72),Z1195,Z1195⟩,⟨(R u103 Z2019 103),Z5568,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2719 113),Z6473,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z573,Z3825,Z7612,Z573⟩,⟨Z1360,(R Z4871 u72 72),Z1360,Z1360⟩,⟨Z2199,(R (R Z5752 u62 62) u126 126),Z2199,Z2199⟩,⟨Z2865,Z6700,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3097 124),Z6953,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4164,Z7831,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1532 93),Z5104,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2383 45),Z6076,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z317,Z3392,Z7202,Z317⟩,⟨Z1102,Z4538,Z1102,Z1102⟩,⟨(R u35 Z1826 35),(R (R Z5301 u62 62) u126 126),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u113 Z2549 113),Z6288,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z500,Z3633,Z7489,Z500⟩,⟨Z1221,(R Z4775 u72 72),Z1221,Z1221⟩,⟨Z2048,(R (R Z5606 u62 62) u126 126),Z2048,Z2048⟩,⟨(R Z2782 u126 126),Z6512,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z599,Z3875,Z7662,Z599⟩,⟨Z1409,Z4911,Z1409,Z1409⟩,⟨Z2243,(R (R Z5816 u62 62) u126 126),Z2243,Z2243⟩,⟨Z2882,Z6753,Z2882,Z2882⟩⟩⟩,⟨⟨⟨Z159,Z3234,Z7025,Z159⟩,⟨Z936,Z4252,Z936,Z936⟩,⟨(R u93 Z1590 93),Z5143,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z6120,Z2435,Z2435⟩⟩,⟨⟨Z357,Z3471,Z7242,Z357⟩,⟨Z1137,Z4596,Z1137,Z1137⟩,⟨Z1864,Z5443,Z1864,Z1864⟩,⟨(R u49 Z2590 49),Z6392,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z531,Z3691,Z7516,Z531⟩,⟨(R Z1251 u72 72),(R Z4814 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2070,Z5654,Z2070,Z2070⟩,⟨(R u103 Z2823 103),Z6618,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z3992 u72 72),Z7687,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 Z1443 124),Z4975,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2273,Z5956,Z2273,Z2273⟩,⟨Z2942,Z6799,Z2942,Z2942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3029 124),Z6861,(R u65 Z26 65)⟩,⟨(R Z773 u80 80),Z4052,Z7732,(R Z773 u80 80)⟩,⟨(R u29 Z1483 29),Z5016,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z6003,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3300,Z7111,(R u65 Z227 65)⟩,⟨(R u84 Z1024 84),Z4402,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1656 u80 80),Z5189,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2492 49),Z6208,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3540,Z7320,(R u65 Z434 65)⟩,⟨Z1170,(R Z4736 u72 72),Z1170,Z1170⟩,⟨Z1966,(R (R Z5519 u62 62) u126 126),Z1966,Z1966⟩,⟨(R u124 Z2668 124),Z6444,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z561,Z3797,Z7570,Z561⟩,⟨Z1346,(R Z4850 u72 72),Z1346,Z1346⟩,⟨Z2172,Z5720,Z2172,Z2172⟩,⟨Z2852,Z6664,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u124 Z3085 124),Z6896,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u16 Z791 16),Z4120,Z7818,(R u16 Z791 16)⟩,⟨(R u93 Z1499 93),Z5069,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z6036,Z2329,Z2329⟩⟩,⟨⟨Z291,Z3335,Z7152,Z291⟩,⟨(R u84 Z1040 84),Z4494,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u39 39),Z5261,(R (R u35 (R Z1787 u33 33) 35) u39 39),(R (R u35 (R Z1787 u33 33) 35) u39 39)⟩,⟨(R u113 Z2519 113),Z6250,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z482,Z3589,Z7371,Z482⟩,⟨Z1199,(R Z4758 u72 72),Z1199,Z1199⟩,⟨(R u103 (R Z2026 u99 99) 103),(R (R Z5579 u62 62) u126 126),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2750,Z6478,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z577 16),Z3830,Z7617,(R u16 Z577 16)⟩,⟨Z1370,(R (R (R Z4887 u62 62) u72 72) u126 126),Z1370,Z1370⟩,⟨Z2218,(R (R Z5772 u62 62) u126 126),Z2218,Z2218⟩,⟨Z2869,Z6712,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),(R u124 Z3102 124),Z6977,(R u35 (R u1 Z101 1) 35)⟩,⟨(R Z904 u20 20),(R (R Z4184 u62 62) u126 126),Z7846,(R Z904 u20 20)⟩,⟨(R u29 Z1555 29),(R (R Z5113 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6084,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z325 u39 39),Z3427,Z7208,(R Z325 u39 39)⟩,⟨Z1114,Z4552,Z1114,Z1114⟩,⟨(R u34 Z1830 34),(R (R Z5308 u62 62) u126 126),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2555 113),Z6354,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z504,Z3642,Z7495,Z504⟩,⟨(R Z1226 u20 20),(R Z4780 u72 72),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R Z2052 u39 39),Z5611,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2786 u126 126),Z6524,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z606,Z3883,Z7667,Z606⟩,⟨Z1413,Z4926,Z1413,Z1413⟩,⟨Z2249,(R (R Z5852 u62 62) u126 126),Z2249,Z2249⟩,⟨Z2887,Z6759,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3245,Z7054,(R Z165 u20 20)⟩,⟨(R u84 Z967 84),Z4328,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1594 93),Z5148,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2455 16),Z6146,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u16 Z361 16),Z3493,Z7266,(R u16 Z361 16)⟩,⟨Z1142,Z4652,Z1142,Z1142⟩,⟨(R (R Z1868 u98 98) u99 99),Z5455,(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R u113 Z2605 113),Z6402,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z539,Z3726,Z7541,Z539⟩,⟨(R u93 Z1286 93),(R Z4820 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z5666,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2830 103),Z6628,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4002 u72 72),Z7709,(R u16 Z682 16)⟩,⟨(R u84 Z1447 84),Z4981,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2277,Z5964,Z2277,Z2277⟩,⟨(R Z2970 u60 60),Z6821,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z2987 124),Z6828,(R u1 Z5 1)⟩,⟨(R Z719 u80 80),(R Z4012 u72 72),Z7714,(R Z719 u80 80)⟩,⟨(R u124 Z1452 124),Z4998,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2282 124),Z5978,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u84 Z177 84),Z3261,Z7082,(R u84 Z177 84)⟩,⟨Z979,Z4354,Z979,Z979⟩,⟨(R u16 Z1623 16),(R (R Z5163 u62 62) u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2472,Z6156,Z2472,Z2472⟩⟩,⟨⟨Z366,Z3501,Z7281,Z366⟩,⟨Z1147,Z4694,Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z5469,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z6420,Z2628,Z2628⟩⟩,⟨⟨Z545,Z3756,Z7546,Z545⟩,⟨Z1304,(R Z4829 u72 72),Z1304,Z1304⟩,⟨(R u109 Z2122 109),(R (R Z5691 u62 62) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,Z6638,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3034 124),Z6866,(R u65 Z31 65)⟩,⟨(R u16 Z780 16),Z4078,Z7801,(R u16 Z780 16)⟩,⟨(R u93 Z1488 93),(R (R Z5045 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z6012,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z255,(R Z3314 u126 126),Z7117,Z255⟩,⟨(R u84 Z1029 84),Z4430,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u34 Z1723 34),Z5224,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u113 Z2508 113),Z6218,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3550,Z7336,(R u65 Z452 65)⟩,⟨Z1181,(R Z4741 u72 72),Z1181,Z1181⟩,⟨(R Z1975 u98 98),Z5532,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6452,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R u16 Z566 16),Z3813,Z7577,(R u16 Z566 16)⟩,⟨Z1353,(R Z4858 u72 72),Z1353,Z1353⟩,⟨Z2185,(R (R Z5736 u62 62) u126 126),Z2185,Z2185⟩,⟨Z2858,Z6676,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3090 124),Z6920,(R u65 Z66 65)⟩,⟨(R u16 Z796 16),Z4136,Z7823,(R u16 Z796 16)⟩,⟨(R u29 Z1505 29),Z5090,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),Z6052,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3355,Z7165,(R Z296 u72 72)⟩,⟨(R u93 Z1070 93),Z4514,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u35 (R u34 Z1819 34) 35),Z5267,(R u35 (R u34 Z1819 34) 35),(R u35 (R u34 Z1819 34) 35)⟩,⟨(R u49 Z2526 49),Z6270,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z489,Z3613,Z7378,Z489⟩,⟨Z1205,(R (R (R Z4766 u62 62) u72 72) u126 126),Z1205,Z1205⟩,⟨Z2041,Z5592,Z2041,Z2041⟩,⟨Z2764,Z6488,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z582 16),Z3854,Z7637,(R u16 Z582 16)⟩,⟨Z1394,(R (R (R Z4896 u62 62) u72 72) u126 126),Z1394,Z1394⟩,⟨(R Z2236 u99 99),Z5785,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2874,Z6726,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u109 (R u93 Z3147 93) 109),Z7009,(R u65 Z116 65)⟩,⟨(R u84 Z922 84),Z4220,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1567 29),Z5127,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z6094,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3455,Z7231,(R u103 Z344 103)⟩,⟨Z1124,Z4568,Z1124,Z1124⟩,⟨Z1835,Z5426,Z1835,Z1835⟩,⟨(R u49 Z2577 49),Z6376,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z510,Z3651,Z7507,Z510⟩,⟨(R u84 Z1232 84),(R Z4801 u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2058 103),(R (R Z5636 u62 62) u126 126),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2813 u39 39),Z6532,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z614 u80 80),(R Z3974 u72 72),Z7672,(R Z614 u80 80)⟩,⟨(R (R Z1435 u20 20) u60 60),Z4954,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2264,(R (R Z5868 u62 62) u126 126),Z2264,Z2264⟩,⟨(R u49 Z2895 49),Z6773,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3011,Z6834,(R u65 Z19 65)⟩,⟨Z724,(R Z4030 u72 72),Z7721,Z724⟩,⟨(R u84 Z1456 84),Z5007,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2286,Z5985,Z2286,Z2286⟩⟩,⟨⟨(R u84 Z187 84),Z3273,Z7088,(R u84 Z187 84)⟩,⟨(R u84 Z1017 84),Z4376,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1628,Z5177,Z1628,Z1628⟩,⟨Z2482,Z6180,Z2482,Z2482⟩⟩,⟨⟨(R u16 Z370 16),Z3527,Z7307,(R u16 Z370 16)⟩,⟨Z1154,Z4708,Z1154,Z1154⟩,⟨(R u34 Z1936 34),(R (R Z5479 u62 62) u126 126),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6428,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z550,Z3765,Z7550,Z550⟩,⟨Z1321,(R Z4838 u72 72),Z1321,Z1321⟩,⟨(R u34 Z2144 34),(R (R Z5703 u62 62) u126 126),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2845,Z6650,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3051,Z6872,(R u1 Z36 1)⟩,⟨(R u16 Z784 16),Z4094,Z7806,(R u16 Z784 16)⟩,⟨(R u93 Z1492 93),(R (R Z5052 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z6020,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z267,Z3320,Z7127,Z267⟩,⟨(R u84 Z1033 84),Z4452,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5242,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u113 Z2512 113),Z6232,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z466,Z3575,Z7346,Z466⟩,⟨Z1191,(R Z4750 u72 72),Z1191,Z1191⟩,⟨(R u103 Z2011 103),(R (R Z5540 u62 62) u126 126),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u49 Z2693 49),Z6468,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u16 Z570 16),Z3821,Z7606,(R u16 Z570 16)⟩,⟨Z1357,(R Z4864 u72 72),Z1357,Z1357⟩,⟨Z2189,(R (R Z5745 u62 62) u126 126),Z2189,Z2189⟩,⟨Z2862,Z6684,Z2862,Z2862⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3094 124),Z6947,Z88⟩,⟨(R u49 (R u1 Z846 1) 49),Z4148,Z7828,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1528 93),Z5098,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),Z6058,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z300,Z3375,Z7181,Z300⟩,⟨(R u93 Z1083 93),Z4532,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u35 Z1823 35),Z5294,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6280,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨Z497,Z3619,Z7387,Z497⟩,⟨Z1215,(R Z4772 u72 72),Z1215,Z1215⟩,⟨Z2045,Z5601,Z2045,Z2045⟩,⟨Z2776,Z6502,Z2776,Z2776⟩⟩,⟨⟨Z593,Z3861,Z7642,Z593⟩,⟨Z1406,Z4906,Z1406,Z1406⟩,⟨(R Z2240 u99 99),Z5807,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2878,Z6743,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3216,Z7016,(R u65 Z128 65)⟩,⟨Z926,Z4240,Z926,Z926⟩,⟨(R u93 Z1581 93),Z5138,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6106,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z354,Z3463,Z7237,Z354⟩,⟨Z1134,Z4576,Z1134,Z1134⟩,⟨Z1861,Z5434,Z1861,Z1861⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6384,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨Z518,Z3677,Z7511,Z518⟩,⟨(R u84 Z1240 84),(R Z4809 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u103 Z2064 103),(R (R Z5648 u62 62) u126 126),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2820,Z6610,Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z3982 u72 72),Z7681,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1440,Z4962,Z1440,Z1440⟩,⟨Z2269,Z5938,Z2269,Z2269⟩,⟨(R u113 Z2933 113),Z6778,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3023 u60 60),Z6856,(R u65 Z23 65)⟩,⟨Z767,(R (R (R Z4042 u62 62) u72 72) u126 126),Z7726,Z767⟩,⟨(R u29 Z1468 29),Z5012,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2300 45),Z6000,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z201 1),(R u124 Z3296 124),Z7099,(R u1 Z201 1)⟩,⟨(R u84 Z1021 84),Z4384,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1653 u80 80),(R (R Z5185 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2486 u80 80),Z6188,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z376,Z3536,Z7314,Z376⟩,⟨Z1161,(R (R Z4732 u62 62) u126 126),Z1161,Z1161⟩,⟨Z1954,(R (R Z5504 u62 62) u126 126),Z1954,Z1954⟩,⟨Z2660,Z6436,Z2660,Z2660⟩⟩,⟨⟨Z557,Z3793,Z7556,Z557⟩,⟨Z1330,(R Z4843 u72 72),Z1330,Z1330⟩,⟨(R u34 Z2153 34),(R (R Z5715 u62 62) u126 126),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2849,Z6658,Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3082 124),Z6876,(R u1 Z41 1)⟩,⟨(R u16 Z788 16),Z4108,Z7810,(R u16 Z788 16)⟩,⟨(R u93 Z1496 93),Z5064,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6028,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z282,Z3326,Z7148,Z282⟩,⟨(R u84 Z1037 84),Z4474,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u35 Z1773 35),Z5254,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u113 Z2516 113),Z6244,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z476,Z3585,Z7351,Z476⟩,⟨Z1196,(R Z4755 u72 72),Z1196,Z1196⟩,⟨(R u103 Z2023 103),(R (R Z5570 u62 62) u126 126),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2720 113),Z6474,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z574,Z3826,Z7613,Z574⟩,⟨Z1362,(R Z4872 u72 72),Z1362,Z1362⟩,⟨(R u35 Z2206 35),Z5757,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z2866,Z6704,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),(R u124 Z3098 124),Z6963,(R u35 (R u1 Z92 1) 35)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4170,Z7835,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z5108,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),Z6078,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z321,Z3395,Z7203,Z321⟩,⟨Z1107,Z4540,Z1107,Z1107⟩,⟨(R u35 Z1827 35),Z5303,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u113 Z2550 113),Z6292,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z501,Z3635,Z7490,Z501⟩,⟨(R Z1222 u20 20),(R Z4777 u72 72),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2049,Z5607,Z2049,Z2049⟩,⟨Z2783,Z6514,Z2783,Z2783⟩⟩,⟨⟨Z600,Z3880,Z7663,Z600⟩,⟨Z1410,Z4916,Z1410,Z1410⟩,⟨Z2244,(R (R Z5841 u62 62) u126 126),Z2244,Z2244⟩,⟨Z2883,Z6756,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3235,Z7029,(R Z162 u20 20)⟩,⟨(R Z958 u20 20),Z4314,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u93 Z1591 93),Z5144,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2452,Z6122,Z2452,Z2452⟩⟩,⟨⟨(R u16 Z358 16),Z3488,Z7243,(R u16 Z358 16)⟩,⟨Z1138,Z4604,Z1138,Z1138⟩,⟨(R (R Z1865 u98 98) u99 99),Z5444,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6396,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z534,Z3719,Z7521,Z534⟩,⟨Z1254,(R Z4815 u72 72),Z1254,Z1254⟩,⟨Z2073,Z5656,Z2073,Z2073⟩,⟨(R u103 Z2827 103),Z6620,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z3994 u72 72),Z7705,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1444 84),(R (R Z4977 u62 62) u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u124 Z2274 124),Z5958,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2946,Z6801,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3030 124),Z6862,(R u65 Z27 65)⟩,⟨(R Z774 u80 80),Z4054,Z7797,(R Z774 u80 80)⟩,⟨(R u93 Z1484 93),Z5017,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6004,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z232 65),(R u124 Z3307 124),Z7112,(R u65 Z232 65)⟩,⟨(R u84 Z1025 84),Z4408,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1657 u80 80),(R (R Z5192 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2499 49),Z6210,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3542,Z7324,(R u65 Z440 65)⟩,⟨Z1171,(R Z4737 u72 72),Z1171,Z1171⟩,⟨(R Z1971 u98 98),Z5526,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6448,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z562,Z3799,Z7571,Z562⟩,⟨Z1347,(R Z4852 u72 72),Z1347,Z1347⟩,⟨Z2175,(R (R Z5723 u62 62) u126 126),Z2175,Z2175⟩,⟨Z2853,Z6666,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R u124 Z3086 124),Z6901,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u16 Z792 16),Z4122,Z7819,(R u16 Z792 16)⟩,⟨Z1500,(R (R Z5071 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z6038,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z292,Z3339,Z7153,Z292⟩,⟨(R u84 Z1041 84),Z4496,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),Z5262,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,⟨(R u113 Z2521 113),Z6252,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z483,Z3591,Z7372,Z483⟩,⟨Z1200,(R Z4759 u72 72),Z1200,Z1200⟩,⟨(R u103 Z2027 103),(R (R Z5582 u62 62) u126 126),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2756 u62 62),Z6480,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u16 Z578 16),Z3843,Z7621,(R u16 Z578 16)⟩,⟨Z1375,(R Z4889 u72 72),Z1375,Z1375⟩,⟨Z2219,Z5774,Z2219,Z2219⟩,⟨Z2870,Z6719,Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u124 Z3103 124),Z6978,(R u1 Z102 1)⟩,⟨(R Z906 u20 20),Z4196,Z7848,(R Z906 u20 20)⟩,⟨(R u29 Z1557 29),Z5116,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2398 45),Z6086,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z340,Z3428,Z7209,Z340⟩,⟨Z1116,Z4553,Z1116,Z1116⟩,⟨(R u34 Z1831 34),(R (R Z5312 u62 62) u126 126),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2557 113),Z6356,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z506,Z3644,Z7501,Z506⟩,⟨(R Z1227 u20 20),(R (R (R Z4782 u62 62) u72 72) u126 126),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R Z2053 u39 39),Z5612,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2787,Z6525,Z2787,Z2787⟩⟩,⟨⟨Z607,Z3884,Z7668,Z607⟩,⟨Z1414,Z4927,Z1414,Z1414⟩,⟨Z2251,(R (R Z5855 u62 62) u126 126),Z2251,Z2251⟩,⟨Z2888,Z6766,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3255,Z7056,(R Z166 u20 20)⟩,⟨(R u84 Z968 84),Z4332,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u93 Z1595 93),Z5150,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2456,Z6148,Z2456,Z2456⟩⟩,⟨⟨(R u16 Z362 16),Z3495,Z7267,(R u16 Z362 16)⟩,⟨Z1143,(R (R Z4666 u62 62) u126 126),Z1143,Z1143⟩,⟨(R Z1869 u99 99),Z5459,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2612 113),Z6404,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z541,Z3729,Z7542,Z541⟩,⟨(R u93 Z1287 93),(R Z4822 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z5668,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2831,Z6630,Z2831,Z2831⟩⟩,⟨⟨Z696,(R Z4005 u72 72),Z7710,Z696⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z4989 u62 62) u126 126),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u124 Z2278 124),Z5966,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z2971 u62 62),Z6822,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z2988 124),Z6831,(R u1 Z9 1)⟩,⟨(R Z720 u80 80),(R Z4016 u72 72),Z7716,(R Z720 u80 80)⟩,⟨(R u84 Z1453 84),(R (R Z5000 u62 62) u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2283,Z5980,Z2283,Z2283⟩⟩,⟨⟨(R u84 Z181 84),Z3263,Z7083,(R u84 Z181 84)⟩,⟨Z980,Z4356,Z980,Z980⟩,⟨Z1624,Z5172,Z1624,Z1624⟩,⟨Z2473,Z6168,Z2473,Z2473⟩⟩,⟨⟨(R u16 Z367 16),Z3503,Z7282,(R u16 Z367 16)⟩,⟨Z1148,Z4696,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5471 u62 62) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2649 u60 60),Z6422,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z546,Z3758,Z7547,Z546⟩,⟨Z1307,(R Z4831 u72 72),Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z5694,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2841,Z6640,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3035 124),Z6867,(R u65 Z32 65)⟩,⟨(R u16 Z781 16),Z4080,Z7802,(R u16 Z781 16)⟩,⟨(R u93 Z1489 93),Z5047,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6014,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z261,Z3317,Z7120,Z261⟩,⟨(R u84 Z1030 84),Z4432,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u34 Z1725 34),Z5230,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u113 Z2509 113),Z6224,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z455,Z3564,Z7341,Z455⟩,⟨Z1184,(R Z4746 u72 72),Z1184,Z1184⟩,⟨(R Z1976 u98 98),Z5535,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2681,Z6462,Z2681,Z2681⟩⟩,⟨⟨Z567,Z3816,Z7581,Z567⟩,⟨Z1354,(R Z4859 u72 72),Z1354,Z1354⟩,⟨(R Z2186 u98 98),(R (R Z5741 u62 62) u126 126),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2859,Z6678,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z3091 124),Z6925,(R u65 Z67 65)⟩,⟨(R u16 Z797 16),Z4140,Z7824,(R u16 Z797 16)⟩,⟨(R u29 Z1506 29),Z5091,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z6054,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3357,Z7176,(R Z297 u72 72)⟩,⟨(R u93 Z1076 93),Z4516,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u35 (R u34 Z1820 34) 35),(R (R Z5275 u62 62) u126 126),(R u35 (R u34 Z1820 34) 35),(R u35 (R u34 Z1820 34) 35)⟩,⟨(R u49 Z2527 49),Z6272,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z491,Z3614,Z7380,Z491⟩,⟨Z1209,(R Z4767 u72 72),Z1209,Z1209⟩,⟨Z2042,(R (R Z5596 u62 62) u126 126),Z2042,Z2042⟩,⟨Z2770,Z6490,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z583 16),Z3855,Z7638,(R u16 Z583 16)⟩,⟨Z1395,(R (R (R Z4899 u62 62) u72 72) u126 126),Z1395,Z1395⟩,⟨(R Z2237 u99 99),(R (R Z5788 u62 62) u126 126),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2875,Z6729,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u109 (R u93 Z3150 93) 109),Z7010,(R u65 Z117 65)⟩,⟨(R u84 Z923 84),Z4228,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u29 Z1568 29),Z5131,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6096,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3456,Z7233,(R u103 Z345 103)⟩,⟨Z1127,Z4570,Z1127,Z1127⟩,⟨Z1836,Z5427,Z1836,Z1836⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6378,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨Z511,Z3665,Z7508,Z511⟩,⟨(R u84 Z1234 84),(R Z4802 u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u103 Z2059 103),Z5637,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2816 103),Z6604,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z616 u80 80),(R Z3976 u72 72),Z7676,(R Z616 u80 80)⟩,⟨(R (R Z1437 u20 20) u60 60),Z4955,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2266 u60 60),(R (R Z5871 u62 62) u126 126),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u113 Z2921 113),Z6774,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3012,Z6835,(R u65 Z20 65)⟩,⟨(R u16 Z729 16),(R Z4032 u72 72),Z7722,(R u16 Z729 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5008,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u124 Z2287 124),Z5986,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R Z189 u72 72),Z3274,Z7089,(R Z189 u72 72)⟩,⟨(R u84 Z1018 84),Z4378,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1639,Z5179,Z1639,Z1639⟩,⟨(R Z2483 u80 80),Z6182,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u16 Z371 16),Z3528,Z7308,(R u16 Z371 16)⟩,⟨Z1155,(R (R Z4714 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u34 Z1937 34),(R (R Z5497 u62 62) u126 126),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R (R Z2653 u20 20) u60 60),Z6430,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z551,Z3767,Z7551,Z551⟩,⟨Z1322,(R Z4839 u72 72),Z1322,Z1322⟩,⟨(R u34 Z2150 34),(R (R Z5707 u62 62) u126 126),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2846,Z6652,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3079 124),Z6873,(R u1 Z37 1)⟩,⟨(R u16 Z785 16),Z4096,Z7807,(R u16 Z785 16)⟩,⟨(R u93 Z1493 93),(R (R Z5056 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z6022,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z270,Z3323,Z7145,Z270⟩,⟨(R u84 Z1034 84),(R (R Z4462 u62 62) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z5245 u62 62) u126 126),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u113 Z2513 113),Z6238,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z471,Z3578,Z7347,Z471⟩,⟨Z1192,(R Z4751 u72 72),Z1192,Z1192⟩,⟨(R u103 Z2012 103),(R (R Z5549 u62 62) u126 126),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2708 113),Z6470,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3823,Z7607,(R u16 Z571 16)⟩,⟨Z1358,(R (R (R Z4866 u62 62) u72 72) u126 126),Z1358,Z1358⟩,⟨(R u35 Z2197 35),(R (R Z5748 u62 62) u126 126),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨Z2863,Z6688,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3095 124),Z6951,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4152,Z7829,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z5100 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2362 109),Z6070,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z308,Z3382,Z7182,Z308⟩,⟨Z1091,Z4534,Z1091,Z1091⟩,⟨(R u35 Z1824 35),(R (R Z5296 u62 62) u126 126),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u49 Z2531 49),Z6284,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z498,Z3620,Z7390,Z498⟩,⟨Z1216,(R Z4773 u72 72),Z1216,Z1216⟩,⟨Z2046,Z5602,Z2046,Z2046⟩,⟨Z2779,Z6508,Z2779,Z2779⟩⟩,⟨⟨Z594,Z3866,Z7660,Z594⟩,⟨Z1407,Z4908,Z1407,Z1407⟩,⟨(R Z2241 u99 99),(R (R Z5809 u62 62) u126 126),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2880,Z6748,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3232,Z7017,(R Z139 u99 99)⟩,⟨Z927,(R (R Z4246 u62 62) u126 126),Z927,Z927⟩,⟨(R u93 Z1582 93),Z5139,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6114,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u16 Z355 16),Z3464,Z7240,(R u16 Z355 16)⟩,⟨Z1135,(R (R Z4584 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1862,Z5436,Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z6386,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z519,Z3689,Z7514,Z519⟩,⟨Z1242,(R (R (R Z4811 u62 62) u72 72) u126 126),Z1242,Z1242⟩,⟨Z2067,(R (R Z5652 u62 62) u126 126),Z2067,Z2067⟩,⟨(R u103 Z2821 103),Z6612,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z3984 u72 72),Z7684,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u84 Z1441 84),(R (R Z4964 u62 62) u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u124 Z2271 124),Z5946,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u113 Z2934 113),Z6794,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3026 124),Z6857,(R u65 Z24 65)⟩,⟨(R Z771 u80 80),(R (R (R Z4044 u62 62) u72 72) u126 126),Z7729,(R Z771 u80 80)⟩,⟨(R u29 Z1474 29),Z5014,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),Z6001,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z221 65),(R u124 Z3297 124),Z7107,(R u65 Z221 65)⟩,⟨(R u84 Z1022 84),Z4386,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1654,Z5186,Z1654,Z1654⟩,⟨(R Z2487 u80 80),Z6192,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z406,Z3538,Z7318,Z406⟩,⟨Z1167,(R Z4733 u72 72),Z1167,Z1167⟩,⟨Z1964,(R (R Z5508 u62 62) u126 126),Z1964,Z1964⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6440,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z559,Z3794,Z7559,Z559⟩,⟨Z1341,(R (R (R Z4847 u62 62) u72 72) u126 126),Z1341,Z1341⟩,⟨(R u34 Z2156 34),Z5716,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2850,Z6660,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u124 Z3083 124),Z6877,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u16 Z789 16),(R (R Z4114 u62 62) u126 126),Z7811,(R u16 Z789 16)⟩,⟨(R u93 Z1497 93),Z5066,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6030,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z283,Z3328,Z7150,Z283⟩,⟨(R u84 Z1038 84),Z4476,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u35 Z1774 35),(R (R Z5256 u62 62) u126 126),(R u35 Z1774 35),(R u35 Z1774 35)⟩,⟨(R u113 Z2517 113),Z6246,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z478,Z3586,Z7352,Z478⟩,⟨Z1197,(R Z4756 u72 72),Z1197,Z1197⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R Z5575 u62 62) u126 126),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2731,Z6475,Z2731,Z2731⟩⟩,⟨⟨Z575,Z3827,Z7615,Z575⟩,⟨Z1368,(R (R (R Z4874 u62 62) u72 72) u126 126),Z1368,Z1368⟩,⟨(R u35 Z2209 35),(R (R Z5759 u62 62) u126 126),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z2867,Z6706,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z3100 124),Z6974,(R u1 Z99 1)⟩,⟨Z883,Z4172,Z7842,Z883⟩,⟨Z1553,Z5110,Z1553,Z1553⟩,⟨(R u45 Z2386 45),Z6080,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z322 u39 39),Z3417,Z7204,(R Z322 u39 39)⟩,⟨Z1108,(R (R Z4546 u62 62) u126 126),Z1108,Z1108⟩,⟨(R u35 Z1828 35),(R (R Z5305 u62 62) u126 126),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u113 Z2552 113),Z6350,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z502,Z3639,Z7493,Z502⟩,⟨(R Z1223 u20 20),(R Z4778 u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2050,Z5608,Z2050,Z2050⟩,⟨(R Z2784 u126 126),Z6516,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z601,Z3881,Z7665,Z601⟩,⟨Z1411,(R (R Z4919 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2246,(R (R Z5845 u62 62) u126 126),Z2246,Z2246⟩,⟨Z2885,Z6757,Z2885,Z2885⟩⟩⟩,⟨⟨⟨Z163,Z3237,Z7039,Z163⟩,⟨(R Z959 u20 20),Z4316,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1592 93),(R (R Z5146 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u16 Z2453 16),Z6125,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z359,Z3489,Z7246,Z359⟩,⟨Z1139,Z4608,Z1139,Z1139⟩,⟨(R (R Z1866 u98 98) u99 99),(R (R Z5452 u62 62) u126 126),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨(R u113 Z2602 113),Z6398,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z536,Z3722,Z7539,Z536⟩,⟨(R u29 Z1255 29),(R Z4816 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2082 u72 72),Z5657,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2828,Z6622,Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z3996 u72 72),Z7706,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1445,Z4979,Z1445,Z1445⟩,⟨Z2275,Z5960,Z2275,Z2275⟩,⟨(R (R Z2967 u60 60) u62 62),Z6811,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3031 124),Z6863,(R u65 Z28 65)⟩,⟨Z776,Z4056,Z7798,Z776⟩,⟨(R u93 Z1485 93),(R (R Z5019 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6006,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z233 65),(R u124 Z3308 124),Z7113,(R u65 Z233 65)⟩,⟨(R u84 Z1026 84),(R (R Z4414 u62 62) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1658 u80 80),Z5208,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6212,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3545,Z7325,(R u65 Z441 65)⟩,⟨Z1172,(R Z4738 u72 72),Z1172,Z1172⟩,⟨(R Z1972 u98 98),Z5527,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u124 Z2671 124),Z6449,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z563,Z3800,Z7572,Z563⟩,⟨Z1349,(R Z4854 u72 72),Z1349,Z1349⟩,⟨Z2178,Z5724,Z2178,Z2178⟩,⟨Z2855,Z6668,Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3087 124),Z6909,(R u65 Z62 65)⟩,⟨(R u16 Z793 16),Z4124,Z7820,(R u16 Z793 16)⟩,⟨(R u29 Z1501 29),Z5072,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z6046,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z293,Z3351,Z7156,Z293⟩,⟨Z1042,Z4498,Z1042,Z1042⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5263,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u49 Z2523 49),Z6262,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z485,Z3594,Z7375,Z485⟩,⟨Z1201,(R Z4761 u72 72),Z1201,Z1201⟩,⟨(R u103 (R Z2028 u99 99) 103),(R (R Z5586 u62 62) u126 126),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2757,Z6482,Z2757,Z2757⟩⟩,⟨⟨Z579,Z3847,Z7625,Z579⟩,⟨Z1380,(R Z4890 u72 72),Z1380,Z1380⟩,⟨Z2222,(R (R Z5777 u62 62) u126 126),Z2222,Z2222⟩,⟨Z2871,Z6720,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),(R u124 Z3104 124),Z6981,(R u35 (R u1 Z103 1) 35)⟩,⟨(R Z907 u20 20),Z4200,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1564 29),Z5117,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z6088,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3430,Z7215,(R u103 Z341 103)⟩,⟨Z1117,Z4554,Z1117,Z1117⟩,⟨(R u34 Z1832 34),Z5420,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R Z2574 u98 98),Z6358,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z507,Z3645,Z7504,Z507⟩,⟨(R u84 Z1228 84),(R Z4783 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2055 u39 39),(R (R Z5615 u62 62) u126 126),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2796,Z6526,Z2796,Z2796⟩⟩,⟨⟨Z611,Z3885,Z7669,Z611⟩,⟨Z1416,Z4932,Z1416,Z1416⟩,⟨Z2253,(R (R Z5858 u62 62) u126 126),Z2253,Z2253⟩,⟨Z2890,Z6768,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3258,Z7057,(R Z167 u20 20)⟩,⟨(R u84 Z969 84),Z4334,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1604,(R (R Z5155 u62 62) u126 126),Z1604,Z1604⟩,⟨Z2466,Z6150,Z2466,Z2466⟩⟩,⟨⟨Z363,Z3496,Z7269,Z363⟩,⟨Z1144,(R (R Z4668 u62 62) u126 126),Z1144,Z1144⟩,⟨(R Z1870 u98 98),Z5460,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2614 113),Z6406,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z542,Z3730,Z7543,Z542⟩,⟨(R u93 Z1292 93),(R (R (R Z4824 u62 62) u72 72) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),(R (R Z5670 u62 62) u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2832 103),Z6632,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z714,(R Z4006 u72 72),Z7711,Z714⟩,⟨(R u124 Z1449 124),Z4991,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2279,Z5968,Z2279,Z2279⟩,⟨(R u124 Z2975 124),Z6823,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z2997 u126 126),Z6832,(R u1 Z12 1)⟩,⟨(R Z721 u80 80),(R Z4024 u72 72),Z7717,(R Z721 u80 80)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5002,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u124 Z2284 124),Z5982,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z182,Z3264,Z7084,Z182⟩,⟨Z988,(R (R Z4362 u62 62) u126 126),Z988,Z988⟩,⟨(R u16 Z1625 16),Z5174,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2475,Z6170,Z2475,Z2475⟩⟩,⟨⟨(R u16 Z368 16),Z3505,Z7285,(R u16 Z368 16)⟩,⟨Z1149,(R (R Z4702 u62 62) u126 126),Z1149,Z1149⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5474,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6424,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z547,Z3762,Z7548,Z547⟩,⟨Z1309,(R Z4833 u72 72),Z1309,Z1309⟩,⟨Z2133,(R (R Z5696 u62 62) u126 126),Z2133,Z2133⟩,⟨Z2842,Z6644,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3037,Z6868,(R u65 Z34 65)⟩,⟨(R u16 Z782 16),Z4084,Z7803,(R u16 Z782 16)⟩,⟨(R u93 Z1490 93),(R (R Z5049 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z6016,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z262,Z3318,Z7121,Z262⟩,⟨(R u84 Z1031 84),Z4444,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u34 Z1727 34),(R (R Z5233 u62 62) u126 126),(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u113 Z2510 113),Z6228,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z459,Z3572,Z7342,Z459⟩,⟨Z1187,(R Z4747 u72 72),Z1187,Z1187⟩,⟨(R u103 Z2006 103),Z5537,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u49 Z2682 49),Z6464,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z568,Z3818,Z7587,Z568⟩,⟨Z1355,(R Z4862 u72 72),Z1355,Z1355⟩,⟨(R Z2187 u98 98),Z5742,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2860,Z6680,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3092 124),Z6927,(R u65 Z69 65)⟩,⟨(R u16 Z798 16),Z4142,Z7825,(R u16 Z798 16)⟩,⟨(R u29 Z1508 29),Z5092,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),Z6056,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z298,Z3359,Z7177,Z298⟩,⟨(R u93 Z1077 93),Z4520,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u35 (R u34 Z1821 34) 35),Z5280,(R u35 (R u34 Z1821 34) 35),(R u35 (R u34 Z1821 34) 35)⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6274,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨Z492,Z3615,Z7382,Z492⟩,⟨Z1210,(R Z4769 u72 72),Z1210,Z1210⟩,⟨Z2043,Z5598,Z2043,Z2043⟩,⟨Z2772,Z6492,Z2772,Z2772⟩⟩,⟨⟨(R u16 Z584 16),Z3856,Z7640,(R u16 Z584 16)⟩,⟨Z1396,(R (R (R Z4903 u62 62) u72 72) u126 126),Z1396,Z1396⟩,⟨Z2238,(R (R Z5800 u62 62) u126 126),Z2238,Z2238⟩,⟨Z2876,Z6740,Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u109 (R u93 Z3151 93) 109),Z7011,(R u65 Z125 65)⟩,⟨(R u84 Z924 84),Z4234,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u29 Z1569 29),(R (R Z5136 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),Z6098,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3460,Z7235,(R u103 Z346 103)⟩,⟨Z1132,Z4573,Z1132,Z1132⟩,⟨Z1837,(R (R Z5429 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z6380,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z512,Z3670,Z7509,Z512⟩,⟨Z1236,(R Z4803 u72 72),Z1236,Z1236⟩,⟨(R u103 Z2061 103),(R (R Z5641 u62 62) u126 126),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2817,Z6606,Z2817,Z2817⟩⟩,⟨⟨(R Z617 u80 80),(R Z3978 u72 72),Z7679,(R Z617 u80 80)⟩,⟨(R (R Z1438 u20 20) u60 60),Z4957,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2267 u60 60),Z5930,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u113 Z2927 113),Z6775,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3017,Z6837,(R u65 Z21 65)⟩,⟨(R u16 Z731 16),(R Z4034 u72 72),Z7724,(R u16 Z731 16)⟩,⟨(R u124 Z1458 124),(R (R Z5010 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2288 124),Z5988,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z194,Z3284,Z7093,Z194⟩,⟨(R u84 Z1019 84),Z4380,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1641,(R (R Z5181 u62 62) u126 126),Z1641,Z1641⟩,⟨(R Z2484 u80 80),Z6184,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z372,Z3531,Z7312,Z372⟩,⟨Z1158,(R (R Z4716 u62 62) u126 126),Z1158,Z1158⟩,⟨(R u34 Z1943 34),Z5499,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6432,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z555,Z3769,Z7553,Z555⟩,⟨Z1323,(R Z4840 u72 72),Z1323,Z1323⟩,⟨(R u34 Z2151 34),Z5711,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2847,Z6654,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3080 124),Z6874,(R u1 Z38 1)⟩,⟨(R u16 Z786 16),Z4102,Z7808,(R u16 Z786 16)⟩,⟨(R u93 Z1494 93),Z5059,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),Z6024,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z272,Z3324,Z7146,Z272⟩,⟨(R u84 Z1035 84),Z4468,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5247,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u113 Z2514 113),Z6240,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z472,Z3581,Z7348,Z472⟩,⟨Z1193,(R Z4753 u72 72),Z1193,Z1193⟩,⟨(R u103 Z2013 103),(R (R Z5557 u62 62) u126 126),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2713 113),Z6472,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z572 16),Z3824,Z7611,(R u16 Z572 16)⟩,⟨Z1359,(R Z4867 u72 72),Z1359,Z1359⟩,⟨(R u35 Z2198 35),Z5749,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z2864,Z6698,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3096 124),Z6952,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4156,Z7830,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1531 93),Z5103,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),Z6074,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z314,Z3385,Z7187,Z314⟩,⟨Z1095,Z4536,Z1095,Z1095⟩,⟨(R u35 Z1825 35),Z5299,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6286,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨Z499,Z3632,Z7395,Z499⟩,⟨Z1217,(R Z4774 u72 72),Z1217,Z1217⟩,⟨Z2047,Z5604,Z2047,Z2047⟩,⟨(R Z2781 u126 126),Z6510,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z595,Z3868,Z7661,Z595⟩,⟨Z1408,Z4910,Z1408,Z1408⟩,⟨Z2242,(R (R Z5812 u62 62) u126 126),Z2242,Z2242⟩,⟨Z2881,Z6752,Z2881,Z2881⟩⟩⟩,⟨⟨⟨Z141,Z3233,Z7020,Z141⟩,⟨Z934,(R (R Z4248 u62 62) u126 126),Z934,Z934⟩,⟨(R u93 Z1583 93),Z5141,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),Z6118,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z356,Z3465,Z7241,Z356⟩,⟨Z1136,Z4588,Z1136,Z1136⟩,⟨Z1863,(R (R Z5441 u62 62) u126 126),Z1863,Z1863⟩,⟨(R u49 (R u35 Z2589 35) 49),Z6388,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z522,Z3690,Z7515,Z522⟩,⟨(R u84 Z1245 84),(R Z4813 u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2068,Z5653,Z2068,Z2068⟩,⟨Z2822,Z6616,Z2822,Z2822⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z3990 u72 72),Z7686,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1442,Z4968,Z1442,Z1442⟩,⟨Z2272,Z5954,Z2272,Z2272⟩,⟨(R u113 Z2939 113),Z6798,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3028 124),Z6858,(R u65 Z25 65)⟩,⟨(R Z772 u80 80),(R Z4048 u72 72),Z7731,(R Z772 u80 80)⟩,⟨(R u29 Z1477 29),Z5015,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2305 45),Z6002,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3299,Z7110,(R u65 Z226 65)⟩,⟨(R u84 Z1023 84),Z4388,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1655 u80 80),(R (R Z5188 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),Z6202,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3539,Z7319,(R u1 Z408 1)⟩,⟨Z1169,(R Z4734 u72 72),Z1169,Z1169⟩,⟨Z1965,Z5514,Z1965,Z1965⟩,⟨(R u124 Z2665 124),Z6442,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z560,Z3795,Z7567,Z560⟩,⟨Z1343,(R Z4849 u72 72),Z1343,Z1343⟩,⟨Z2166,Z5718,Z2166,Z2166⟩,⟨Z2851,Z6662,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3084 124),Z6880,(R u1 Z43 1)⟩,⟨(R u16 Z790 16),(R (R Z4116 u62 62) u126 126),Z7817,(R u16 Z790 16)⟩,⟨(R u93 Z1498 93),Z5068,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6034,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z290,Z3333,Z7151,Z290⟩,⟨(R u84 Z1039 84),Z4492,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u39 39),Z5259,(R (R u35 (R Z1786 u33 33) 35) u39 39),(R (R u35 (R Z1786 u33 33) 35) u39 39)⟩,⟨(R u113 Z2518 113),Z6248,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z480,Z3587,Z7370,Z480⟩,⟨Z1198,(R Z4757 u72 72),Z1198,Z1198⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5577,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2734,Z6476,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z576 16),Z3829,Z7616,(R u16 Z576 16)⟩,⟨Z1369,(R Z4885 u72 72),Z1369,Z1369⟩,⟨Z2212,Z5770,Z2212,Z2212⟩,⟨Z2868,Z6708,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3101 124),Z6975,(R u1 Z100 1)⟩,⟨Z901,(R (R Z4182 u62 62) u126 126),Z7844,Z901⟩,⟨(R u29 Z1554 29),Z5111,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2394 45),Z6082,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z323 u39 39),Z3422,Z7207,(R Z323 u39 39)⟩,⟨Z1111,(R (R Z4548 u62 62) u126 126),Z1111,Z1111⟩,⟨(R u34 Z1829 34),Z5306,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2553 113),Z6352,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z503,Z3641,Z7494,Z503⟩,⟨(R Z1224 u20 20),(R Z4779 u72 72),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2051 u39 39),Z5610,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2785 u126 126),Z6520,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z605,Z3882,Z7666,Z605⟩,⟨Z1412,Z4922,Z1412,Z1412⟩,⟨Z2247,(R (R Z5848 u62 62) u126 126),Z2247,Z2247⟩,⟨Z2886,Z6758,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3242,Z7048,(R Z164 u20 20)⟩,⟨(R Z960 u20 20),Z4326,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1593 93),Z5147,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u16 Z2454 16),Z6138,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z360,Z3491,Z7247,Z360⟩,⟨Z1140,(R (R Z4616 u62 62) u126 126),Z1140,Z1140⟩,⟨(R (R Z1867 u98 98) u99 99),Z5454,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R u113 Z2603 113),Z6400,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z537,Z3725,Z7540,Z537⟩,⟨(R u93 Z1281 93),(R Z4819 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,(R (R Z5661 u62 62) u126 126),Z2083,Z2083⟩,⟨(R u103 Z2829 103),Z6624,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z671,(R Z3998 u72 72),Z7707,Z671⟩,⟨(R u124 Z1446 124),Z4980,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2276 124),Z5962,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z2968 u60 60) u62 62),Z6813,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u124 Z3032 124),Z6864,(R u65 Z29 65)⟩,⟨(R u16 Z778 16),Z4064,Z7799,(R u16 Z778 16)⟩,⟨(R u93 Z1486 93),(R (R Z5027 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6008,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z244,(R u124 Z3309 124),Z7114,Z244⟩,⟨(R u84 Z1027 84),Z4422,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5218,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6214,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3546,Z7332,(R u65 Z446 65)⟩,⟨Z1173,(R Z4739 u72 72),Z1173,Z1173⟩,⟨(R Z1973 u98 98),Z5528,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6450,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z564,Z3810,Z7573,Z564⟩,⟨Z1350,(R Z4855 u72 72),Z1350,Z1350⟩,⟨(R Z2183 u98 98),Z5733,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2856,Z6672,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3088 124),Z6910,(R u65 Z63 65)⟩,⟨(R u16 Z794 16),Z4132,Z7821,(R u16 Z794 16)⟩,⟨(R u29 Z1502 29),Z5088,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),Z6048,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3352,Z7157,(R Z294 u72 72)⟩,⟨(R u29 Z1044 29),(R (R Z4506 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),Z5264,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,⟨(R u49 Z2524 49),Z6266,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z486,Z3595,Z7376,Z486⟩,⟨Z1203,(R Z4763 u72 72),Z1203,Z1203⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5587,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R Z2759 u62 62),Z6484,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z580,Z3848,Z7635,Z580⟩,⟨Z1383,(R (R (R Z4892 u62 62) u72 72) u126 126),Z1383,Z1383⟩,⟨Z2225,(R (R Z5781 u62 62) u126 126),Z2225,Z2225⟩,⟨Z2872,Z6723,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3105,Z6984,(R u35 (R u1 Z104 1) 35)⟩,⟨(R u84 Z920 84),Z4210,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1565 29),Z5118,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6090,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3451,Z7227,(R u103 Z342 103)⟩,⟨Z1119,Z4556,Z1119,Z1119⟩,⟨(R u34 Z1833 34),Z5422,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2575,Z6360,Z2575,Z2575⟩⟩,⟨⟨Z508,Z3647,Z7505,Z508⟩,⟨Z1229,(R Z4799 u72 72),Z1229,Z1229⟩,⟨Z2056,Z5618,Z2056,Z2056⟩,⟨Z2802,Z6528,Z2802,Z2802⟩⟩,⟨⟨(R Z612 u80 80),Z3886,Z7670,(R Z612 u80 80)⟩,⟨Z1419,Z4933,Z1419,Z1419⟩,⟨Z2255,(R (R Z5862 u62 62) u126 126),Z2255,Z2255⟩,⟨Z2891,Z6771,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3259,Z7061,(R u84 Z175 84)⟩,⟨(R u84 Z970 84),Z4336,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1606,Z5160,Z1606,Z1606⟩,⟨Z2467,Z6152,Z2467,Z2467⟩⟩,⟨⟨(R u16 Z364 16),Z3498,Z7272,(R u16 Z364 16)⟩,⟨Z1145,(R (R Z4686 u62 62) u126 126),Z1145,Z1145⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z5462 u62 62) u126 126),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u113 Z2616 113),Z6408,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z543,Z3732,Z7544,Z543⟩,⟨(R u93 Z1293 93),(R Z4827 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z5675,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2833 103),Z6634,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z715,(R Z4008 u72 72),Z7712,Z715⟩,⟨(R u84 Z1450 84),Z4992,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u124 Z2280 124),Z5974,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z2976 124),Z6824,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38987 ok38987)
