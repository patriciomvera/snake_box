import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s28309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9408965512754617893054) (lf 130854232637496) (lf 57349)) (node (lf 1843345) (lf 864790095440904244) (lf 1843345) (lf 1843345)) (node (lf 1564861) (lf 116559775957036) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 1007704) (lf 2056395) (lf 2056395))) (node (node (lf 1188989884648439812) (lf 3211559) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 128104447385737) (lf 14362001443) (lf 128104447385737) (lf 128104447385737)) (node (lf 680003) (lf 112162400469046) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 90169349013516) (lf 1990819) (lf 1990819))) (node (node (lf 9731956871) (lf 3309923) (lf 9731956871) (lf 9731956871)) (node (lf 97318524477583) (lf 774711505353801756) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 136354475212896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9224444023324234301610) (lf 96766955749396) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12147925125) (lf 864776894858919964) (lf 12147925125) (lf 12147925125)) (node (lf 31339772796967) (lf 139648580960286) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 1071941933398343700) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672215) (lf 114360215797796) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 1597575) (lf 3227907) (lf 134153572876356) (lf 1597575)) (node (lf 10773348927598900822020) (lf 1116992771199623222) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362575925) (lf 8264961095818015064110) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 138005084799064) (lf 15101304989) (lf 15101304989))) (node (node (lf 5033287691) (lf 3359031) (lf 5033287691) (lf 5033287691)) (node (lf 15772000427) (lf 16643981379) (lf 15772000427) (lf 15772000427)) (node (lf 125907571875973) (lf 9371864829330008408128) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 882782498684698636) (lf 16443613413) (lf 16443613413))) (node (node (lf 44533509398541) (lf 3162487) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622097) (lf 7084360458003596869660) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707800064226900869260) (lf 10402988040) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1648378493627318318) (lf 9932832788) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14429708439) (lf 819744752982736926) (lf 14429708439) (lf 14429708439)) (node (lf 135802102669479) (lf 12215189558) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 792724804284579878) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 7674728331454972461094) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 15838576728) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 13087801408) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 864795044384964764) (lf 963865986091106350) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 14967038111) (lf 91268592222216) (lf 14967038111) (lf 14967038111))) (node (node (lf 81000834017453136196747268) (lf 3195205) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 97318390292621) (lf 783718703803252752) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333810761) (lf 9372062987713613070400) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 6493929531958414721038) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316510998665) (lf 702640711203520528) (lf 97316510998665) (lf 97316510998665)) (node (lf 864788446912544912) (lf 112160655638556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 44535388905489) (lf 792710508485935116) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 96767089967126) (lf 2007157) (lf 2007157))) (node (node (lf 237595) (lf 123156577935456) (lf 237595) (lf 237595)) (node (lf 66524279136309) (lf 16644374648) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 1044931880975925296) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 8707691961886615994416) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 9003074071839315427408) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 13690830915) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819292335) (lf 7822320306140008218676) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 129751499767816) (lf 942183) (lf 942183))) (node (node (lf 7527046286980976582794) (lf 3424599) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 864770301614358544) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679563) (lf 139651667968076) (lf 1679563) (lf 1679563)) (node (lf 136904835899561) (lf 114358739402766) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161436819) (lf 9663963152) (lf 14161436819) (lf 14161436819)) (node (lf 64325255864357) (lf 95668115193886) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 10403037198) (lf 5839167571) (lf 5839167571)) (node (lf 1117027414004367540) (lf 129752439291926) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 1302559) (lf 94568939749420) (lf 1302559) (lf 1302559)) (node (lf 106115288703145) (lf 7527136367765052981292) (lf 106115288703145) (lf 106115288703145)) (node (lf 1007711) (lf 13154345028) (lf 1007711) (lf 1007711)) (node (lf 1007731) (lf 8560226095687728234544) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 155655) (lf 8523817057) (lf 8560226100085774745656) (lf 155655)) (node (lf 303139) (lf 1116991671687995444) (lf 303139) (lf 303139)) (node (lf 2056381) (lf 123156845821996) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 15838961772) (lf 6510321749) (lf 6510321749))) (node (node (lf 11342520455) (lf 3326247) (lf 11342520455) (lf 11342520455)) (node (lf 128105521160329) (lf 1117010368419266646) (lf 128105521160329) (lf 128105521160329)) (node (lf 1613893) (lf 123157516910646) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 6789194529629104635916) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671480967) (lf 3260777) (lf 10671480967) (lf 10671480967)) (node (lf 96218744414351) (lf 11275567132) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 1144037459111149664) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944845590572) (lf 9002803822876323872788) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822230220957683957892) (lf 963856087936163868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772698647) (lf 783720904437121068) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319253) (lf 1130538756467507222) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775308983) (lf 130852890460196) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1335443) (lf 3326211) (lf 8707800059272789360708) (lf 1335443)) (node (lf 99517145063557) (lf 1144014371850010678) (lf 99517145063557) (lf 99517145063557)) (node (lf 4094074925) (lf 9371765740242601426990) (lf 4094074925) (lf 4094074925)) (node (lf 1008927826794610844) (lf 1130538761970434152) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 11476787339) (lf 3277113) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 1597564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670172896167502018) (lf 954868682440998976) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 127552744914956) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035389090457605750796) (lf 3187075) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1369129474381414416) (lf 100066027552796) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16040730827) (lf 137997836812296) (lf 16040730827) (lf 16040730827)) (node (lf 17114718439) (lf 135249863294996) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782210711) (lf 10940039198) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418967) (lf 918844286421270600) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 936839992360697894) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393785) (lf 127554489745446) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 11074084997) (lf 3375377) (lf 129757942218856) (lf 11074084997)) (node (lf 100617059377319) (lf 1144019869408149568) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592287) (lf 9371954891426951331886) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 792708307113869320) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835723) (lf 3342661) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511117) (lf 11275468816) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035269) (lf 123158724870216) (lf 128107132035269) (lf 128107132035269)) (node (lf 1108016365787996326) (lf 6494001589552452780046) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 114910844559501) (lf 878296495001272336) (lf 114910844559501) (lf 114910844559501)) (node (lf 3691421747) (lf 954848891231698972) (lf 3691421747) (lf 3691421747)) (node (lf 1513262256791027728) (lf 16845471756) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 68727329169461) (lf 8707655918795945803798) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302683) (lf 11275624572) (lf 1302683) (lf 1302683)) (node (lf 11511308769138242404404) (lf 1144050656069271672) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 66526426865737) (lf 1130538758212337712) (lf 66526426865737) (lf 66526426865737)) (node (lf 66527500640313) (lf 7674728336952530599984) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 112163273277516) (lf 128104447402149) (lf 128104447402149)) (node (lf 17114325167) (lf 123157382692916) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 936823495189987336) (lf 1925349) (lf 1925349))) (node (node (lf 17043571204107) (lf 3277145) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026184060967) (lf 109960827043856) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663115) (lf 1008922873085821012) (lf 1663115) (lf 1663115)) (node (lf 1117020816129425576) (lf 130851414065166) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 46731190509587) (lf 1116971880478695440) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573477) (lf 7527136360068471586846) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 1044920335231418382) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 1107967979624792086) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 819750794189783086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 136901614280873) (lf 9371810775139363586092) (lf 136901614280873) (lf 136901614280873)) (node (lf 1827037) (lf 107760394633284) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 1098975073886994480) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1106053) (lf 8389599297) (lf 1098979471933505592) (lf 1106053)) (node (lf 1400995) (lf 864791188510081078) (lf 1400995) (lf 1400995)) (node (lf 2056383) (lf 11543740460) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 16375832692) (lf 6241820749) (lf 6241820749))) (node (node (lf 11342520453) (lf 3359023) (lf 11342520453) (lf 11342520453)) (node (lf 8560118005452542083208) (lf 15033720928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 46734412128261) (lf 139650191573046) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 9002803818478277361676) (lf 7315693605) (lf 7315693605))) (node (node (lf 1187857) (lf 3244397) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 7527046286976412385308) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 698134917183275016) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307833233612) (lf 828743701202665492) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 47830836371463) (lf 10469531676) (lf 47830836371463) (lf 47830836371463)) (node (lf 65424633159703) (lf 954857690277511212) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 11006148635) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323383) (lf 1098968476817227812) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 872488965) (lf 3514795) (lf 1098986069003272260) (lf 872488965)) (node (lf 125905692565637) (lf 900827140743299136) (lf 125905692565637) (lf 125905692565637)) (node (lf 8389107757) (lf 864786794288775214) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 7231754255613330292744) (lf 6510338079) (lf 6510338079))) (node (node (lf 15944059559947) (lf 3506491) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416805) (lf 136347764326467) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670172895966150788) (lf 963875881695756352) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 8560226075896518934540) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731956877) (lf 3416479) (lf 9731956877) (lf 9731956877)) (node (lf 106114751783081) (lf 9150449837458353291292) (lf 106114751783081) (lf 106114751783081)) (node (lf 130856783577290) (lf 1130538755527983112) (lf 130856783577290) (lf 130856783577290)) (node (lf 1144045712696983726) (lf 9003074038853966594068) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1237129) (lf 86869740642334) (lf 1237129) (lf 1237129)) (node (lf 135801968320663) (lf 1144024267790205000) (lf 135801968320663) (lf 135801968320663)) (node (lf 122060220809366) (lf 1130538757541249062) (lf 122060220809366) (lf 122060220809366)) (node (lf 66528440295513) (lf 135251071254566) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 13221601413) (lf 3195157) (lf 134156257230956) (lf 13221601413)) (node (lf 127005875314855) (lf 963880282359513160) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523341879) (lf 1116988373421981742) (lf 8523341879) (lf 8523341879)) (node (lf 15101321425) (lf 828737104132898824) (lf 15101321425) (lf 15101321425))) (node (node (lf 112711552868493) (lf 3244369) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812884133) (lf 7379481334988652527632) (lf 130304812884133) (lf 130304812884133)) (node (lf 127557309112516) (lf 1117002667073142856) (lf 127557309112516) (lf 127557309112516)) (node (lf 1621353597059760200) (lf 101164599672846) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14027202705) (lf 900809545336029200) (lf 14027202705) (lf 14027202705)) (node (lf 16308936883) (lf 1008892086760243228) (lf 16308936883) (lf 16308936883)) (node (lf 14027432081) (lf 1044920335097200652) (lf 14027432081) (lf 14027432081)) (node (lf 112434676557187076642734132) (lf 7674674279463350894614) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10478020865789331144716) (lf 878297596391964716) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101717107974313) (lf 7527082324569524437036) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691900403601495457864) (lf 16845832248) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905641238713) (lf 114361021104176) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 11208351879) (lf 11208351879)) (node (lf 101716168335497) (lf 14228414548) (lf 101716168335497) (lf 101716168335497)) (node (lf 11806208975238779568176) (lf 12080611380) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 1062924286098604040) (lf 1925351) (lf 1925351))) (node (node (lf 25840603766799) (lf 3473755) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 117657408552976) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162635) (lf 1117009264142909524) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117020815994978472) (lf 1044913185855569934) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10182981046450943836164) (lf 1143993478645571600) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134702322458773) (lf 112160789856286) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 738675560972320788) (lf 1744981) (lf 1744981)) (node (lf 69826975260727) (lf 96768029491236) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1302673) (lf 1008901984982138926) (lf 1302673) (lf 1302673)) (node (lf 16711688377) (lf 9371846803936382615596) (lf 16711688377) (lf 16711688377)) (node (lf 1810587) (lf 1071964473856475204) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 7674728341350577111096) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 13154058308) (lf 1597573)) (node (lf 55528894341157) (lf 1008913531129298998) (lf 55528894341157) (lf 55528894341157)) (node (lf 1400987) (lf 98967723868206) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 127553751547992) (lf 6241755165) (lf 6241755165))) (node (node (lf 13490266249) (lf 3178801) (lf 13490266249) (lf 13490266249)) (node (lf 3154485291) (lf 1117015865977405536) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 9150485886046581620800) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 8560117989505461846028) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175854089) (lf 3285391) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959783715618958) (lf 8264925057125391384604) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 738675560167014408) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 7674728321559367811092) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546515) (lf 92369916772382) (lf 10671546515) (lf 10671546515)) (node (lf 93696104703966975552176150) (lf 900818892795478068) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 90170356072484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372063017957968232630) (lf 8707655927592038826022) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1409392645) (lf 3260681) (lf 129756331606096) (lf 1409392645)) (node (lf 8412526037914533249156) (lf 1008913531800387648) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559197) (lf 112161863598126) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 82472499068936) (lf 1843423) (lf 1843423))) (node (node (lf 42334217707533) (lf 3440961) (lf 42334217707533) (lf 42334217707533)) (node (lf 90671650296583557193433100) (lf 85771570872336) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120437257) (lf 136352327729216) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1062926485121859596) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697059465) (lf 3383707) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751766673) (lf 109961632350236) (lf 106114751766673) (lf 106114751766673)) (node (lf 130856783577230) (lf 738675560435449868) (lf 130856783577230) (lf 130856783577230)) (node (lf 16577880275) (lf 6494001593950499291158) (lf 16577880275) (lf 16577880275))) (node (node (lf 1515669) (lf 95668787241006) (lf 1515669) (lf 1515669)) (node (lf 9076626847213796245654) (lf 1117009267095699540) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 16845766704) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131097) (lf 101166881374256) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 7231862348606289805445) (lf 3326231) (lf 1062963868517204048) (lf 7231862348606289805445)) (node (lf 6715398561535624495238) (lf 109964250021960) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575607) (lf 8265006135112823734324) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 882780299661443080) (lf 876645) (lf 876645))) (node (node (lf 112711552966797) (lf 3424597) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 7379517363785671557136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 127557309112456) (lf 123158993305676) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835915977) (lf 9002839848374808018958) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10134659219) (lf 963849490866397200) (lf 10134659219) (lf 10134659219)) (node (lf 8929043885775664726162) (lf 139648446742556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556937) (lf 738675560569667598) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641205941) (lf 8707745990788493377558) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537312397) (lf 918841537910636588) (lf 10537312397) (lf 10537312397)) (node (lf 12953526455) (lf 7379517379178834346028) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 1130533261190987832) (lf 761931) (lf 761931)) (node (lf 136905708339384) (lf 130853695766576) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 40133315338247) (lf 3260709) (lf 40133315338247) (lf 40133315338247)) (node (lf 97318121808009) (lf 116556554731587) (lf 97318121808009) (lf 97318121808009)) (node (lf 12953559217) (lf 105565330604086) (lf 12953559217) (lf 12953559217)) (node (lf 1990891) (lf 8707529812508821061644) (lf 1990891) (lf 1990891))) (node (node (lf 9961448974183116652550) (lf 3408225) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510375) (lf 139647641436176) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535388872717) (lf 136353804124246) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 8707601874500905631764) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295408787) (lf 783712101566103580) (lf 14295408787) (lf 14295408787)) (node (lf 9002839869819446395028) (lf 1008893186271871006) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51132995510293) (lf 10403086356) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204444672243) (lf 101166076067876) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1581213) (lf 95665833664558) (lf 1581213) (lf 1581213)) (node (lf 1007677) (lf 9150503889449974857772) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 1130538759554515012) (lf 1826971) (lf 1826971)) (node (lf 1148555360443678942) (lf 114361557975096) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 155653) (lf 8523849849) (lf 134152767569976) (lf 155653)) (node (lf 1843393) (lf 900827139937992756) (lf 1843393) (lf 1843393)) (node (lf 1548467) (lf 954857687324721196) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 2056280) (lf 1663131) (lf 1663131))) (node (node (lf 1188989885118226438) (lf 3227943) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 101716705222793) (lf 14362632278) (lf 101716705222793) (lf 101716705222793)) (node (lf 1614019) (lf 116560447045686) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 8707601870102859120652) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745239183) (lf 3178857) (lf 11745239183) (lf 11745239183)) (node (lf 131403519221927) (lf 900812294920405020) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344237589254090412032012) (lf 15033401440) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941613) (lf 7674638249566820237332) (lf 1941613) (lf 1941613))) (node (node (lf 14295408773) (lf 900827138327379996) (lf 14295408773) (lf 14295408773)) (node (lf 31339772796951) (lf 1116979577328959518) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974726246480931749908) (lf 1098963531162615828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204444672183) (lf 11006574628) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 1204363) (lf 3260675) (lf 135253084520516) (lf 1204363)) (node (lf 99517413531813) (lf 1116999922186387510) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575917) (lf 100067235512366) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 138005219033176) (lf 14832804045) (lf 14832804045))) (node (node (lf 9597722763) (lf 3424567) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 16644595832) (lf 11745452171) (lf 11745452171)) (node (lf 125908377247941) (lf 8265096213702441074752) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 8560172032700990390284) (lf 15906676933) (lf 15906676933))) (node (node (lf 44533509398537) (lf 3252619) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416605713) (lf 98966515908636) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132620) (lf 16845438984) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718443) (lf 127553281785876) (lf 17114718443) (lf 17114718443))) (node (node (lf 12282159239) (lf 864780749256523806) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669463) (lf 1116992774421282870) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254295) (lf 882796796832153638) (lf 65426915254295) (lf 65426915254295)) (node (lf 8121147509) (lf 8707745999584586399782) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 4630814725) (lf 3162383) (lf 15972810840) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 1116998271643877440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1564735) (lf 123156980039726) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 8560036922513145774088) (lf 2089183) (lf 2089183))) (node (node (lf 95117487743115) (lf 3227973) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915728511141) (lf 864783497096069136) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933703852041) (lf 7822338331533634011208) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577847527) (lf 82472901722126) (lf 16577847527) (lf 16577847527))) (node (node (lf 114908697043081) (lf 734173610343907344) (lf 114908697043081) (lf 114908697043081)) (node (lf 864788446912512144) (lf 9150503880653881835548) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 53331750395921) (lf 828747552983023628) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727597867093) (lf 7674638250666331865110) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 253979) (lf 1376419) (lf 253979) (lf 253979)) (node (lf 66524816023607) (lf 1376380) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882121) (lf 1130531061630828592) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121032793) (lf 9002839867066505691184) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1543626759) (lf 3490077) (lf 1099005860212703320) (lf 1543626759)) (node (lf 97318121824421) (lf 13691805772) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819292319) (lf 7822338320538517733428) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 130851011411976) (lf 843843) (lf 843843))) (node (node (lf 7527046286980775231620) (lf 3539287) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 7822320286348798918672) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 1117004866096398412) (lf 15772262603) (lf 15772262603)) (node (lf 128108474212521) (lf 9530179598) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7748434236364146507923) (lf 10939924496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 783713204902936606) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 16845488142) (lf 14430150867) (lf 14430150867)) (node (lf 9150688575524852891828) (lf 130851950936086) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10551816850382935736334) (lf 94566322036780) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953526453) (lf 7822284272944942678060) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 16845930564) (lf 680011) (lf 680011)) (node (lf 1007723) (lf 8707800048277673082928) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 286727) (lf 8523817025) (lf 8707800052675719594040) (lf 286727)) (node (lf 319523) (lf 98966986260532) (lf 319523) (lf 319523)) (node (lf 1564851) (lf 9150593961442522431532) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 16846258284) (lf 6510321741) (lf 6510321741))) (node (node (lf 13490004103) (lf 3375405) (lf 13490004103) (lf 13490004103)) (node (lf 6789194545579406164104) (lf 117656066375747) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 46734412161093) (lf 1008906380411404342) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 96766418878476) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222791) (lf 3309929) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971431) (lf 1144006674798854172) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 16644014200) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429720636300764741676) (lf 7231952420594004721684) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1237015) (lf 1008895937198424092) (lf 1237015) (lf 1237015)) (node (lf 65424767508519) (lf 810742502201393196) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206597) (lf 747687708499165220) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310421719) (lf 134151425392676) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1597587) (lf 3350935) (lf 9002947964452679057476) (lf 1597587)) (node (lf 125906229469349) (lf 1144014369366499382) (lf 125906229469349) (lf 125906229469349)) (node (lf 4094074909) (lf 8265006131814288850990) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1130537662727225452) (lf 1826911) (lf 1826911))) (node (node (lf 13624270987) (lf 3309881) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 17046986878) (lf 1417261) (lf 1417261)) (node (lf 7822338331541218279556) (lf 9371900858127027437632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 129751768203276) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389090457605750792) (lf 3219847) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318524526761) (lf 7527136358968959959068) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027415695) (lf 1044920334828765192) (lf 14027415695) (lf 14027415695)) (node (lf 140203773452463) (lf 936830092259754004) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7896026205551422750854) (lf 10603749406) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 954873083440300104) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104422856248672278) (lf 1044926383417786406) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147497) (lf 129753513033766) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 13221568645) (lf 3408145) (lf 130857453863016) (lf 13221568645)) (node (lf 96218610196615) (lf 1144019866924638272) (lf 96218610196615) (lf 96218610196615)) (node (lf 8523358271) (lf 136351119769646) (lf 8523358271) (lf 8523358271)) (node (lf 53332555800657) (lf 9002803816279254106120) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 95117487743109) (lf 3162443) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812916909) (lf 7379472327789397770256) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455598217) (lf 136352864600136) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 91268994875406) (lf 1908841) (lf 1908841))) (node (node (lf 11879456905) (lf 819734301515366416) (lf 11879456905) (lf 11879456905)) (node (lf 3691405331) (lf 117658213859356) (lf 3691405331) (lf 3691405331)) (node (lf 12396644407632368042000) (lf 936833944040112140) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 112434676557187077582389300) (lf 9076590800270807924758) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1269907) (lf 11275305027) (lf 1269907) (lf 1269907)) (node (lf 1405189058262908980) (lf 7527055302971760164908) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 66526963769417) (lf 882806692436803640) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775554793) (lf 882802289893998640) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222823) (lf 1144026463994478659) (lf 101716705222823) (lf 101716705222823)) (node (lf 17114325151) (lf 9150593965840568942644) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 8707800026287440527368) (lf 1990885) (lf 1990885))) (node (node (lf 25839664226315) (lf 3342681) (lf 25839664226315) (lf 25839664226315)) (node (lf 61026184060943) (lf 112159850332176) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772246155) (lf 136353669906516) (lf 15772246155) (lf 15772246155)) (node (lf 1049465172316979368) (lf 134149948997646) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46731190509573) (lf 89619862355984) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973625493) (lf 8265006123018195828766) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 1071941932995690510) (lf 14430134419) (lf 14430134419)) (node (lf 69827109511255) (lf 91270471270436) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10671546511) (lf 918829986596020270) (lf 10671546511) (lf 10671546511)) (node (lf 16711622837) (lf 7527172396562072010796) (lf 16711622837) (lf 16711622837)) (node (lf 1810643) (lf 138001863344196) (lf 1810643) (lf 1810643)) (node (lf 8389566573) (lf 9003056039848619868208) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1138821) (lf 8389402689) (lf 9003056044246666379320) (lf 1138821)) (node (lf 1466531) (lf 900827140072210486) (lf 1466531) (lf 1466531)) (node (lf 1466539) (lf 139649520484396) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 16846323828) (lf 8389369941) (lf 8389369941))) (node (node (lf 13490004101) (lf 3408175) (lf 13490004101) (lf 13490004101)) (node (lf 8560118009301034123400) (lf 15033172035) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 97926090784102505085681668) (lf 9372062982216054931510) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 7231952416195958210572) (lf 7852564549) (lf 7852564549))) (node (node (lf 9346855575561) (lf 3309933) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715651750) (lf 94568469331996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960662733) (lf 698136016694919176) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833233580) (lf 8707691946493453205524) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 47832447049751) (lf 1116978477548462108) (lf 47832447049751) (lf 47832447049751)) (node (lf 93694038668630720082395158) (lf 11544100908) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 990909030104334484) (lf 11007123492) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310192311) (lf 6789194543922755797030) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 9003056050843736145988) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 954868685058244672) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8389107741) (lf 9371810776238875213870) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 76974940848136) (lf 6376054815) (lf 6376054815))) (node (node (lf 24740957888523) (lf 3350935) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416781) (lf 1144050655733727352) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 123158187999296) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 8707800028486463782924) (lf 7986815079) (lf 7986815079))) (node (node (lf 114908697059469) (lf 3506557) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318524493969) (lf 864776898684125212) (lf 97318524493969) (lf 97318524493969)) (node (lf 122059750981774) (lf 698136016963354636) (lf 122059750981774) (lf 122059750981774)) (node (lf 7986913395) (lf 90170020102166) (lf 7986913395) (lf 7986913395))) (node (node (lf 1515671) (lf 1144003926154002462) (lf 1515671) (lf 1515671)) (node (lf 7010591510958326464662) (lf 13691584588) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951382) (lf 882802294390292528) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440295481) (lf 936839987864404006) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 135255768875116) (lf 11074183301)) (node (lf 127004935774343) (lf 963880284506996808) (lf 127004935774343) (lf 127004935774343)) (node (lf 4228243487) (lf 9372062977818008420398) (lf 4228243487) (lf 4228243487)) (node (lf 15101305041) (lf 8707691939896383438856) (lf 15101305041) (lf 15101305041))) (node (node (lf 95118293049477) (lf 3293521) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739076749) (lf 95667175669776) (lf 130303739076749) (lf 130303739076749)) (node (lf 114362699776136) (lf 1144024264971616328) (lf 114362699776136) (lf 114362699776136)) (node (lf 13282196222757368004680) (lf 7674674275065304383502) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7674638247921714299016) (lf 900799095143686160) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12282388627) (lf 9371954881531346681884) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 1062934733606715404) (lf 15101206729) (lf 15101206729)) (node (lf 136905641320661) (lf 828744800714293270) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478164980977407000588) (lf 900814494413422636) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12416639157) (lf 7822230229749414133804) (lf 12416639157) (lf 12416639157)) (node (lf 12691900407449987498056) (lf 101163324866616) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905708437736) (lf 11811881008) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 11208417415) (lf 3178789) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160359) (lf 14228676692) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953575609) (lf 139650057355316) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 1098953083654438920) (lf 1990887) (lf 1990887))) (node (node (lf 25840603750411) (lf 3539291) (lf 25840603750411) (lf 25840603750411)) (node (lf 91276186993368266130636814) (lf 123154966773776) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551710789) (lf 123159664394326) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 1098956382189322254) (lf 7449976939) (lf 7449976939))) (node (node (lf 10182981059645083369476) (lf 734173611149213724) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 6936804533563976614036) (lf 116558836432926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 747682760227078164) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826975031351) (lf 8707655926492527198244) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1581215) (lf 11678277678) (lf 1581215) (lf 1581215)) (node (lf 16711622825) (lf 7822338316140471222316) (lf 16711622825) (lf 16711622825)) (node (lf 1827027) (lf 1098986071620747332) (lf 1827027) (lf 1827027)) (node (lf 8523800687) (lf 882806687940509752) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 127556503011396) (lf 1138823)) (node (lf 10773132750418740527108) (lf 12215148598) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 2056363) (lf 810743598760230958) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 138004547862616) (lf 8389369885) (lf 8389369885))) (node (node (lf 7379454313395251101828) (lf 3211569) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3154468875) (lf 123156242071648) (lf 3154468875) (lf 3154468875)) (node (lf 117111747322053) (lf 7822338327135587500096) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 8707691942095406694412) (lf 16443580645) (lf 16443580645))) (node (node (lf 44533509398543) (lf 3482023) (lf 44533509398543) (lf 44533509398543)) (node (lf 1450033) (lf 95667980976156) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 1130494775062216712) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307430383788) (lf 8707745989688981749780) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12282159251) (lf 774708756708950046) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 12080971828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653250196) (lf 1044925283906158628) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9150697582724241866934) (lf 9076590809066900946982) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 130855843250256) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 12885426211) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12685058221) (lf 116559910174766) (lf 12685058221) (lf 12685058221)) (node (lf 17114603743) (lf 7231862342004387381256) (lf 17114603743) (lf 17114603743))) (node (node (lf 42334217805837) (lf 3506497) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651620) (lf 9150287701274697891856) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333745221) (lf 12885917760) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 1098955282677694476) (lf 7986798631) (lf 7986798631))) (node (node (lf 11879456911) (lf 3506559) (lf 11879456911) (lf 11879456911)) (node (lf 7084346957107568115856) (lf 900805695703154716) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130856783528078) (lf 747682759690207244) (lf 130856783528078) (lf 130856783528078)) (node (lf 16577880243) (lf 91269531746326) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416360585) (lf 109964250382408) (lf 12416360585) (lf 12416360585)) (node (lf 9076653869361651826838) (lf 14362673238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 936845489918836784) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131065) (lf 7674674293757002055728) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1105927) (lf 3375389) (lf 1098992666073038928) (lf 1105927)) (node (lf 8486322024707362447522) (lf 1144024269602144328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575599) (lf 105565196386356) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 114358336749576) (lf 942181) (lf 942181))) (node (node (lf 6346382602072256233604) (lf 3539285) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 7822239221555506102288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044949476249731208) (lf 1008918475039309900) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835915945) (lf 107761669537806) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161191059) (lf 1008895936393117712) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 11275583518) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 747682759824424974) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905641074869) (lf 114359276273686) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12684861581) (lf 1008900885470511148) (lf 12684861581) (lf 12684861581)) (node (lf 12416639145) (lf 7527091331768779194412) (lf 12416639145) (lf 12416639145)) (node (lf 1007709) (lf 1130537659237564472) (lf 1007709) (lf 1007709)) (node (lf 136905574121656) (lf 134152230699056) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1188959098322862084) (lf 3309861) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 128104984289445) (lf 116561319788628) (lf 128104984289445) (lf 128104984289445)) (node (lf 869299194305118384) (lf 9150449851752004452406) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925315) (lf 82472767504396) (lf 1925315) (lf 1925315))) (node (node (lf 9961448981879765196810) (lf 3514795) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 97318524510351) (lf 7084261378811794538524) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162573) (lf 14362312790) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 91269397528596) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339626131) (lf 878297595318222876) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 9371954882630858309662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 16845537300) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775538391) (lf 8560118002699601379364) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1843357) (lf 1144009973803499566) (lf 1843357) (lf 1843357)) (node (lf 516147) (lf 918828890305691692) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 13959913552) (lf 1728715) (lf 1728715)) (node (lf 1148555360443678910) (lf 12348751928) (lf 1148555360443678910) (lf 1148555360443678910)))))) (node (node (node (node (node (lf 548869) (lf 8523849825) (lf 135252279214136) (lf 548869)) (node (lf 15101075601) (lf 1008905283517022260) (lf 15101075601) (lf 15101075601)) (node (lf 1548459) (lf 9371900847131911159852) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 15570526312) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1188989885118226436) (lf 3260711) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 128105521225897) (lf 14362001475) (lf 128105521225897) (lf 128105521225897)) (node (lf 1663171) (lf 117659958689846) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 9002749775282748817420) (lf 1876069) (lf 1876069))) (node (node (lf 10671480971) (lf 3211625) (lf 10671480971) (lf 10671480971)) (node (lf 105015240155279) (lf 918826693429919772) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827885064449117683724) (lf 139653010145376) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792233005) (lf 792714904183635988) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295670933) (lf 918820090991370268) (lf 14295670933) (lf 14295670933)) (node (lf 65424767508531) (lf 9372062969021915398174) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470319301) (lf 10403102742) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775440087) (lf 127554355527716) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 1335435) (lf 3285391) (lf 936856480538820676) (lf 1335435)) (node (lf 95119098552453) (lf 100066497888310) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575901) (lf 9150404811357684154414) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 1071984265065775208) (lf 14832803997) (lf 14832803997))) (node (node (lf 11476770955) (lf 3178809) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 1335420) (lf 15772016811) (lf 15772016811)) (node (lf 117111747289221) (lf 116561118134336) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 114358605185036) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035244958226898321416) (lf 3277175) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1369129474381430828) (lf 7084369465202851627036) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8707854107422429315212) (lf 936833943771676680) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203773485231) (lf 129752305074196) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429642887) (lf 900827138461597726) (lf 14429642887) (lf 14429642887)) (node (lf 100617327796375) (lf 1008911880922333248) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856315822162) (lf 11141341222) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 66528440393833) (lf 114360350015526) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 9463472261) (lf 3211535) (lf 16375513176) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 105564056027200) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592311) (lf 9150593962542034059310) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 96766150443016) (lf 1826975) (lf 1826975))) (node (node (lf 112709673787531) (lf 3260741) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318390243469) (lf 900812294115098640) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874249) (lf 112163608428616) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 6493992582353198022670) (lf 16040911015) (lf 16040911015))) (node (node (lf 11879456909) (lf 92369916657680) (lf 11879456909) (lf 11879456909)) (node (lf 864788446778294416) (lf 9371864809538799108124) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53331750363153) (lf 882790748511567884) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727597867061) (lf 792716003695263766) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 221203) (lf 1597608) (lf 221203) (lf 221203)) (node (lf 66524816023605) (lf 17047027838) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332287332425) (lf 1062946279485440048) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121032761) (lf 9076626843361478115376) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 2617368583) (lf 3522845) (lf 1099008059235991640) (lf 2617368583)) (node (lf 101716168335525) (lf 1117004865827602499) (lf 101716168335525) (lf 101716168335525)) (node (lf 17114325175) (lf 112162266251316) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 134149546344456) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046286980976582788) (lf 3178841) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 26941189349415) (lf 7896107262643771342864) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 117661971955796) (lf 13758980235) (lf 13758980235)) (node (lf 136904835670185) (lf 127552879132686) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1220629) (lf 9664225296) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 98966650126366) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 936833944174329870) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 135249997512726) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551960965571011592206) (lf 1144008874291871788) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 136902151184565) (lf 105564659515436) (lf 136902151184565) (lf 136902151184565)) (node (lf 1007699) (lf 936856485035114564) (lf 1007699) (lf 1007699)) (node (lf 2089211) (lf 9002947953457562779696) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 548871) (lf 8523620417) (lf 9002947957855609290808) (lf 548871)) (node (lf 1351843) (lf 1144013272338382900) (lf 1351843) (lf 1351843)) (node (lf 1564843) (lf 1008900882853265452) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 15973179502) (lf 8389402717) (lf 8389402717))) (node (node (lf 9731907717) (lf 3391789) (lf 9731907717) (lf 9731907717)) (node (lf 8560118009301034123428) (lf 1144031961552699459) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336097181701) (lf 136351656640566) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258149) (lf 7674638245168773726220) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745353871) (lf 3342697) (lf 11745353871) (lf 11745353871)) (node (lf 105015105872015) (lf 7084324429206577840156) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510062301381) (lf 139654620758136) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307900154029) (lf 101165002326036) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 30238650327059) (lf 1008892084880957468) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508503) (lf 864785697729937452) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 792723704772952100) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421687) (lf 135250937036836) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 1044942872669519940) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 1144021519950659638) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107765) (lf 105564793733166) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 1130538762373087342) (lf 6510338135) (lf 6510338135))) (node (node (lf 7453250302387237781643) (lf 3359035) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 17047249022) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412634141899923931268) (lf 8265105220901695832128) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 135249326424076) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10035389090457605734408) (lf 3375485) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751783085) (lf 8265006121918684200988) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966988943) (lf 1130531058946473992) (lf 14966988943) (lf 14966988943)) (node (lf 16040911023) (lf 9002947938064399990804) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237141) (lf 13087522846) (lf 1237141) (lf 1237141)) (node (lf 135802505322663) (lf 13423149128) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164759) (lf 1130533259983028262) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147481) (lf 130853024677926) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 135255500439656) (lf 10000375941)) (node (lf 127005338443943) (lf 918844288233209928) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309039) (lf 11677958190) (lf 4228309039) (lf 4228309039)) (node (lf 6510288977) (lf 101164197019656) (lf 6510288977) (lf 6510288977))) (node (node (lf 112709673787525) (lf 3391821) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577741) (lf 94567664025616) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595131529) (lf 13422788680) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757368004680) (lf 6789194530728616263694) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14026940553) (lf 864780748316999696) (lf 14026940553) (lf 14026940553)) (node (lf 12282405043) (lf 123155772080156) (lf 12282405043) (lf 12282405043)) (node (lf 14027432137) (lf 85221547114508) (lf 14027432137) (lf 14027432137)) (node (lf 112434676557187077582258228) (lf 7231952421693516349462) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1269899) (lf 139649252352126) (lf 1269899) (lf 1269899)) (node (lf 1405189058732695606) (lf 95669054717996) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 12691792317210438565960) (lf 1130511270958104632) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136905775554745) (lf 8560172052492199690288) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824393) (lf 1008922875703066708) (lf 97318121824393) (lf 97318121824393)) (node (lf 1581121) (lf 1008905280899776564) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 9002947931467330224136) (lf 1876163) (lf 1876163))) (node (node (lf 17043571204103) (lf 3359067) (lf 17043571204103) (lf 17043571204103)) (node (lf 25841409253391) (lf 9150503874056812068880) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 14228095060) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 135249460641806) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46732801187861) (lf 79173159247888) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 105563719991326) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 1130534357884059662) (lf 16309182611) (lf 16309182611)) (node (lf 69827109511223) (lf 8707610890496253411364) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 8191210140077751713934) (lf 918841538044854318) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526441) (lf 7822320301741961707564) (lf 12953526441) (lf 12953526441)) (node (lf 1810635) (lf 1044942876092203076) (lf 1810635) (lf 1810635)) (node (lf 8389500989) (lf 9076897059339120836656) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 1204357) (lf 8120967233) (lf 9003074058645175894072) (lf 1204357)) (node (lf 1351717) (lf 963877534855512118) (lf 1351717) (lf 1351717)) (node (lf 1466523) (lf 9372062976718496792620) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 16510050422) (lf 6241820701) (lf 6241820701))) (node (node (lf 11342585993) (lf 3457327) (lf 11342585993) (lf 11342585993)) (node (lf 8560118009301034107016) (lf 15033983072) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926681079912863791333380) (lf 7822320312737077985344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 7674674273965792755724) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175854093) (lf 3162479) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781442908838841073806) (lf 9150359765465805717532) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301325) (lf 698139315229851656) (lf 121510062301325) (lf 121510062301325)) (node (lf 1067481769849749676) (lf 9002839851673342902292) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10256632915856606773254) (lf 85770229014556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 93696104730989123407855654) (lf 864786797241565230) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364884) (lf 11006861348) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372063017957968363734) (lf 96768163708966) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 13959364688) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 963875884313002048) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559221) (lf 109962840309806) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 78074452492296) (lf 8523603999) (lf 8523603999))) (node (node (lf 24740957921293) (lf 3375425) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723173) (lf 139648916504700) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933703852101) (lf 1008911877969543232) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274535) (lf 9002947933666353479692) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956873) (lf 3539325) (lf 9731956873) (lf 9731956873)) (node (lf 106114751766697) (lf 9371810766343270563868) (lf 106114751766697) (lf 106114751766697)) (node (lf 130855844003982) (lf 698139315498287116) (lf 130855844003982) (lf 130855844003982)) (node (lf 16577896691) (lf 738672808166719510) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416376969) (lf 1144001175226966046) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925158) (lf 1144026466813460556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254360342678) (lf 1130511270421233712) (lf 135254360342678) (lf 135254360342678)) (node (lf 66528440164409) (lf 1098969576328855590) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 13221666949) (lf 3162391) (lf 135255903092846) (lf 13221666949)) (node (lf 100617059360903) (lf 13422362691) (lf 100617059360903) (lf 100617059360903)) (node (lf 8523341871) (lf 1144009971320455214) (lf 8523341871) (lf 8523341871)) (node (lf 123709958095056) (lf 107761266884616) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112710479093893) (lf 3375445) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304812884109) (lf 783705508321542160) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044949476249731208) (lf 116561923440716) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621361843598311496) (lf 828740402667782158) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1543675923) (lf 900827137522073616) (lf 1543675923) (lf 1543675923)) (node (lf 16308953267) (lf 136349911810076) (lf 16308953267) (lf 16308953267)) (node (lf 14027399313) (lf 1130533258238197772) (lf 14027399313) (lf 14027399313)) (node (lf 136905641320629) (lf 107762206408726) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478164998020038606868) (lf 900827139401121836) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 136901614297269) (lf 98967589650476) (lf 136901614297269) (lf 136901614297269)) (node (lf 12691900407449987481672) (lf 138001058037816) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 136905708437688) (lf 127555160834096) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 747680011046158471) (lf 3195173) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 128104447402121) (lf 1117009263874179139) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953575601) (lf 1116991671956865076) (lf 12953575601) (lf 12953575601)) (node (lf 1892547) (lf 78074720927756) (lf 1892547) (lf 1892547))) (node (node (lf 25840603750407) (lf 3318163) (lf 25840603750407) (lf 25840603750407)) (node (lf 91277957943850287122169894) (lf 136349106503696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551710733) (lf 1008923972597448790) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742795) (lf 6493929535256949604372) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537312403) (lf 92369916755996) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424759972) (lf 117658348077086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 828747553519894548) (lf 48933972254741) (lf 48933972254741)) (node (lf 113039213253971786519593014) (lf 9002803831672416895012) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1843359) (lf 1116988373153112110) (lf 1843359) (lf 1843359)) (node (lf 9150449853405433594024) (lf 8265060173910305767468) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 1827019) (lf 1130537660042870852) (lf 1827019) (lf 1827019)) (node (lf 115457101795695841518534718) (lf 8707746009480191049784) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 129755526299716) (lf 1204359)) (node (lf 10773348927599370608674) (lf 12214362166) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 9224227824150015983770) (lf 7084369475098456277038) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 130852286480472) (lf 15101305045) (lf 15101305045))) (node (node (lf 1138699) (lf 3244337) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 1144037461594194016) (lf 11745468587) (lf 11745468587)) (node (lf 112713432342661) (lf 112163071557696) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 107761535320076) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175837705) (lf 3195253) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416622125) (lf 9150368772665060474908) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132676) (lf 882790748243132424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 9002893894868871446548) (lf 1957999) (lf 1957999))) (node (node (lf 14429642899) (lf 783715955963707422) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730988573316399126) (lf 1144013272673927220) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 1062939682415673380) (lf 1761367) (lf 1761367)) (node (lf 9372063017957162926262) (lf 101166210285606) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 135253889826896) (lf 4630618117)) (node (lf 1368103) (lf 12886237248) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 9150539919346505515054) (lf 12685058205) (lf 12685058205)) (node (lf 1827031) (lf 90169080578056) (lf 1827031) (lf 1827031))) (node (node (lf 80999653353768227677749252) (lf 3547567) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651596) (lf 86871082516496) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 48933166948361) (lf 139650862661696) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 6493920524759159963662) (lf 16040927463) (lf 16040927463))) (node (node (lf 14026940559) (lf 3211649) (lf 14026940559) (lf 14026940559)) (node (lf 864788446912544936) (lf 9371846795140289593372) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1712209) (lf 792710503452598284) (lf 1712209) (lf 1712209)) (node (lf 16309182643) (lf 6789194535126662774806) (lf 16309182643) (lf 16309182643))) (node (node (lf 1515657) (lf 112161461657676) (lf 1515657) (lf 1515657)) (node (lf 1515577) (lf 15033761888) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 936845487771353136) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306077785) (lf 828759094365454384) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 8707908152260916215888) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 963882476215304259) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575583) (lf 9150449850652492824628) (lf 12953575583) (lf 12953575583)) (node (lf 827427) (lf 9127526408) (lf 827427) (lf 827427))) (node (node (lf 7526974222789667537028) (lf 3359063) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 100065222246416) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 136353133035596) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 7674728318260832927758) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12013723795) (lf 1008885487811190800) (lf 12013723795) (lf 12013723795)) (node (lf 31339638579221) (lf 7084324430306089467934) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008921229187940496) (lf 792718756098211854) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1117027414004498644) (lf 10067050518) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14832607389) (lf 11544059948) (lf 14832607389) (lf 14832607389)) (node (lf 136901614297257) (lf 7822239236948668891180) (lf 136901614297257) (lf 136901614297257)) (node (lf 778323) (lf 1130538758749208632) (lf 778323) (lf 778323)) (node (lf 1024123) (lf 135251742343216) (lf 1024123) (lf 1024123)))) (node (node (node (lf 9740205138888510980100) (lf 3326245) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101716168319113) (lf 1008923975214694486) (lf 101716168319113) (lf 101716168319113)) (node (lf 565315) (lf 9371810780636921724982) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 8707538819708075819020) (lf 1925283) (lf 1925283))) (node (node (lf 9961448981879765196806) (lf 3162467) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 131403519221931) (lf 8264852999531353325596) (lf 131403519221931) (lf 131403519221931)) (node (lf 59929625468997) (lf 139652339056726) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 6789194534027151147028) (lf 16040943819) (lf 16040943819))) (node (node (lf 12147990677) (lf 819744752848519196) (lf 12147990677) (lf 12147990677)) (node (lf 9002857885867424645268) (lf 136350046027806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632900) (lf 85222083985428) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775538359) (lf 8707691955289546227748) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15100780689) (lf 1144009971319988270) (lf 15100780689) (lf 15100780689)) (node (lf 417835) (lf 9371864818334892130348) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 16846028880) (lf 2056403) (lf 2056403)) (node (lf 1148555360443547838) (lf 127555697705016) (lf 1148555360443547838) (lf 1148555360443547838)))))) (node (node (node (node (node (lf 90119) (lf 8523849793) (lf 936849883469054008) (lf 90119)) (node (lf 1008911880251736208) (lf 12080930868) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1548443) (lf 117659287601196) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 16846225512) (lf 1810525) (lf 1810525))) (node (node (lf 9731907719) (lf 3309863) (lf 9731907719) (lf 9731907719)) (node (lf 128104984289417) (lf 14362894422) (lf 128104984289417) (lf 128104984289417)) (node (lf 1728707) (lf 9150548930943806783542) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 8707610877302113878028) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745222795) (lf 3228009) (lf 11745222795) (lf 11745222795)) (node (lf 131403519221903) (lf 954855490448949276) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114897932) (lf 1117015861212676192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429788191944845590604) (lf 8707655917696434176020) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 117110136348821) (lf 954848888547205148) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638441930775) (lf 1144001175227432990) (lf 34638441930775) (lf 34638441930775)) (node (lf 117112149942421) (lf 16845553686) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775440055) (lf 129753378816036) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1597579) (lf 3293443) (lf 8560226106682844512324) (lf 1597579)) (node (lf 125905692598437) (lf 100063880175670) (lf 125905692598437) (lf 125905692598437)) (node (lf 8389140541) (lf 819750798014988334) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 1130537662458789992) (lf 14832738461) (lf 14832738461))) (node (node (lf 13624254603) (lf 3211577) (lf 13624254603) (lf 13624254603)) (node (lf 15771984011) (lf 1015875) (lf 15771984011) (lf 15771984011)) (node (lf 125907840311429) (lf 9150539929242110165056) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547845) (lf 9395961868) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389073414974177288) (lf 3449251) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1369121227842879504) (lf 7822239228152575868956) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8707854109071898083468) (lf 85221278679048) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943791) (lf 130851816718356) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429905047) (lf 1008895937332641822) (lf 14429905047) (lf 14429905047)) (node (lf 135801968418983) (lf 12886278208) (lf 135801968418983) (lf 135801968418983)) (node (lf 12617996333166656897046) (lf 16845684774) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 66528440393817) (lf 11140792358) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 10000343173) (lf 3244303) (lf 16509747288) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 105561438314560) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 1008901982364893230) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 7674638242969750470664) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093899) (lf 3293509) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304007577765) (lf 954855489643642896) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745161) (lf 117661166649416) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 90169483231246) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026940557) (lf 774708755769425936) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 116558702215196) (lf 1466419) (lf 1466419)) (node (lf 1513254010118275088) (lf 10403020812) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 66528305913909) (lf 8560081966206000955414) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1286299) (lf 136350717468792) (lf 1286299) (lf 1286299)) (node (lf 1405158271937331252) (lf 136350717149304) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 66526963769429) (lf 1071953478740197424) (lf 66526963769429) (lf 66526963769429)) (node (lf 8120901689) (lf 107763951239216) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 2617434119) (lf 3359007) (lf 9076897093423981297774) (lf 2617434119)) (node (lf 92919941079177) (lf 112158508154947) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819226783) (lf 117659824472116) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 135249057988616) (lf 1892581) (lf 1892581))) (node (node (lf 1171471) (lf 3211609) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 8265042144118633463824) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925323) (lf 123159530176596) (lf 1925323) (lf 1925323)) (node (lf 1117020816129425608) (lf 129751902421006) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 29139004465171) (lf 13087408144) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337364) (lf 100066161770526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 85221681332238) (lf 14295916691) (lf 14295916691)) (node (lf 1117027413064843444) (lf 936831191771381782) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 10551960982613777399830) (lf 1144008871808360492) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12416622761) (lf 864785694777147436) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608356753915930) (lf 107762542116932) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056435) (lf 1044931877553242160) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389599329) (lf 1062950674377670712) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 864791194952532022) (lf 1368227) (lf 1368227)) (node (lf 1564827) (lf 136350985551916) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 16846274670) (lf 6510321693) (lf 6510321693))) (node (node (lf 92918464454789) (lf 3457325) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560081976655523119240) (lf 15033172003) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 46734143692805) (lf 12214829110) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693637) (lf 8707655913298387664908) (lf 7315693637) (lf 7315693637))) (node (node (lf 6420178585566483398790) (lf 3195245) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 7379472334386467536924) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 17046683772) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 7674674278363839266836) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 30238650327047) (lf 10940022812) (lf 30238650327047) (lf 30238650327047)) (node (lf 30239992635415) (lf 918828893258481708) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 882795697320525860) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310323415) (lf 1062939679261392932) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1089541) (lf 3482023) (lf 1062957271447437380) (lf 1089541)) (node (lf 125906229502117) (lf 900825489529700416) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094009373) (lf 9150449847353957941294) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 6789032397843495747592) (lf 8523620447) (lf 8523620447))) (node (node (lf 1155085) (lf 3391803) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 136350381604984) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670170696942895236) (lf 117660629778496) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 936825694213242892) (lf 1892455) (lf 1892455))) (node (node (lf 79724190736521) (lf 3391869) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524526737) (lf 105563585773596) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040730767) (lf 1071941932593037320) (lf 16040730767) (lf 16040730767)) (node (lf 17114718383) (lf 1044916484390453268) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659209) (lf 89620801880094) (lf 10134659209) (lf 10134659209)) (node (lf 135802505322647) (lf 1117002670025932872) (lf 135802505322647) (lf 135802505322647)) (node (lf 135254830145746) (lf 1071947981182058534) (lf 135254830145746) (lf 135254830145746)) (node (lf 8121147449) (lf 134151559610406) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 11074117765) (lf 3358995) (lf 130857722298476) (lf 11074117765)) (node (lf 100616656707719) (lf 954873085252239432) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228309023) (lf 139649654702126) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 7674674271766769500168) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112710479126669) (lf 3457357) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915460010125) (lf 9150359758868735950864) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 139651399532616) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361843598311524) (lf 96766553096206) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 114910844559497) (lf 900799095143424016) (lf 114910844559497) (lf 114910844559497)) (node (lf 12148170899) (lf 9150593952646429409308) (lf 12148170899) (lf 12148170899)) (node (lf 15101206733) (lf 137998105247756) (lf 15101206733) (lf 15101206733)) (node (lf 112434528969722038816768052) (lf 101165136543766) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1286173) (lf 783720904101576748) (lf 1286173) (lf 1286173)) (node (lf 1405189058732695604) (lf 783720901484331052) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 12691900407449987498068) (lf 12349300792) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136905775456441) (lf 9002893910262034235440) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289447) (lf 1008922877850550356) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362543153) (lf 136351522422836) (lf 4362543153) (lf 4362543153)) (node (lf 1876131) (lf 1044909887320686600) (lf 1876131) (lf 1876131))) (node (node (lf 25839664226311) (lf 3391835) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026049810471) (lf 116557896908816) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388921925) (lf 139652204838996) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129196200) (lf 936826793724870670) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10182836931262867980292) (lf 1144003925214478352) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996881045) (lf 109961766567966) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929188018558074372242) (lf 698140415546802196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528440148023) (lf 6789194542823244169252) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1302685) (lf 963865983540813870) (lf 1302685) (lf 1302685)) (node (lf 136902151184553) (lf 109962706092076) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056413) (lf 1130531062973005892) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 107764488110136) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335429) (lf 1729451534465302624) (lf 114362363281476) (lf 1335429)) (node (lf 29140078338053) (lf 1008906383028650038) (lf 29140078338053) (lf 29140078338053)) (node (lf 2056371) (lf 7822230230848925761582) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 16846340214) (lf 8389369933) (lf 8389369933))) (node (node (lf 13490069641) (lf 3506479) (lf 13490069641) (lf 13490069641)) (node (lf 1400875) (lf 1117015863829921888) (lf 1400875) (lf 1400875)) (node (lf 97926681115941660810297348) (lf 109964048269376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 828739303156154380) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898509) (lf 3244399) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715651726) (lf 7084333436405832597532) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 1130485978969063432) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307833036972) (lf 107762072190996) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10256777044238822162438) (lf 1144000075715338268) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 93696104730989123407855638) (lf 11678318638) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 16845668388) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9372063017957968363702) (lf 792724799788285990) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 4630585349) (lf 3227913) (lf 127557308317776) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 1008911880586788928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559213) (lf 8265060175009817395246) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 666607517547266056) (lf 15101321431) (lf 15101321431))) (node (node (lf 42333143965709) (lf 3408193) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 139646433460291) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 9371954901322555981888) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986864231) (lf 1044912086343942156) (lf 7986864231) (lf 7986864231))) (node (node (lf 97316511015049) (lf 3359103) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318390276241) (lf 8265042150715703230492) (lf 97318390276241) (lf 97318390276241)) (node (lf 1071978771065159822) (lf 698140415009931276) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16443662547) (lf 8707601875600417259542) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220745) (lf 94569275613228) (lf 1220745) (lf 1220745)) (node (lf 9076653869361651925142) (lf 14228455508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135254830145686) (lf 11812429872) (lf 135254830145686) (lf 135254830145686)) (node (lf 8121131113) (lf 9076897053841562697766) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 13221798021) (lf 3277079) (lf 1044949469739286608) (lf 13221798021)) (node (lf 127005875364007) (lf 13423370312) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341855) (lf 7822284277342989189172) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 7674728314962298044424) (lf 843877) (lf 843877))) (node (node (lf 112711552835717) (lf 3391829) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 98965710602256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 127556839309448) (lf 117661435084876) (lf 127556839309448) (lf 127556839309448)) (node (lf 1621361843598295112) (lf 8560117990604973473806) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 82814444134824463330082835) (lf 918841536031588368) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16308920467) (lf 10469998620) (lf 16308920467) (lf 16308920467)) (node (lf 15101206673) (lf 1071941932861472780) (lf 15101206673) (lf 15101206673)) (node (lf 136905641205973) (lf 7674728322658879438870) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478164998020038606860) (lf 918828892922937388) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288719529) (lf 7084369473998944649260) (lf 106115288719529) (lf 106115288719529)) (node (lf 778333) (lf 1130531062167699512) (lf 778333) (lf 778333)) (node (lf 1121531563521933496) (lf 129754184122416) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1122313) (lf 3227941) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 1117009268907638868) (lf 101716705222821) (lf 101716705222821)) (node (lf 12953559225) (lf 9372062981116543303732) (lf 12953559225) (lf 12953559225)) (node (lf 1892515) (lf 7231790286609372577804) (lf 1892515) (lf 1892515))) (node (node (lf 9961376916589078724614) (lf 3375457) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 91277957943850287122169870) (lf 9664692240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 9371954913417183887446) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960523) (lf 90169885884436) (lf 7449960523) (lf 7449960523))) (node (node (lf 12147925139) (lf 878296495806578716) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 123155906297886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 882790749048438804) (lf 64327403610133) (lf 64327403610133)) (node (lf 113038991888536552793096246) (lf 7231952429390097743908) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1286289) (lf 95668451377198) (lf 1286289) (lf 1286289)) (node (lf 499755) (lf 112161729380396) (lf 499755) (lf 499755)) (node (lf 2056415) (lf 1107993270875504708) (lf 2056415) (lf 2056415)) (node (lf 140204310388927) (lf 9002893914660080746552) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 130855037943876) (lf 1335431)) (node (lf 10773348923200854310916) (lf 13087719478) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1548349) (lf 7896026214343152943150) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 134148203937819) (lf 15101305037) (lf 15101305037))) (node (node (lf 1006739467) (lf 3424565) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 16644333688) (lf 11611234443) (lf 11611234443)) (node (lf 117111478853765) (lf 918839885421969472) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 7674728317161321299980) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361882121) (lf 3277173) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189365777) (lf 783712105391308828) (lf 26941189365777) (lf 26941189365777)) (node (lf 8117504253868195217548) (lf 1130511267736879112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538450182190) (lf 114359142055956) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10671546503) (lf 810737553727979550) (lf 10671546503) (lf 10671546503)) (node (lf 101717107859607) (lf 900819992307105846) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587159) (lf 1098968479434702884) (lf 48934106587159) (lf 48934106587159)) (node (lf 9372058511608756486326) (lf 107763280150566) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483200005) (lf 3195149) (lf 15570108504) (lf 2483200005)) (node (lf 56628540203047) (lf 12885450816) (lf 56628540203047) (lf 56628540203047)) (node (lf 12684992669) (lf 117659421818926) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 738665111585325064) (lf 17114587351) (lf 17114587351))) (node (node (lf 81000834017446539126980612) (lf 3178821) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 774711504548495376) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 1116998269026631744) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 81373390077966) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731940489) (lf 107214463729699) (lf 9731940489) (lf 9731940489)) (node (lf 797232803100295312) (lf 7822338307344378200092) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53331750395977) (lf 792718755963994124) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 7231916392896497319958) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165137297544) (lf 112163273637964) (lf 101165137297544) (lf 101165137297544)) (node (lf 35737953558581) (lf 1117015864165466208) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 138000521166896) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077753) (lf 8560118009296671146032) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 9003056057440805912656) (lf 1543577607)) (node (lf 8486322021408760414342) (lf 13691543628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 17114341567) (lf 864790092823658548) (lf 17114341567) (lf 17114341567)) (node (lf 876647) (lf 127552476479496) (lf 876647) (lf 876647))) (node (node (lf 7527046280383705464964) (lf 3408215) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 105562780467216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175328511995280900106) (lf 13691224140) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 136904835899593) (lf 882783598196326414) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161207443) (lf 1008913528579162128) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 94568603549726) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 882790748645785614) (lf 1728595) (lf 1728595)) (node (lf 1117027414004498612) (lf 127553416003606) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 8117414155484147122316) (lf 13087637548) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16711622839) (lf 100067101294636) (lf 16711622839) (lf 16711622839)) (node (lf 778315) (lf 13154607172) (lf 778315) (lf 778315)) (node (lf 1040507) (lf 936845485422542896) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9740205138888510980100) (lf 3162407) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128105521160357) (lf 1008923977362178134) (lf 128105521160357) (lf 128105521160357)) (node (lf 614467) (lf 109963377180726) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 6789140486433576091660) (lf 1990851) (lf 1990851))) (node (node (lf 9731956875) (lf 3195235) (lf 9731956875) (lf 9731956875)) (node (lf 105015240155303) (lf 86871887822876) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551661581) (lf 9372062999808240975958) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 7231916391796985692180) (lf 16040943787) (lf 16040943787))) (node (node (lf 14295474325) (lf 864780749122306076) (lf 14295474325) (lf 14295474325)) (node (lf 1499191) (lf 10604216350) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 1044920335634071572) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204444672231) (lf 107763145932836) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1581201) (lf 819754099167117364) (lf 1581201) (lf 1581201)) (node (lf 94905178124558540946620442) (lf 8265096202707324796972) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 1269848) (lf 1728667) (lf 1728667)) (node (lf 1148555359906676926) (lf 129754720993336) (lf 1148555359906676926) (lf 1148555359906676926)))))))
set_option maxRecDepth 524288 in
private def p28309 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14ac2968107216606ac0ae815f083a18140ee86530a1a081c23686290ae2162c3e38fdb06c60f3c85bc1731ada229a859cfd303663ee40d68f0109063f646dc8db7041e016c2ce819d005a015c7b8835f21363f54264869d0d8242cc30285690ac61a0c254850f0e0142ce34e84c90906143425485710f8e423284dc00b00021ac43e4868d213542c600a81aaa14b188c302508d801200048464d6d9256214248ac929122935ae6b68d6b0c094286346835f21371b4c1108bff980624125f7c6530a1a15725a2c6ab00ae12b247ec85102dd1dc635b800d00161a1c37986d312061c7e40d88fd122a19943b8871e918f23d4463416182c20dfc08f805f168a3d6c08e811f00f2018402d81ad03663f447d28ff9206a083c13082590d8a1b04131903b17de40da5a2c16106fe047403c805f00c2016c59e8f411e76083c13082590d8e1b14360826304d63d947b18f5f1e662ffc7a74b3d823a01e4088806100b606b40d98b3d168a07ac0878023004a14bc0d5859d10fa3e9c7ce8efb0f8e2fd62ba800900022fd243ec05b0012000413082590d8e1b04131887d207e3ff4791904d1f0a15d43da835f211b05cc85085d090fb002c000868b10fa41547c490431e4e40043d9835f0aea174411088e7180724ac43a487d98063fec7bc90050f6221f2601cbef208e3e0c5ffc7b310f92fbe3e48bff10fa15d477b4b4580f2018402e805b1d963b8c75f8ed1041e09842ba86c50d823ba45ff8ee4967b018402e805b1d9e3e547808fb91fa614bc10782610aea3f643608bff1fa92c0e39a879a82c305841bf805f00c20174601885317dd21f6358868b0016000484d86d30172243410f882b905621f2429cc03023e01840d681b310a62cf47d24853836606b460180790222018402e8853167a3b2c77d8fa71f3a15d458181eb16892c0e03c864903f61f1c85680b701722c0a5a2c00d00120004103855d039e13b48584b3d80f2017402d820f06060c047748ebf1da23b8c2ba8bff1dca1b04137825e815b07340564853835a300c244806100ba01dc02d8853021a2d1426b48538aa6122403c811100c201dc02d800d0012000410381cf09ae2cf477d8fa70aea05c44298825118a124c24b84ff0d2e3eac59b8f6b058e0d12602c57517fd0bfe17f82f90839300e08e805f1e82047408f8fd1036606b408e807900c2017402d800d001200047678f951f723c047e9852f041e15d47ec8bff1faa1b0412f82691ee21a5c1af90b3092d2ffe00680010d161ac43e486d32132125a5fac5d1214a239c49580b710a205c25f8c0b701722c4a5f7cec306023cea5a2cb3d1d9523a648c88e8967b09bc59d4b0396060cac5874b3b841e430a59bc27b1ed5058608e811f00f202bc59b8b3b016e0dfc02f805d00b62cf45f88161168a080c6028bf482c3080c22d816109c212245f78f430a3e06b43118f031fbe15d45ff880518052fbe2a68bee980b20145fd4bfd900a30425f8c05d00be2cf422d837f00b62fc45fe8b45a16e2d125fed0bd17f92fc622d8bf102c310dc0b08fd0845b08940164161853a0b5c106908d09c23d042898ecf1b6e36e4083852d083a25540b0815d045a00b25f8c4e108b612245f8854d1e86147c0d686231e063f7c2ba90bd18092fc685e8bf0a187097c36084d6a16f06cc7a04867a186219a59ec32d06622e4a59dcb3706fe047403c81f9167a2cec5878b0307da2d1622d90b6967b0cb41988b009677122402f806100ee016c005800900023d047ca81ad041e3c0426b8fd30d8215d412f817104d2214c7b888250d2e21e410f4b37823a047c03c80b501722cf410181f9168a2cdc4028b3a968b017c86790d303f22d12869c00d001200047a181ad1e063f7c2ba90b182e242c42494b458a9a2d0259ec45b03f22d1485e8b3c968b07e48678b450e5e190c22d90d0968b2d142a68fd0a1a31f943ff50cf866207e458450cd8fca098436286c71001432e363825ea193083c13050c7886e0cd4862c3ed08f5430e49c88f6a18305e40c1802c818300340038001018242d424950bf8c46164a0b0c29d211a107428986050e7a05841ac50bd8fca190c39787fea177230449588a6a173187c2ac851ea16f10dc23d50b5918621064918840a1371ac484d50b382e642c646290af9232214a488c923122142868508850a15b003400085d52146124a855c92b1181237649c88dc91c3217447c488d92622232416c82d11c142a6198847aa14f231c47a887aa14b003400084930ba2428e46090a19256239a84fc89f124e217a84ec6e50fb11fee3f287faa1370034000868b092a1b4c84cc8c11256241284bc7370add425614e8312a1271afc37346f18cce1e5a377c6ef0cce1bc2499c831126542463618796a11f0844109841ca11b0a7416e5081888a4202417c82f109a04a2845c8b710bb24c442e5089844610ec16b4955890a121c302495192aa254401650878ac216a2842c34d053a10ec20e50838382186c0ea508186920e5a83fc6a7095d41f6439907b925221fa83cc81b11fa199244ac91b1129224649c8890a0ef056401650758ac61652497c931125d41ce45a90719272219a437c8fb10dd24de49c8936a0df10ec16c48319062218a836c12915db2174498884a959f2bb45fc80b7159d2bb605a80bb15d941ae0e0860f084a0752834c4e70a61) (q (ReplayFast.packedGroup 6 0x974772839f07623b4477686b30f66209215fc11d00ba08cc767830d073e0ec47688eed057e1e843d987a91dca3bac360826f21c10afe119805d061a0ec477686b7073e3b441d283ab023a3b3c107816100b60bfc58188251dca097433382be85ff01741cf8ed1074a0eac6b18d61041e09243ba82fe861b047402e82331d9e21f4119820f00b60c3413082590d5e2092186c11d00ba08cc7678161061a06cc768430d80ba3b8c0d68ebf041e016c1868ee521aa1b0412f430d8d960ef402e8d631ac2083c03c805b035a3afc77190d5061a433c12f8ba305fe3b1c33986c70fae05741b4835890fb083c02e805b035a06cc75f8ed11dc61ed486a90cb1dd90afe02e8d631ac201e40d68ebf1dc6301418690cf1db6107476390d3057e08da412c05d00b604747678b031dca058403c811100160004131826b1d8e3b441e6c68d0da62414484881f104a21d4454821f079a0aac23683408eeb11e402e8d631ac201e408881ad1d7e3b8c1868ee5068a42141618ec7162a0d7c5cc8eda861b01e402e8c05219e3b6c76390d30d5642ea119c16100f2044402d81eb061221f41198301021e14bc2968013004607340d681b303560ec41d583a516060c3482a904b1c1e40043d98774861b016c581830d1c2e37446bd8e031c0e1ed4490430d80b62c0c20e8775061a2c2c81f87b51ff92c2e3d887b31ff52c0e10786c104de0972490c20f180a433c6f18d970d56098c428d08d047215c41ad8b428eeb1dc4088800b0002107423c87750676214482a904b1f123c9c850900090a32ee4186433b84c60b0c19d430da00a411c794830d20991dd61378342861b083c60290cf20463e343558263217508ce43e811d03663ee47e982330f421f243da87c11faa3f747ed86c107622c0a119c11d1fa606cc7dc81ad1e0236e46db887d00b604440f58309041e058403c852f0a5614b47ec830d07620eac1d28fdd0ee21074428810f0026009c11981dd0eea097458586670d8210f421f8fd5046a433c7b847759f721dd41348f71162a0d7c7e3881b9686132434e8571095d1dd67dc80771faa0a546028fc70d5642342b8858516860d8c7ed42338d6e083c005800108da08cc1e688a5114e22a43f9881b103e2094490887512121dd45d8865b1faa09a47b8835f044121462978fd904921fcc5e2430d8a5e3f64296852b03663ee40d68f011b7236dc02d811103d60c24107800b001200040d5802302ba057c087830d03ba11b41e688a71152207c412885110ea24245d88fd50d82097c1348f7106be42da5d8c6b10da92c2e0888233040e1fcc5d88b0b0ab202dc5da4b9989922e62119c437086a08cc3f98f7106be2e7243ec11d00f221f45fa811d03663ee43e38fd297eb047403c8bf510fb0444180852f0b3a083c0d681b3034e21f486b430981520c240874bf58b3a047403c8111035a069c7808fd317ea3f1c86b830f061214ac29681072165438634d86e8a1bb0d5420e50d98c46148a84bd0970c09430e3ad87d683bb18140ee841ca1770b0c11b50a18d66428285bc16f016a086a84dcc03114d2ee63ec87f31a192d0e0048001216e0f2a58ac697001a00042ba835f092e42ec1e54801959e2d0c05c8b148ee31f94400471f923222a20b0c37f023a047c03c805f00c2017402d800b0002058438f8f5b1d863d547a08f3b0602083c13082590cce19c435786c70d82098c1358f651ebe3ccc7a7868d0f661b4c482881f10ea087c15582b721b23d8238fc37f023a047c03c806100ba016c38f8ee11fa23e94180820f04c2096436286c104c609ac0d6903b206e3e047fc8f1f219e40d238fc16106fe0444030805d00b61dc47cf8da51d96369c24181eb0e3e043c295852d035a06cc00980231df606ac286c50d09921a745f790dc8a1b16740308fa71f3a0174765852d0a56369c6d280771f521f2428686050b5a158c84686a70d563ebc3eb82910aee2ee2846c483218514360308f9d1f521f2424180770a1a423425886a70d563ebc1488577176d423603c80610ae2162c84683631f5d1c7e08e80610ee23e5402e8ecb05f60c140f58da71b4a0dfc088805b0a5614b438f81ab02ba057c20e860508f207760ee8653040d1c7e030805d0ee23b2c0b08f9f023a3e54083852d0a563e9c1838fad05c6120c6d38da500f2044402d800d001600040d681b3033a3bec7ce90df1ed60d7c84d8fa909921a745f786050b5a158c7d884a90d6e143c7d586f3056e1a4410f871f10e5437e241820d00ae00b286ec4af21b7158c302477182c20dfc08e80790222017402d800b0002083c3b8826104b2199c33886af0d8e1b0486b8edb1d9e3bb4772826304d63b1c768868d0f661b4c482881f10ea087c15582b71dce43662878714a1af083c02d82610d821b14363825903d6043c29681ad0366004c01181ab0b5e158c86b9019203e3f1c80d8f171fde098c8678f7ea1af19d433390c389621534257477182c2047402e82e321863b6c76783030ee23ba2869c07900ba015c02a8ec7219e3afa3b8c20f06fe01e402e805b035a06cc75f8ed11dc6435412f86670ce21b1c3608eed1dca1ed43b88ee70a1e1c5416390d2a1ab01e402e826f04c63b94869cec7219f0d7c84d50c3823a0c046dc8db702c23f1c187830d061207ac1bf80790222016c0048001035a06cc7808fb91fa6) (ReplayFast.packedGroup 6 0x120c25750e98bf617d42d748999dc21184209831090ff226443f485592522152873c65d0cae43961c48244a19f120c02890cea1c7138429b408584160212460c8c10aea24ac47385d4a1c30c845cb50d78de61c2a67fc7ad19fd435633a86770059434e0308080a19f146c25650cb8c7a181285ec1d9009a037285dc87f125220cc00043ad8ef21a0a1d3c3a7075a107247fc92b11fe199212fc20f04bd01f6484807c973f082c03080858d762e7a041c6f90e290006041800101090e861d0825ea16f11bc1e750b388fa00dc24b503ba0761c42856c85d10d14286152841c92132424460509785ce090a444c055037d20ee41d88889ecb1ad41c487c91eca236482b490d907a22cc48686d085830b24160841ca0ff17d428e46798cf21cc282bc6870da541561748242a07719e43ae45b788fa1a4c2b984968b6b16d42f985b6a013158c2d950058e6a1a9c34150018aea125a7d8c48320fd000e02f8197000602027d7c04d03b22fba7d2c3911ec920ee459890d0d9d0eee47a883a87730ee420583ba9f3b1a6c3e886ec8eeb08243ba4f6584163d92423c8831246211a7cac20b04862c540404f658d6a019c1224f638e6a1f343cd4857841605541c48245032e22141bec91910ad0de61be840306f13d3e31e85ae9e5311a485e476789921a7437340798f0601e23b0c4e10a651c6e3b3866b0ec11c5e38d86690e2d223e48d888e9e4f1d143a38ca8815714e429880ab021d3c7e14c82f69df71aac11d45878b0e1812776c0a301b505ee39a875e818f120c355823b02f6061c01680c709613b8623083b29da31a040164ebf9d7e3b8476890569dd7199c774c6690e613b8675f90089da31f0482f4ecb8f8a3bc2761c8b31219087e104803b056e087a75fcebf20b61efc8034ebf8f921ef4806479d8146043a06fc0a301bd1e663cc86730f3939de10782618d8e0982282c45b0a093016241861d0c3e12c2451c92711452fd616c82e1053e03725f7c0a301b92f660e681c701b92ee62b2873e923b24ac48e4bb584220a7c0164b9f871609125ccc01f0d052d0e43c891f9232247a59ec34d08392cde10786c50d052c5683d8832961718e42994b0380d202a2490c07f10eb21d4484c92b1069241e483889d9246227247ec6d10486236683d890291a723d446948999252226243ec29d0621214e49388d890a31af4374449588fa1252412c03b008639da40fc38b173d2076104821e8fff1f9c3ff481b88fa1a2c25b84948fff1cdc302477586be1a3401f82208c831a2c25d86d28bb30f2c43f8929114902a614e80a9021d16a60d0864103d90396323846b0ffd0386070801301c9162e2a181288a5b188c24d851e8a571f9431f87930ff9143622f85078fca1de43fe4505853a0cb418b43cd8a0a176428343ab8fca117c3ff43a38b520da6416886a867734044018d04861b32cc68288071a050c2627387e90c861c8c3ff840d0e010bee10680490d520db413e8238857f0154255426b906a0966007881f103908ce3f287790ffa17cc39f41dd88d21dc20b0c69d0951047e34f82690dd50306346821e8017047c02f805d01823d6c761800b0a5e3d8a005c0c100be016c0308f3b023a3d0402e8ec306022c0c7af800b02c209ac3e28f4e82c32c0c7af820f04ba1b1c3d58f648017030402f805b00c23cec08e8f4100ba3b0c1808b031ebe1ac438e820f0016097412c86c71eca1fcc03c8bc907be1f6203cc4650ff5002e060805f00b6018479d811d1e820174761830116063d7c0b080790222002c000826304d63ccc1e68f4e8183047408f80790222018402e805b001600040608ee11fa23e940f58301041e0c240878b03004613a481b81dd20761b14130825d073e0ec41318ff9207a3e0435987b30d1a1b4c482881f10ea08841af81ad1e3d077602d8b03206e37f46fd871d0a6218f40d581ad03660eac1d28f1f1ff240d420e90cf08f20cec7c040c180c201741198ecb018214bc7d640c180c208cc0ee80c11f4e1f1c7ce83a30f5a3ec2060c1dd00c208cc08e8f9502c201e408880c105f6018402e8ecb03d6016c08780a9004a004c6d38da5035a3bec7d3830d06d23ea415f83431ed6116423c869f083a0d3411c436980c2433c6028f6b1f3e1aac428430d8026018418682bf166d0c361de806100ba3b2c296852b1b4e369403b8fa9052230147cf86ab211a15c45a183631f5e0bfe2c2858b0c090306030823301820bee0d98f9c8183018402e82331d96044403c8161023a3e540ee81070a5a14ac0f5805b035a069c0cd8efb1f4e0bec7d482ff1ed6083413d869f21be3e7c2ba8b4306b608d4155832d058e3eac27f80c1215a073c182c649040d0bfe0308da71b4a0d7c58a8b431f3e15c42bb848309923ebc5f7909685f701e4030805b180a433c7cf90df1ed50afe013801300c22c541af881b1f3d0776030823303663e7415f81dd0f8e3e9a15fc05b00ba0184088823303663b2c0f58da71b4a043c295852d0026008c01381ad167a06ac77d850d1f3d07760b08ba10466018402d805d022204747ca81ad1df63b2c083852d0a560ef417d830503d6369c6d2816100f201dc004800106620cac4298f9f03ba437c7b5829106be13241e58bd9114e02d440f88fc83bb05740af81dc8467047402e805b041e08cc76782bf1dd20c0c3628b0304c2))) (q (q (ReplayFast.packedGroup 6 0x6f436b8f8490431a8c25846d785c206c44108f790966215448188d307121b5a42ac06520f64394799424780ce4392079c155008215d4898847d00ca082c47388e52156096442a907b092e065432b80f3048d2b66457885a918323044594ad1917e124a49cc61d0b25152608d854891b3236488448d389662b9479a46d780ca444c83d86d68a9319342a488d30da9190607c86410925245e34487bf0da523f601e911a91071a4c24b465991fa220c32c891688c7191423181ec9133012c423c69d0959208635a8f848ddb0b9c42345398d7e1f3c37642e19d8e0b8429c8821008a06c40db813f037a3e347c08899127223cc29a49399ef23bdc7c1869d0d363dfc2cb837918c23e2a44ccf791e663dac1c48f7102360b9c56c889915a10b8676382e100da14e44108045027e026c136893895cb1f2436a49399f023dc408d8ae885c306f429c8821036206dc7bc8f331ed63e147c18ef70f923d9489482e0814f029c06e492995b2064c57245399f0224e441080451f0206dc0de89290d3a12bc29c84ac9f1b09d4036809a8b371afc3e590ea8a73188c7c089291ef206c47998535200a1af42ca853922763e0c4a98ef71ed6166c7c64cc395ba064c5784821836e3e044108939124e40142c990cd1f0606dc7bf8e811dee13e42ba8cc2a19b138428f4ae38aea2b8a4a9c5a31f1920864108ec6929f21c42f346d792061b5636b86570da9208687d804b03623e040db8f331d023bdc0318117013e43340aa8039104202545d64821929e254c41088cb0a8d4506351911e9f63163c7d851318c9a175287dd0fb011244c434e8535227f1af437550fba2621a7487d913784ea1b0437550fba1f644c4025869d095a12bc24181b7226d44f632381eca2771af434e87cb0dcd44e631d8654a26f188c29a900509c21d8435e85950a46190c37c86e70e621d4c341871304220b5c2008310a1f744c402590faa26b139405651339b26365c302513192523e02897c4f9092944b634c86eaa257426489248d991b24492894d0851f0d44260329108a24f1ad412148d391a6242a892c68b0da1446e27c881aa1cf1f6c39a87d898c315d41b18c60a19b13b427c84fb1efe3e1c35184aca10309843ec50058be617ec299484781f2211c121492992523e0a800c3031f2b1b1412e49399f0612d47bf49278bd2249a498c6390ec124ae857800e922f245c390492989823e12493c5ed0a6516364aa858c924b01847ca40c7841a031a47ec6b511f9248e35a86d492371ad488d45d980c2176248cc20f21992406241912491eb017488448f38d7a43f23d4c0610f5123c6030909691df019c87348ed89064012060c209018107560e081d483c7070c0f141e9838607a23f7c7dd0fdd0876104821c8437082410d4221841208820ebc1c103ad07460e081d083a707040e9449388fa124a24cc47d093122f61df908083cf070c0f341e583860792123c20b048d090610582408487082c12147f58fbe1fd2459c4bb200121c645e887090cb22f44324829916620a241ec8b31079209e47a8826919f246c467484d9236213244fc927113d213e498884e904724c441148cd92622332457c939115d055e49c8156914324e445048d192322492465c92311a120fe495883e89bf24a426f481992522062332c9010cc9179e47985e6916323c42f348af91da179a427c8ef0bcd137e46584de87ff22c41ff4823915e0ffa0abc84f02ad003e411800e9043208400748199032003a413c827001d20a6414800e9df7083477d4bb98fce2ee210fc691043d209601f88248b5307242d442bf89060afa0b0c48302c1047e360811e82c7072c0b1473f8fce1cfa154c21105511fe63f287f88ffb1f943fe425d841e097212dc20f04b5077e0e381de8477083411d4239841a08e211ac20d046908de10682368957120c25544b1890612c2380c7e90e010d6610983588adf121c2b741ed839207b2256c483095912a624184a883bb190c0ee452b88ca14aa072c7e501c92d162418b4485c33dac7bf86b505c1449628884aca247158c2d75119833200b2320c843117d0b8625d8640848b1ad4105911904890b6e16d840505c140060209000a19f1be438850858d46433a47dc4612109218e43183ff11f622c2890c06d04e20e8288fc4e10a4523f610582e911f9447637c90688c83010432090992001446e3d980852233236436943a1841e0e8246bc93111ad400623e868b2001445e01b8080a22b0784103508ba11611c22c6c7ff0c0a057c2b745878b1a161a24bc47d092d444e1058244a1cb082c35a90e48763044c03f426180e6083c1d88260a22300cc040510f8d661ec436a510d820e00b2885c61d0ca941561059054a2131ad484b51078d161ac43685105823a01fa1d0c6c707413b0e761883c83bb1cbc0ee51038d0e1b42880c11900f5215e0338856a1ff188c2ca50fd850e1baa3d4c3630f521762487c92b121d43ee143814b013543e627086048a731a7413a86ea8a6b14d42fa85388bb30e2c2ec8084908724a442149179246245a87bc2b30d1e13fc86b48ad927222b41ff48a980f622a448c8838a1eb0554879c575008205ca878c7eb17f543be17e841ca12f082c84b50ed8c721952875c7350f29216634c80828b37019c35d88568b2f165c2f5859a8ba305542ba81970ba2216445988ea895f) (ReplayFast.packedGroup 6 0x1ac44ef91031a2b3b0c00549df898e379a4ecc2b3038e13fc34790f717962c445e8891305d2231c24a849902da35cc68a8269097e35fa4e8c40708320b740e581cd13b208344e88db693b3101c20c82dd13b2354c0e581cd13bd354e6b591a31aa535ae15782b31b39356e6ad82eb05ce36ba6adc6030bf217c42ff8d5b05d235aa69fc1cd039246924ecc9d9080e106416e86030396103c2f881cd0392371469f8dc71b1a36cc15b85230a4a120c016820f062636844e782f11aba46962a8810e93b327646db4db39b1a0adc0e581cd13ae13ec27f8dbb1b66120c016820f0cde12b426584c9051e26da4ecc40708320b7430181cb081e17c40e691a51c12276418891af21be14946a382b32366273a8d7c40f080e106416e91a513b20c447048603039617c40e691b1056646bc4e7802d090614948d9c9d709fe368c1738d5ea36334ec6998d3905ce0ac44e751af880e106416e8e09056627724efc9df23552766704840708320b7430185f10a5e148c29789d90566275c8d6c4fb1bf5276629781cb039a276469c82b113ae46a424191ab93ba00b24ecc52f0396073410690df005a46a453149d7839607344eb89d9005946a68d484fb09ee35128d4cd4b09fe37928d3c139021d46960e581cd041e27460168e091a8e0acc4ef49cf839607344e889cf0059468e1588d38a34302ec0eb519f890e16c245cc8a311711bf63f486fd0c094676108820f0621466e31787df0382183c42751958ac6164a1b8c371232946663079197885e02d40eb519188460c748c851958d5208ea18cc7810c7e1ff218ac319081a0c528c9c78103b9464614c82bca31f09241dc51858f2646128c6c63b231711a486851898e920d9a8c3c56b02c546160d383b6875718fc1d540ad89d202b28c1c0af0571460635282368cf319cc33c517f8e7215ba8bed17705ed45ee32183aaa2f31e0c3fe517790de225a8bac4e901fe02b212ac2551dc145ce37c86a10e210cbe14e832f02061cbc2348316a2e30cdc111828aa2df1a8c257516d830a16528b5c23d072945a6451886aa2cf1a9c25651658ace058a8b1c86511b5458616e82d70d4a08e28afc22306e945762b185b0a2b7104c16c51598ac616428abc40d05b145563828b56a2a71dcc0c98396a2a30d24456514f8a06233c430514d85ae452e1508710a293092418842358d3e08d22c5c0b901e20c7c0f4858b228f21344364e39a28e39040338e38a28f017c0308f3aa28b1a5c01d5143809208da89dcd9106c2254a880c05d220144c64228875000144be1f986e6a0ef01bc83b415982b2437a895c07102e144a601a811d124242d2005c00b0101446e31d87fc910715ec441411780e2045a888c35f04353e363558f8c8a9719342a54ec780a63b1a87dc269047143ae32187fca1cb01cc1cf825ea19b014c35483710471432e02884aaa16b1a3401d50558d56015c25850018776242c36a490d8d1a24327d8c4650ff9056e0ad856e8b3f1a34358859f00750ec6018805d0761002e00580009f2b09dc1b682389f1b015c257490d921a01fa7c5d0990929241e48382209f130bc489340c7818e036a7bdc90b077600027bcc69d099224027b5c0551f61240602889009163233c4584f338d72415277bc07f0a8e232c41b4ec784fe1a7c6cbc36b047136461b08d909b2b1a5c24a4d918d2a08826b6c697225d2b460c2837689c7138c3804953a1360f2a483c2e102e513be2ba84ee89bf01cc26f48d989f22ea2376c0650dd900ee01d82af10392116020835f04411bde033838922251bb604f81150dd91b5e35482388c970d3423083b68c83241c36a45d18bd216ca2dbc19d02c5168634f82368b3f300c48286d08a93158c865452780861a5c293835f119220ac11045278aea125a290c35f0eea0f3e84d83ce89df1a5c40e90a7092d137e360869f04be097411c88fb046d0e9e355823886171aac11b42f98c7a438a170d0af10f10b5635a88d883b7018488841958a4217b42934171861e1b148644117861e3e5207dd12b11f903ce0aa819481433b1c079854905c23e0404b81b7037a06c407d8117023609d403686c104be0dfc12e84cd09663e0c7bf8ef71ef23ccc7b8847d008215d43e3806320020be42e88f890b4205c437b80a109de137c56840fb836206f40db82e10126025c079854904ea01b42668f8301f63de20b8ce8102aa365c6ca8d911b260dfc2e889530b3e0e9c20f81db02e213b427b80e105aa3e1a0b8c0410aea124c36b88c50c9642bc2f3817110ca075a07dcf331dee3dfc360825d04be0b8c2598f810a6a0c2c3e385750082018c3208e8102aa365c6c9837f0ba2254c1d380fb108a42ac6b685b7092e05cc7c5868506b605ee3e5817a81f7076c07c80fb013a078406e80db09da10dc18286d68c83027c27c864091cb0d341b94549837a3dac17084b31f023e147c18f7111ca152207ec2a50d0503ee07e800701f53dae079806d04da400429a4f658bf2180c2994f358b1e12c2338c6710e211bfe32281ec85531bfc05282a898c31a3c04f803d056602fc85a849491cf1af434c86e881e703cc7c187c7037a3de2472c7c30f8e3dea079c0f31d8d1b5e2ea90a3092503ce7b582e10dae13347bf8f83096603cc7c048d38c3e195242ac4e10a3903ce0d88f33037a06dc7bc8ef7071203ca36bcec71ed6)) (q (ReplayFast.packedGroup 6 0x17e429d4d118aa223d25c7c8f51b6e154452ccad315be277e18e8acc91eb1c5c003459f800e1be42cf88f50d321c4a4e8c035006234e247ac03b1c090dc602983708b3f00ec70286bd000e1be4203841905ae1a942fc840f0b3e1ff447a811f127f153438848f58832103c398852f0621167e35e8d211b6e001c203841905ae1a940e681cb041a167c37486e7044a00b429785551aae259a2cfc6bd000e1be4203841905ae1a942cf81cd0396437c1068603038e103c2f885ff03921f3c3e5847b0b221c4447a802d127e422437590b90ab6081a49fc1cb038e08e40c486e5149e29645018d2f130523d635e8225171d167e0e681cb21be34841cfcddf097a37fa01dc03b1a4205c62638dfe817b12fc4ef407b906a01ea01dc03b1aa634440b88d47039a072c86f800b0776242c70e91071bcd00ee6a98db7007605c46a3811d006207340e590df000e1a9410681c70df2377c23e868b0a5e358404f805d076220d441990ab107e41ec4218497092a23d407c857109da369417187150d8a09741558225044602f401681891af205a40b6893f04b105c66db8d5302e2351a01dcd111a9a354c4e88db71aa600ec6888d9882e31b2c30185f90be217fc89991290b3e018402e805f1c1a36946b08d85022e05c41cf829493a3072c0e690df1bbe37ec01889d111f900ee018803a9a97048c08e8d4a9aaf046408e8d329aa734446934d198c0617e42984d119b6e072c0e68d531aae344468e90df1a3242d460189050f861b526abc7c31aad34560188d149aaf351c800800b8062002a6a9c7c30daa242c1dd8d21006e002c6a34d258df22cda528c1cb039a2944529802c98c31a8c5f94bfb8396073433f8ed097e7143c2564bd38396073486a4b3b9676081c5e8c3df08f52e3e2a686ea96230dfc89d4007800e36da4e8c8c9107a002a003c0071c11227620381c7082a2c445f98b8f02da2f441f38372800f2744203841905ba001c2ff85f10096011c2c986030a4a01246a382b3113a13fc5f98d79038e2c44203841502da2f44047c1bd06e501f604f8115017d001e6908d47011e2744003807d005e38145e988350a5e44046b04bd38d0e180c0e585f90be217fc0e690ab1806087c89990df1bbe13fc25f849480fb46b430185f10a46001c4e8840708320b746fd82b300ee27645f5807d09a927662628e0480fb015c0178d931c0a00ee85a887b0776002a003c9d100fa2764348803b10f60eec43b8841023a0acc017807b000e46b405f49d980fa1a4401d887b0776023c4e889d9076214bc6b049d993b2101c159841905ba384410a84070be210542ff8dff097a377c02a837b1af216541b2857717a52766348803b10f60eec43b8841023a0acc01789d91ae52fe66fd84c31bfd2766203841905ba276427d82b31bf61af420385f9081e1d9c3e887cb08f61ff45edcc1117ca201c60949d989fe377a03ec08f023a0acc4e8802f080e106416e8603039617c42ff81cd13b2318403e90df00a61a7c114827f0a4a2fec5ed84ff1b96368c030807b106641ec0428df70e6a1f2c2c9876297b7071c5888bd10be217fc6b58bd1081e10546bb8d751a4a2fe43af83c10e6a0ed45ed4d258dca2fac25e8d7c97f717c43018525038e17fc2cc8d2517a22c445fd8bf31a5f1d240b68d829a4b13fc6e58df31aee0d8c5ea407d856601dc017840708320b742f885ff1b160a2c030807d1b3e34bc27684ff1a4a363c37280550b2a0582697c6bd0c0617c469790f10a4a0fcc3b34d2f8c0617c429190f080fb0474159840708320b7430185f10d361f44692807d0a462fda03ec6bd0ece1b9c6c784b30d1e01f424a4d258d7a13fc27d8d8f0ece3e02630c2b31b012766159840708320b745c982691a25244e27f8c609137244c4638494811f2744047889b1a4222760258dde9137101c20c82dd0c0617c42448525113634842f88603091214940248d53113a34e244dc68f005e0ac440e88771222226c6ab8d2f113b13fc0488b8e913743dc6a34327864e015c0258d18864f34740248d8e811f023c17189d1005e226c6a98d130d22207443b889d121e0c9a44dc08f1136243e08e8d4691370b8c0e681cb21be351c70682b3064e226c48790f71bbd023e4ec808f1a27180c2fc85f10bfe44ca047c6911a8e023c4ec8e0d0de6354c0e681c9043e21dc488889d0e162f2c27d8da11a4a36746894da19a8e276470686f31aa61a4410f887712222274384811d065204746a986030bf214c4203841905ba2b342ab88131811367609e810e9b1b01847994d81880e106416e8b92811f101c20c82dd13a227647068d53011e34e4348804b0de600bc40e887712221c2c8d48d7f1a660bac0488b889aff07340e491a6811f17c430189d100961494203841905ba276470686f31aa607340e4808f0d22087c43b8911113a43dc38591a91796469c6af4bcb85d60454193408f809607340e48d8f09fe2f2c5c782eb011e043c6ac4d73817e001c03d49d993a2101c20c82dd0c06072c0e385f10bfe073486f80530a4a27646f88d571b0213fc1598b11171e08a45e88d6b82da164c5f949d98be2180c0e681cb21be14944e8840708320b744ec8d4705662e4a4ecc053009207340e590df005e08a46a382b313b2347408e8d6b1b460ba435c8061064e21fc1214d6b839a072c86f82691bda) (ReplayFast.packedGroup 6 0xec4e8817100fe20d46018e051b6e22740608d9282e305c470242f18d723ccc12182f11ab9293e2878b44946336a41738d6484b710642078071062e096a4eac04f13a9280e3f98cfe93db06240df49d780ae260a4eac6a505a608da4e9c13f010e001a4e7c4d1013526f628b8bd8934b01a42994983858e46024bdc8c9107a0002483c69506ca241a4abc69f04f61baa4a8c0431b2a2324415881c929301442888bd8928f106420381c7039a0374070804f05b124ae0a180450135248634b80431242207247ec603038e17c40e680e101b6014428e46ed82622f6232ec06100fd03ee25b80fa8b3f3e5411c852786d6165224fc63503d10dc65678aba811f11b41034083925605ca023c7810b5d00ee6a38db7023a34846db800700d2351c08a8d60800f0dc401d8047000e0c9c04c808e808f001c01d8371064e023c2038419008e0b5c1128bd3044e08345fd80830e1a1a0c13e828104ce088c0e385f9081e10542ff81c9036206dc85f8169076616c45278983134a280c5098a5102da064c6b74047800e00ec1b88327011e072c0e68047041a0124133828104fa00b424f81c70bf2103c20a85ff039206c40b483b30b6227544c189a51426294405a81931a6d127e19381cb039a05340b48950808f001c01d8371064e023c6db81cb039a1974023849f029a251c4a48956808f149c01e8db700760dc400383270cba020c0238d1309da45141578877108201f42cf4047839617fc0e6814d12a22b2c023849f055e42fc6b88ae31b311976293800700760dc4193808f1b6e072c0e681150cba1bb415789d313aa255a376c4190396103c0e68d591afe14bc189820f0122295c016465d8a4e36dc08a859f80760dc40038327011e19746b38d5f037a06c40db859e8cbb10642078d7f0a5e0c4c13a81688b3f001c01d8371064e17fc04190bf1af215d40b4800700760dc4193808f1b6e103c20a82750766361444e8dcf1b4a0e245ee45278106001c01d8371064e023c20381c7081e07246a28d39029a353429384bb1aa20a242a78b3a8a4f35346a281bd036e350c2938d3481070dc4003803b01060c9c048808e82d3377c70284bb1bfd020e0e581cd010619b4337802c8107001c01d8371064e023c20c81cb080e07342cf802d0cf6020c14081688107351c0e681cb0b3e00b4003803b06e20c9c0478db70cba020c3768267113a23f24bbc46f146123f60e3897713ae02dc0a689488ddb10640e3840f062635fc6ad897b139e02ec4f6465d9a8e001c01d8371064e023c6db8419080e0aac16b82671c0a1064207865d062635fc6d28d611c1a442443f8bca8cbb14bc6d28d610d6a1bb22cfc0070832101c106867d02d10c9e351804b09962fca047c371007636dc20c8407081e023c106820f05ae26dc19382af0b3e35fc29783128b3f083c69d840f233a34cc17389b8864f071c4ba820d1a7202ec05a89bd0aa22512047c407083200ec32e804905ae167c1b88db7064e011c01781c7029a023c69a8d771afa0abc85a84bb157e2c0443d80b7118e3652047c5ff0be2011c2c98049011e127c1578d4d097615d40498baa811f101c0e3841517222c040b6808f17150c9e023804900ee071c2f885ff064e34e46b8814d1b32164c2ba8b91160e02d4563465d839607344e2802c8b3f38141b8803b000e180c20c85f9081e1a6426786eb0d7a1b041898d7f0a750dc66fd803b06e2083c32e8db71a8e167c13a826711f9255e048802c91fb381430185f90be217fc6ef88fd119220ac85a91328b3f0dc42cf8d1891eb045c299459f822e3d9224fc59f1a890dc62038419093e0b5c6fd8db706e2351c44e81211599227630185f90be217fc6a382af226521666b482e71b5519760e581cd0906012c016459f855e363a24fcdfb039a072c86f86030be2147c106803b009200b401d8db71a8e377c09084f912ae04d46d28419081e0c446b082e713d90dc601d86030bf204d4299416985ae1c5201dc59f1bf6001c01d859f1c0a180c20c81cb080e17e40e6816909da14c442c82d721be351c27c8dde82d305a4690421b87ce0a2a0b4c59f17f2351c6db803106e223d46ef816906e2101c20c821505ae086c4eb8beb00aa127c44e8d788437120c2038419042a0b5c0e581cd2356101c20c821505ae36dc018859f1a96071c02a849d094a2c3c5f68d7902da000443a821a86e3180c2fc85f10bfe44cc0188db70b3e352c01d8e050c06072c2f881cd21be147c1b882691b4a018477b4371839a072c86f8d3e82d33444419907b106a36dc15780310b3e001c01d8e051aa642ac15782ab0c06072c0e385f1039a364c86f851f1bbe216423e84951c1a19743498f331c2236941b882691af22c1405981689aa7167c01d8e050c06072c2f881cd00c236946c990df04d2147c69fc4d3175134466db859f1a9600020b4d0ab04b205a424948f5897223d25c7c655167711ec1034b1580fe2c5479948f5a28a429c6b6459f8076381447a859f1a5d243e01880371a8923d60e681cb080e106447a82d721be001c34c859f038e103c0e4813d021e0c4c360811f04d2154c59d86e891eb36dc690890f0b3e23d42a68db70832103c5c78313062e04f408f8d471b260abc5664b8f8b3e23d46db8407081e34fc5c78d111aa6356c8628ac09aa7101c20786c104ba09cc23d4d2f8c06)))) (q (q (q (ReplayFast.packedGroup 6 0xbca1d8c06d04da026a1cdc04904f2260a1ccc04f05a608ea187c50b0a321812175c1311f5d096e1cd83fb0731093e02a8f3482e31b1c12f41698c4613842a441338d4240ea07cc6b30f4a1b4a07bc54d0ec103063de86d280bb01bc0d5405b80b6017469040a187da0a2a02ec9d302e207340e380a1000e036c1558e0917b2146c276813300ba12cc1278d128143022c02ecdb70142001c01d840f00da1064034831101820174704885901ee022456240f782d20c9c07b84c11bfd03060448ac080bb02840038e0905d60172050c1711c120304099908501f22f4c03480a104b605a435e8d2e84b707340e380db05562f64276824f84b6377a07cce0902e2421412780f885e306f414640f997b238240e681c701b60aac276813302d203e46cd8ded04b71a5c4a8424f9c1205c40608bd9039a071c06d870f0dd60a2420381c70bf2103c2f881c9171d05c60088045000d04ce0e381cd05a6036a07cc1c7039a037427680db0556344c34689511bbd03de5188dba81c711bc52040c1828626f205ec0430d2e207202ec6030bf201a429d405b9c1202f4060805b073e093c5fc405b9c1202f4060817101f2093c6db8ddf00ba001c01d805b00fe20cc83d80e300e23694799852f1c19038e2fc85f10c0617fc70480bd018205c41278ddf00ba351c6db80f90076001c02d807f106a300c8a2913310721c7c419907b0d320ec470682f11b4a1b0413490fb04b61ba41ad837f07aa1e841e58dce80bb38240e381cd0a2e26f409980e302223584169805d01ee364a0b8c6030bf214c470480bd0a9605c42838d931b6e030434c86f9061e377c28d8710861f37ec091830f01ed05c66db8dfb0246152c0608e09017a1a6420381c7081e07346d280610cb2083410a89d505a605c413f80e3006e373c276807f106a20cc855907b092a3ccc04286931c1a385470886f90d7a1cd4237868308f6290232ccda500c236dc6fd81230a9603047048d9301ee377c28d86ed1ec903de01a807f106a42ac0e381cd124203dc6ca454b9b6e001c01d8dfb0a96016c70480bd0d32351c018807f106641ec7b280711b4a3ccc8678e0c8763001c1d882ea8a9713b4003805b0076351c6ff803100fe20dc465854a81f300d401b81c7039a093c4878d8f0a2e03e2283c26913a913be0108b9887631a6437c86030bf224fc29942eb803e008434c8419081e1be435e86830dd61b9c1d8873105d614bc1258310876317e4207850685d7180c2fc8731021614ca127c4c918c103de2768658818336dc0088007009e013402880bd0832103c06086c101ee093c175831704ba09cc6ef8d791b2635846e78697023244c2175ce0901ee093c0088007009e0134028802f0c06071c2fc81310a62145c07082ab1bbe35e46c984ef1bfd093e008800700a20e7a07bce0901ee02f2060c0c11b4903de00880f7000d0306008800700a20e7c70480bd0d32030411e802f0022093c6b08061023201fc419907b1e663832127c419081e0c4c00381cd03923464099810e81ef1a64060c6f90e22035c38940bf8d2e211205ece09017e03042599085017a3812060c0c11c09032e35a86d0818302fc70480f71b6e093c70481c7039a032c38a80c1022203744de80db07620aac16988c905d63e02060c715019603021d8c4ed14a20ec2060ce09038e07346fd8517137a04cc0718d6105560b4c02e8d9300fe21d406047158196048c38a883500fe0c3e02d805d061e04c46b047159c12180c0e385f90be217fc0e690ab18061c546ef881b09da038c15582d311391c5629e80771c12136484240cb9c121be4008805101961c5427680cd0f6e42ac5288dde8197013c00886030bf217c42ff82ab01961edc601889d818244ca3dbc30f106a01fc08c81231ac214bc6fd430f839a0724030805d1b4a3584187810e8e2b013c0268051038e03840888715106a000238ace0918061edc6bb8d8f0d1a088438a83650d4237ca3dbd0ab1af222cc6ff42eb9056030207bc0bf01ee36dc08881231c12071c7068dfb0a2e26f44a480e1005e013c6ef82ab1b26441c5ff80c081ef02fc07b820f05d6383435887b710873dec88347b79c12072c0e68ddf09060144016817100b6243232cc2ab01c50ec628b851b1bc90bae704824f805e00dc01a81718c06071c2fc85f10bfe073489981711bbd03de07b8db682e3146c07cc2d301c503de6d28e0d0d6a018417486591e6502fe00380bf00e2369400380bf00e203dc0b880f9049e00c46a3424f800e016c01d807f106641ec8938e0d05d236da07cc00700b600ec6e08d511b5638940188b1481ef02fc2978e0501f200ec85d80bf01f2382437c800700de01c402d801f004200ec30185f90be217fc6db8d471b4a36148948fa52266385435286c301ee1a0a07cc9d91bf503de7028d471b4a36146fd8031098a01fc41983bb20f6242c7d286d51c2a1edc39a8e10817f001c02d80210076382444e86a51c0a36dc6b08d47013e00c455d83b1106a20cc41f907b108644246d280731b0a03dc07c82e305d6383437c86c5166e02fc12786f900b6180c2fc85ff0a66274438885b90aa2153449440bf9c121a9400386f9002200ec11b82ab017e13b43884abb898a37ec25984bf149e377a528c68b0929274637c86030bf21cc438885330a9a1e343c58551125203da44ec00700b6) (ReplayFast.packedGroup 6 0x1c3428b851b036e0a5426986c121921b9c3aa84ee9bcb42f400d90c9036e1b0414a4d438ad21dec3aa8d429b8f11d45ff840b1b8e2ef26e5cd131a09371e21d8223051637160db837288eb11d45ff4dc1887605f428545f98bfe17e42d84d9f869a0eca5ffcdc11b3e2ffc6814dc187c6367a49ac9350fdd36ee0d8828a9b6f041437f4d9f9b3e36ce6c98cb29b3f367c21d847a9b4b10ec6d24daf89c214ea054c0a90f3a0b726d5c63d0a6136a620982d69a5f18f46974da5845e1a6c1ba4da380d2026c009810e9b431c748bd41258f4a2bb40924d9f9b3e2ef2346c6430e3e1a348684d619ac221126cfcd93066a32ca6cec34d0f060ed212dc23d04b5366e3b487f49b3308bc3db439da2d20e726cac295051a01b473b4d9388da0ff26c7cbd31b171e0c4224bcb8c4a2f2a6c2d0050b6136060b28d8097a72f4c6814d8396861d3a0f6c64708d607b26c0c0af03a1246648c8b4c9aff1d6c0c283789afb1da46bcc71d0fe90b7e21d82df06e535de7948d049a7f1d641158378854b0a9469f4d2f9a5e16c26bac38f0bc207a247ec1dd11fa1b1c1894919884a322466c8771888a422c32c41ed923207b43b84d73816e41b21fec3fd1a0535c642e865919b135a6212865897f318540eb43fd97f20ff26adc1ab037d352e37287da87fb352c1fe45258bd617ec2924645834219126a7c4ff1fe10ff61fe830c9a731fa4150841c9a6b10ec117875906e90e3e0e1907111220e3c4564d138c6a344a0cfc19f2231224e034809a87fb34d41fe48318f0643aa1fec11107fa0d045d584271a32353c5e98c4319122ddc604866903860a644188d3902fa35a443488931aa21e046ad4d69887a1f74446882301720d1c6b48cd89063109c3ee885b10ba20c444888b70a0d353e08883fd068211ac3238bd301ca211411981ed0d862ef46a7822b0dc20a3269ccc09161e2d3269ac4650c8645e45e946698cd2310a285c0d91a690ff6321811106b6142c5e9871f07fa05f469c872306121c342ae90689a7310ec6b68d7115210ff61fe80e50e521c8c235843b03921f948478bd31ae605dc0c08d39152a04126b9cd6d04662a426b8c3511adf1d541bb4d6d845e1d641bc4d6b8c8643426b4c3730c4e08548c181de905f20bc4364d678e061fba084c7030611041608481049acb20446224d6186120eb26afc22305190ff60888206872b0ff417783949abb114c0f44d5b889a03c40f182f307220e247e2410b821644326abc0f108a62e626a9d191186f223c4304b1981ce146212ecb190cb230da039c07304b92fce3118bf28a17142c5e9466981e22dda285cd4b1a6e31a418686690a150416082802c9233098448c80710a3135466218b77191233cc0788d1097570c84621450b80f2346407284270fba310c5bb8c890642070c0788bab0ed21e046798633032607a4436886b20e221bc44a88a3116a142c1ce8bbd047a1b9404c85070522088c6044baba13a2ef2334cd3718d219a418641eda256246403981ec8cd33544336866f0cd21d645d54d519aa21b945de4d518fb61d543ec86c31a9f1c8c5484d4b9e520c3207ec413080a106407e4d4781320a526a2c66f0cda104c20282a306ee0dd402981770059350e1a8873e846f0dd41bb8053046d2a465488a950d0508ce1a88755046534fe27387009a770d3c0164d398c8e06b40f64d3797fe31a21c7c2f3071e078a69ac62703bd1e460c28bea8f1b1e443c64d2f8bf614c247ec3131a5e0c5a301c5f10c0623f429140fda11e03f420e4d19888e34621d0c071074134be038825e84b745a412d4d19888a3082689c0f103d134460c981e299ff0b7c1bd4c61a0e611c25ffcbf919652fee32187f897f30fac5e94bf3893614725f6c32318112fae24d859697a7204468047718c8e11ac3b84bcb830e077a395c72b0d051e363c6868281731c1405c44e38542138a5d5c7db0faa1b7c1d64b998c6607a25c8c54d0a592e3e0c98b8b8c66079a59dc1850b2d2c561158294961f186c8cb42578d060af412b83b485bf104c16f4b0785b60b7c14e8342857b1df43c38682817302e415e4b0585ee224445a4b0181322b8e1118294959f18f429b458b88a6162a063c057018d2b2e2679136958f1ad488144df84d2137a16ac4b705a9230625d88c0921f138448748758c5a21d2562c6b120ad03e634480f893bf0c844ef4abb88ca4612489c115122528c621d915e83b7131c0ed49d9807e44424e8c0611f110716032909682af07140ab4929885e274234bc6390d2d1e9621987a48e3f190c38f48838082220a322c64512510e663528398849f1a9c127430b80ae0c2a44cc4cd1131274e02b8efa93a318648d049bd8c32422c8d0498384923b824a8c63b1f612526211832308e124fe30a91968cb3186432c492988ce04340f649218eb61652487d1410a3d118e6a78d4d0c0906a60d4846287470e8c0f3490d83d2451c095489d8a6e17b432a4083813e00e404148758b76421a42cc46122912116323846b0ff920e62f485f3106f1d6c8b6481b8826100c11182d88f6f10ec8ad83748f4b186c0eb471f8e521dfc3fc47158f021f52376c0711ced1a5e30f854f0ca91a4e02a858722dd1a3639186828cb302dc0eb454b88be325a1d6c77f07591466235913c8a170ff422283fb08e1141e222831d053211c41ff83fb8702)) (q (ReplayFast.packedGroup 6 0xaa487c4c6d877e11c2635c08f16f6362c7d84c218e5e0e525bdcbbd011e04345a7c437066a303249dc44d22a123b606b82d68e7f117c610473d88562e3c84f91008adb1cf42b583588a2f0fc423d408f811e2ef21cac32b0492118484a435d8ada1cfa047c08f06190cee011801501b9023e047810d02cf10dc0b3408f977a372c086835d011e0cec684408f8a2e0444476808f072923b61fe8c6b18d90e565a78b7b038210ac19d8cb51a0e2de421b83350c6a344c434886b10de228c49d83951306322a1cac7df06920f043b68823072a1fd21aecd0521aa372c0868c43022235f41038b4d08560d745bd8b771a2635c4434435d866a10dc1f7847b081a23b45c78ce70c46340c5c78ce716f62ddc6898869125e10ac3ef861b0f4a420c1ae80af02ca3bdc16e90751acf1c0c3a087ee86bb24bc215861b21060d741b18d669def2dec5bb8d1310d6228c6448cf30692454a476cb7b10b641c44764d7d822235f41034ee18642246648c8c889d13160c3a08d4a9c4b0834107828c86bb0704216885d0f4a420c057835d224d1bfe29786fe9c2b2eac6594dcb83e60c321b3c16d06cd35f621b8335130535e602280dc99ef199c3984b4f969e2d4248cc3bf1231336e1df8c8882cf116c19890c482af059c0ab4c4588b60cc4610c3ef08f530361f68e24930711641ebc3d708f523b66898b76913f23b40ca43c588e20f141df8c451b163082086c10d1a050c5e22b86350662116c12483d7062e21bc49d847b080610141da8d7d062504360868b4c8bb71b94149431787ae0cc422b8635093e079c073818b0333260c42c410d981204345de8199062e3ca4621831f1ded0c5e6e58b77061a310c198831707de0cea18bc45b08f6101464485db089e2c3c42d893720e2341431a849f03ce039c1c68d79062d176e587885b20e2119c679863d21aa0d2442f889f0866440468285db0316113c4509071093e039c6738311227a40222edc44f114241c41c981e3047a039c1884199821a176c0cc4bed86260f6c4c1c4131305176e29585db1e52310a418c4651061176e7708b7683332c3c42d810d177a372c5bb8c43061a0f5c2309071066211ec2018405130621640c580e703ca127c31981a719ed04360cc8c0d03e632d45a8830d17a60c8c21781c107fa31b46c58c8b06920efc2228e15137a22d445b8cdb10ba465c2ed88ad05320434623444186a6260a0ccc1f3177a2d347d883f303324352154c5670aca0d620ccd14107fa11040e48111061a11ac07288450ef206641548c89077e32ca154c7e5211e2fb41548c43191230241a48433022202d45878e8910be217485a889f116e1cac37091011c2a328c87d87da9c2b11144a4419983320d02154cbed02220b8c1a08c0905c602d474482a9083a0d1c70a8c88a283362c186513d8ed245aa635c80318d50e961d28310a26f0b6402791338d3e08e25dcc753177144c63c481a70b6944a60278238a24f0b7414b8822a2331c0c0ca5111854617ec296510d834e18f480448b9917222f2880c16d231143ee3ab87530e5543c634d8764917322e42384db38eae1f6a5c7c42b0c2a05b40ea4467889e2e3a0ccc4671b66039442283070e7614640cc8358a1df1afc3cf43a780ae0e9a86dc1930c660e5c8b481e69c2b0a642188b0f089a1f7470a4367a13e0d9a86ac3fd18d142f63ab8682926b186c21989350f491b5e16e82d9009e1b5a3a8c487090616423a6c7510cb61d3285dc42305751cae392872aa1731bec29d4e999d2e1f0c74c50b5804e006406d50a18c6a115c0f35097808a0ec224fc457093d379643288e29b6707243f290ef01c911ce3828cd8821b191c086872f1b5d0ff66d983fd08e60cc45de4d858d3e1a6c1bc4d378c7a36125f6cbed19650ff684b8de506b60ff469b8cb4a12f0f8c6f242a3893642fa056c2a30159422e2738548a10f3f047b782b71d114216352871284af0d343ac875504ad41ce3f490a0a0771c9c39686829bcb36cc2398b53886a37925a7cb4f10062d4a800c04d009e0de212fc31706221b1412f4fb197a632ca7d7c62321b535966b28c469633062c58c4d659aca30aa239c47307c636ca7cac56b0c09145e28b8c469f1311948bc447388e60ff42398cb291af233446b85030bc615f2239c1f908e50ffe43783fe9e6b1c748be4efb8f060eda77bcf3516ed11ce2398db29577188c28e447383e63bec5bb8c431dee340c239834d15762d34770cb0f10b641c46ab8cf288e711cc7708b4d1e6b10c43ee845301e20a64587885b071e322277dc473181109ae13580809def11cc6818dcb98122dec5bb8b4d161e216c8388dca9dc30c7c6044c37986e0ae21fdc86910da208c44a83fa9da31da43ec4ec3835a0dca49ac8651269389622f847a96f7114c22a8b7a9c3b1f643ae4e158382218a1c1c383115938462f485929c1b17f42f785929bf7216c22a90711a2537de2b083a38c660e8a6f9c29d06560b625fcc42517f137c63ce801117dd0956206821104661a320d1c1a304a9379622d847a9b8f06dc1454d93a2ae11ea624c45b065a11ea5ffc0b703a505c62da806d02e1146e219865888e72ffc239845b08d20c3223ac433210511ce6c98cb317fe11cc23a45179892200c622447597fe1164206840b0876044423a8dc7177a088c8448a3105b20dcc35082231bca) (ReplayFast.packedGroup 6 0x364a19fc151028a0652156c7cb0f9e1b7c34f86990d3a1b848a281490d0a2ef419f8bb70f961a6434e91450dc21f3c36f869f02922eb475d9149091e13b423686850ed21e844028bc50f061e045d08bbb055a1d243f58f8f201e0f3c11042ad8ac218b430687dd0d321a7c34290651c3e3e4480887ed105621dc48883870b02235445783830dea0ab4385438782ca0d7c6c28b9a8707237443a8387070520ae2b080bf044202f42c08349055a235446e88ad070e21d219fcbad177a3aec8a484ed0ae2188c2c885fb157620145e290a720ca3e440218499119220ac05e82ab05620cfc7f450a78fd63e3c80780431b22429c24c4ebb8b8a16fc5db9141177505261018bad177a05242df8bbb0f0220145e24149976645445db9149175a2ef429f8805178a117c8a987050fd613fc5c9905b1d7610dc2ae814908f5454e8328f8f201e0d846bf8b9aa2a32ecc5d68bbd091617148a4d0310fd640ba738ce710fd639ca5a1cb430e9945163708bc2a2872384327507f8c3e41fc32a51418c46456219fcf290aa20cfa89ec61d20e9445623a90ad03cd425e1a683d315a11fee23487fa9b3b1ca432185309a23192488a4c1d885607525ffc3d51b392f9e30c8bfe912f0fcc6a54727884a2f9a220c44f1a210d761ed84408283050484b40ad820e02b21abc35706b90a9639382a48833106402d8703080e0b7201ac0351f01141e44b8506937b10bc4de445188a230726ccc69b1b31449e2258447088a30a272cd083206a396425b8e6ea20310bc0eb4be7885e2f9a6bfc3eb1afd356e00a80111ab52f5e4948bd6869f05dc1a750db8d4e12c26aec0f11ab9363e31e85b0996317cc6c74ca9995216ec6584b8997123f7a153c2a70e012c3658684aa97132e2477750d9a106397286ac5fb0bda1652800d00117dd43162fb86010a612f9e2198be6979710f45e550bd8ace06aa85ac42503ad420e841903ea13f3974841c4bf2031326e305860919350d3e2b5834e9d670ac41578eb29f2f2d1425482bf0d4e0de277bc69d095d3bce306860919512cfe307860b0c122cfa586c05716193b2e2f48eca9db3083476c4b5d96ba24a457d40cd819a00b22dbc6a522850d3e1a785b69dd3012c2564ee1802600440874b498c1a183c3048b489a9f353c8054ed9841e0a2a76bc6a309513b5643381e69abf01244494cff830205dc0824b0d8876014402a8cfe958702dc5864abf957e2b0a69dc60d0c16327a5cad08f1a7610725c6c3e71abd2e2608c811b1cd12b0e5ca8ac317192afe5c48abe9d9717b42984c9980de01a40df421b8446086a64acc95194e171464c4e159f2e0e247a24dcb8d72215a64ac5cb0b8e3252561c31f1585363e2fd853a958323742d24abf957e2b025c4c32306422e2255fc31d157d35f65c78d71a15a119a176c45303860bb26b0c7532179228627080d10aa243621c9c8510d7a3ba21b3c74706cd0bb683888a1115a078c17683929aa30b2c5794c0d859607fc5794397869222e2165cbbd011f0b2c18d808f072e3ca470a843918190f5e21c83d69a0b117c87549198d521d7a165c2cb011e07e47d84669a00e1eec82d44ef89de1eec3e38ef289df3b543dc8ed887fb0ff476b87c31da90ff63e38eca87ef3414277868285970e5c79482ca875312f476e42cb859635c433442cb875235f41f983970fb21b6c37082cb0c7e1c8c4768a90859735c41658d611912310c2268d7d0e3a0ff46a8886d20e2225445a82f707ee32cc48c84709aa33224621844d1aa10176011805c9afb0e5c5fd83a9872e1e046b08d71191233cc1d4819316ed0ea61658d6119121da41fe83a89a7f0fa469f4d7183de023a1d4ccb31a06109c6b8415d875205726b8ccb318d20f1622283c48047008c00e810e89df13bc013810e9acb1a9c3b24d6190620e5a68cc28d05160264373473b86c20d7c78443d987b211ea0aec15d06b108a61f3822901220a2a1acc73b06b1344e1a48d09889e436a57ec1c103862bf266dc5eb1e9d11060cd844098d71d6c568450b887e142a5e8c45b065a145a5d5c0f112192dee22a8d1294db11645e84a1986920d9a48cccdb18d123b63bd85690b5d22f6172839291730a642148822913f10b43f744738c7a14ea069c0d303bd0e5e18682cb83f2023a164cd0308e63022161c22511d904361df8c60811f023c7948bbd021a2d3212ec3dd076904365bd8111040e43540478b7b021a32cc5d58d8f17a60fcc64483bf1f7104361fe8c6906362dec635810d123232ca086c25d021a0b2c16182c90636023c200841f113e2f4c6c581ed1a320e5a1e2c3bf11710e5e6c583971432285c1e243978c8e1ff43b490d106920efc23888b5116e228442e8397171e062c37f911f032a188c2418a6d0789227e12e810d05960b0c164808f08022dec63581ed1f6228dc51c83c587e6191c86887fd0d861c8c6b086e1052206c43ed86ff113d097612e8b4c852f089c146425d96f6044410388bd16f6023c1fe829718d21094684825d10ba22dc6b28d8b1a322eac1e24d099b1e3b8214bd0d51886023c45e8c6b07fa0c8468c8425191231b445a88b71122228442e8b8f052e339a683c6a50e210d9e2158367171d3416012801f021d22f65bd8cb285531e0480442978c461134323846b03921f9407288450e3a1da445e818b0a32039c17b8297083a))) (q (q (ReplayFast.packedGroup 6 0x232c482870700fe1b540198ddb0f923882019c7430e8a00ca03fcdc30246151a019c5ef0bfa164463140039b4e2b940018d22805f1f9c03f4003806641ec481888707762204855802f0d6a000c13b87e70182032c1b689190f42074c70140cb819603e2060c0c103b63aec030865b048a37d43de8dea8cb71ad436741db8fce0db43548765123215c43d081db0bb31a2c25f90b283b737ac0e9c4c7124503063f380c10d0e032c1b689190f421b5425984c7149e386a060c6b50fce03041b68c871231030635a81d3149e384c70184b30181074e0e984b3158e382a0e9c6ab083610242f785fd1f1a24042ca82dd03b503e66fe84c50da100ce0178a150065032e3448e12806700bc001803303a600dc07c403380c200bc01980cb12160eec12281d38066378a0acc86503a5032e75d80ca81f31a2c3f3836d0d521d9448c85710f42125c84c86d28067000c13b8db9006601847998e0e8067176401780031f1e1b0c88487e71ac6385c6fe8fa50246361c01983bb121603e436a8e130f4201fe1b68918806701bc0308d9300fe352401980a302b235ea1b5c36b1c1d17660308f331f1e00bc001827f0bb21b0c70745d9a2123e3c364836b8a5e358a0edc36b13a500be001827f1c0d000e0178e071ba209ec00186db0d7e1af420b8411076a17dc2fe8e170b5e1daa001c20d0d3e09ec1638dd100062b943f487e71f1e1a0c6f18037214e1f9c3f2865b0bb2076c6dc465b9b4e385c5cf88870776434a2ecc795034e1e5a163cae51a45076e20484110dca031e23d8976805f2b9469180c71bc6076c25f868b006e369c369890b077600bc70141db8f8a3742063cae51a462b943658293018e021470540c78d0e374457286cb05263e3c35780031b4e0b1c70b86c31c1e1764481890b20f60eec4e88d6300de380c26381db001600046bd8d4902220b1405180c68bb3285456342c78f6620ec5cf402f898e434a001cdd1142609ec70380031426196c04282c70d0e00bc6d642c78f661acc367890320f62e7c6d340858fd21e62017c061010a41ec481888707761ecc35985d906b6285448d80810016415c342802f04760b1c1628d548cb709ec5728d2d1a36345c7d2907b12062214468838b0f661ad457286cf0cb61ddc2d18d288f330b1c8424245897e445a001ca1304f6105c20883b315ca1e647c790a71c721f9c3f28d87000634b468d8d311a3e0e243cb868b0f420912001cd871b4e0e2400182471c0d000e3f387e5110a221c1be83bb000602042ce80370f3e37e23cccda70f321b0c70b479995ca38e4509827b082e10441d986c90f320e246c347998bee17f42d886af222641ec481827b0fca1e643d08ae51c0e383c5d88a239a4628562638e029427105c20883b315ca106c2fb87e50bfa0834149869f201e284c36d86bd062616e450a8ddd1b6237246c48e2d07120ba46128c27100630a250ac411082e0ecc6e8876b8836104418987e51b72369c707838b05d2309460f876b1851284e106841708220ecc57282930d3e403c3f487e71f1e1a0c20b84110766429c50986e51ba2369c2fb85fd0b72361c3f28389145a2854511876b1c2d284e2fb85fd0b72105c20883b30fca284c5298a5b0ee637746d883891b11429e7018de3097a348a807c7e90fce17dc3f286bf0f3e467c3414ae584ce09e413e81b115ca105c20883b308361f9c2fb87e50bfa16c43cf86c3062637446dc8da71b0e383c1c490a6990f1e843674ae58362403c572827d04ce0a042fb85fd0b723e4420b8411076612cc8528e031f1a37446d38d871c2e1ec41c485a310ae321c6bd858f0fad43de3e287ab1bb91ec63d887c91bb9429e1748c22a14b380c25d8de2a01f0a047034ae58502381c572907b04fa06c480786b51b0e1bdc6e8500f84ce369a6eac7b30f623752572c90304fa099c1408ae51c0d3e3e3f487e7041a120c355868295cb3e3c5728f91224a378a7c8c6b51b4d2b963f487e7041a120c35586830d86380c572910f1bb93e3e6e88e0f17621f247014ebb8d161a246fa4e539f1a156482a4e4d80da09c404d4e1f80da0124133809a93ff1a9c89e46d38d6a1b4a176c44908420d2423882ed11690e9620983a4923b1bbc0a486bf0dd523be22f87fc914b1384852474f8bd245721e5c389079622943a7907b11dd1d3e45388a5123a41ec3a7487f871227fa0f5c13d03d60172192c87f0649364e01891049b0b0b141854b43899e43f244dc4ff007a226c87b474f8e9e198437b4abb808615cc1b08b431b2123761b0902a855b3fec7f784bd1c99052637086df175a1f2c34f869d0dc2052434c9145055a36148a48ba715762eec2de88dc9b0b361424586e1029245145d38bb310261a5c5de4abb8f022aea6c2c69f0dc20ab446ecd7f176d0ab63708b9b0dbe1b845d68d930f961a742cb87cf0d321b840a49145174e23746c28ba1077e0ab43f58ff5097a06dc7294d858dc205245d38d85228923763708149174e23748a24d938dc205248a28ba7176e1d2446ecd8517420efc46e4d858f062aee4038bc491bb1f2c3e79002855b0ab480748d58bf617b42c8482b98021c1466a47ed8c6e4572385c61d0b221bd62f98654879f0f3c574853f15d50f3e2a2854319890e1e4028cee855b1fac80841498dc21a7434c869f0dbe1f3c3e5914502921a5c1564383886e) (ReplayFast.packedGroup 6 0x400183a70a7a002482a807d005e1d6c3ed402f800614f4004905500fa3e3c01b86c3005e340457a854319b900be87b802f1c51032e03b80c78a7a000c7c780c70d7a00da063c4d90195030602990fe80fb000c3558057000217bc2fe859e807b014c2ca40378a7a4312001c03d00ee000c29e80c1001600046f1803709aa01f470589d511b2352203ecde3006e000c29e803d00ee1354060800b000213dc5d44037807a378c01b80030a7a0304005820d0d3e01f4705868f09ee12544618911018e0aac86b80f91c1d031e6f1800300fa382c27b803d006e002c3478495117e41ec34f847d00021fa43f3820d046a168400c86830d7e1b040638e171b4e384c5cf836d1ba100f6001853d0182083401e869f1bc601f470584f7218a03e63f487e70d7a298c341403d800614f40008d23009200f407c814b139d03e6001853d0c0217dc4d2403d8006378c703807d1c1613dc024853d0182002c00084170bfa08346dc80f91a9203ec6d382d5137e358c034803c81f7000c29e90c50002000c29e826481f31a2c44d891301f2383c08b8d6281f33e4407d407d800614f406081ea80bf000430085f70bde17f4122403d825e028c5f7802d02ea06c40b1400380be37f401e800b0fd21f9c2f785fd041a378c703847d0d1e1a7c0018ec700fa35ec2cc8e13110615ec45f80c702de1a0a063c6af0d7a1afc3608e0f1c2e369c3798733041641e2001c0010822105c6e88e03018e03e435f86c10db2385c6d383b50f6a000a07cc69f00021fa43f3820d0245031e34f800b00021fa43f3820d018e26ec34140c79ba2104420b86bf0d82385c0e98da680bf378c6fe80c7001600042f785fd00be374470187c90daa241485588b31af64334709859101f1017e03e803d0d0e002c6918e1300be42ac4828e030f7a1b343598f912242385a063c0770d96002c00084d7175902163de87c91bb501f600087e703b5017e6f1800b05f6384c44181bb1af500f66f18e0b000227546a4803d00be381c03e8e0f0016441c48290ab14a213b40f5407d8002031c69185b7055627546a4803d00be381c0428db9001607ac2768a51118642ac420890500fa358c08b8f912249031e00089d51a9200f402f8e07010a36e4352800b0fce047406391071c1e07ac08f84ed1b4e2944484865c823f34942a689ba818f00044ea8d490016345202fc0851b7200044ea8d490d4a002c3f4805f09da421415580c71a4609a46d3854d023d09a608e80610cba20d4419883f20f601f4799836a818f36e40058001083610442678acb227e369c0638e0e82df1fac53d402f8f4205bc3d7802f1bad099630085f711e9094e40388030c820ca2128c6bd2189091670d89d508c507ae3f48d06826f04dc29941db8d5243341b68e0d0ec9074e1da881e827304e46af405380a6365a0b7c7ab0f46389a091c9c50d0503e62b98bb681bf33344038c968197002c0008bac818f0c4c1748c3480bf1fa4388400b801612cc02f8f8d214d030600086010bde147c4ea851c80bf030402f800100a6061489940c180be12cc00086ef0016000403f83a7214d01fe2f785fd1241017e7038a2300170004024800b22660e9c8528e06806700245a2400b801601a42fb80210fd218043f3820d00be381c34f80330d05017e005806b1b0e01b46d380010822105c02f83bd07120ecc5d0405f896617bc2fe90a51ba23e3417d852680671af429d400b80020124259809b029a12cc00085ef0bfa002c1d38f8d106e1bbc7018dfd0982381a005cde31c0612d46fe4009800218042f789d71b0a148a001c38b17450006000800304d22b946918a151c0d0006001826504d20b1c6e88e070012000435480c11c2500060048001000609a470380331bfa0b1c00588431c1d002e3f487e7166e259c2aa8a568013000c13182c704d2381c1328dd100022b943f3805f00122b8c03f86d5120a242c85583bb0bb2002c2b88d870eca06b4709857b1af501fe3f387a10f7e24647094009858e000c1318db9023a352402781191ac6044400082691c0e1a2c01b823b1dda037c1ad81cf03b213b46bd8495118a2324857883d02de0024122405f858e000c1318db9023a352402781191ac6044400082691c0e1a2c1328dd1006e1aa41138e1301be1efc2768f8b0da9002e02f82448003378c01982c70006099413182690bee105c2fe8f8f049a094412986c71ba2381c6dc8dfd1c2e1ecc2d786d512160eec000800b023235246b1851105d6028c0f5816321bd00ce163800304ca098c1348dd11c0e36e409180331bc63e3c3638e170f6601fa019c00300661aa40638e0b04d2381c1318db9058e048c3f480cb09da13e438c82d31a91032e345803712f61252063c00304d214f457286010bde1c0c063851d09aa378c27b8cc4818f0b1c00182631b72048c1348e071f1e1abc7bd9102806700cc163800304ca098c0638dd11b72384c0918f7b122d031e00182691c0d00ce00182691c0e000c134826304ca0b1c3578f8f15ca0834019853d0fd21f9c20484110196048c07c86a50d06374426a80c681f337640608e2a8197000c1318db88067180429e85ef0e06147435787e90fce032c27b8033162a1a0c26a8a4c819737346f78db51bea048c060c7bf00ff3dec36a40338c0214f42f787030a3a195c32f803709ee125446190ab1222)) (q (ReplayFast.packedGroup 6 0x2ab44038203148102162a984d0808f006452b403d8eca1f6a01bc6370b61006601b8203003100de0238117090e02146c740339fae3dc415b8e8a80330064520402b88b621f200cc02b0966008400c814b007a00ac0de814b08da011c015848300663fbc6e78dd10362053407d81b71e1a15d401b85bf011d00de02380370b9605d40904037890629bc01b8a7e8243011c2418a991512171401b8a768067120c3e3846f02de00cc7ea84bb1f8d00ce2598019029e09e41d8812109763e147d481b1036e3d7c791838900660d7c4a9412189063dfc80d8f9f036206dc7aa81211e2d05be33a866d16860a042418fc71ee206c47a081b71e02055405f835f05c243ca0a5c047005605bc25d84b5206e052c14382891fa211bc7fc414b808e05bc25a802b0966008400c809b03a63fe4237814b1fa105be2418047005612cc0108019033e026c0e9816f08de052c7e341d3837a00aa0cfc19f09060a1c144816f037711bc7e3419f8906406c260901682df120c7f741518c6e195209bc1b11ecd038e15880bc810b06c401540478056011c0428fa704e23fec1368fd304ce3e0c13a903f08de1f1429080e2810b00ac04281bd1ff502160428f83008e00ac09b8f830906406423781b1036e3d747908389017e0d7c84d83c6826f3f4c143903f036206dc7ae8f210243091c83e877481e706c47ae40e3836e3c82042c4832032011c0158281207e12dc81a814d096600ac2419019008e0a0481f84b7206a1ad4345827d1ff6380c6ff81b1036e03ec7ae8f210aba019c12383890082215c2768881110a41ec855837d1206126407985790ac218cc33d86750cda19fc54886cf0c9e1ecc56088f6808f12cc3368675008e1bac81f40478906406400c8021005612cc04d84b7029a40d201ec14d013500ae07182350cda120c04281630cea12cc3738831143e19b4241808502c619d425986e7008e0484015802106fe07cc0d5803d150e064c4d6412181c629044098aa8807b00f47ae40e38cda19d4090867b01c500f6042848302de0ab40b184b30cda19d437586e7097a0e7c01e8121214e05442df85c502ea07fc09b855c82eb16fc5208a87101a011c55641518906023c0ff8a3908de05447e3416f890602140b184b30cda19d489786ea82c7420c26384bd2035047e31f8604807b00f408f40859cba02140b784bb1cbe19b433a84b30dce1f2c0908163022f045c2df8a86822f19ec33a866d01c719fc5484085824219ec33a866d0cfe05d404285bf152102160718117010a29ca08bc67b0cda06ea071c1171ce605bc2bd8e37091e15c4259866d0cea120c84f8e6f0dd61b9c3d081750b3a00ac00c867f033e06241f98e510faa1e7c1bf913b1c7e09ec72481f901c5067e3d086750cfe0fa472887d50f3e0dfc0cf827b06de392453680e2833f3944739913b1c7d045e2b88483023e045c85381d30c862554289819e83a719b40b7867b0e22076a0baca87090e3d3c090816f02ea047c241909f1cde074c0f584b30cda19d437586e70f0208d42a8808e846b2ab44028aa883d729cc2458a6283b739c453d848b14d1074e33681750cf602140ddc711033f39c455441758cda399433d8175010a1c4473087eb155105d60b7857314e505be2418e5482c7121c7a740478c86011a09bca8702d229ca047c08f12bd048e25d8e5e8243048401e8483214e048c69080fa8247048401e8483214e0e7c07d41218906429c08b811f01f7121424380fa823f397424190350972406208bc483073e349a07dc6530ca2181201ec03d090603e672a84b51cb500f625e803c819710dc19a873e818f0cdc11182da808f121c02340c1816e453a042c6230ea101fe241807d8dca026426b405390be214c2bf403d8906130c80b40378ac638448ae403386be00fc11080bf0d22406c1939048805f164c8b3859480131be467b8710800300240008dfc800733bc6768807194900060008003074e1aac3f38033219a0db4701803d0f421d74029802f006d014e0018033007a380c00083a706da132401b403d807a000400183a700661aac02b80532119017e3c285ae80a71f943ad8bbf179220145e3403d8002000c1d380331ca61d6c5e0800100060e9c019836d1c061f1c6e840378f8e1f0c6eb40338002000c01986ab00a617bc2fe859500ae4232019c0030066015c355908c8067000400183a70812105c568400b978a20145e1400980063e3c004853d0d864312004c033007a017c3d880370002000c1d386cb218600240058baf093607ac705405f806e000400183a700661b2c01e90c300120c2c155800b0fca386c02f8e2313ae37546df81211792094c5e3403d806e031c00186ab000217bc2fe82fb007900de29e90c51c06000c3558f8f0d8600cc365800100fa00dc6bd90cd00a602143eb8bc080fb00045db403780061aac06380330d961f9c2bb8e1305f63872019c0c7000600cc2668e068067000c7c7800b0822105c0198e071ba21afc3608e17076a369c1c58c7e8067000c7c68b45018e000435585fd05f60302017c07f0ddd00260658d230002000c18587030836102400482dd0a7a00dc0018f8f00020e9c02b84830c0217dc20b85fd041a14cc3968069025e028c08790df19fe067c0b140098a7a000c7c78251000614f401986010bee002409b84d8801314f42fb85ef0caa) (ReplayFast.packedGroup 6 0x1c22c80a11435097623b896e81430974003845b08b2117c33e86770cde1a0439880a10f2e1d7c55589f3041e09dc3b68a9e81430284003845f1556190433e86770cde1a044028a908143001c22e80a108b626744cd899f053210a422c89a11332110c1a4845f13661f7c23b8943040607e44d389730382218c8cc40a1800e116c22c845f08ba083c00f820d004a0e5c50689e5145227ec4e680a107da11dc087896f01e20c7c7628ec91d9a0e24760835f035e3af21cbc78d03fe1f7c0e1839710d22dec4b54397800e116422183968f1b001c22d89f6872f0e5c5124477812a02821cbc9e1072e282a12ec00708b6116422f845d088609744f08ab5141626bc51289f705321f7c21481c30692208c4348b7b03fe25aa12ec25d000e116c22c845f08861f7423b81c30f1a28344f28a2913f610b414c8349104621a432b81ff12dd1e36402825c88ef0974003845f08ba20144d9425d8f1a1904003845b08b2117c22e844313b62a744d38a1713e2281454d8299069210b40e187df115a216c12e81f91315097658781ff12b5001e101825d000e1f943c78477152e200c54e478f800e097410187e5156a2abc4048a9a88ef203c4028ab284bb0fc412e4407900a270212ec007081211ea122c3e11c4904fe12e89dc800f04fc3c78211003e084c23b8006827f27743c78245027d0976552870514bd04fe108801f0426001e20e81c7027e001a122c439086a1e3c122866f041e1a04109820d027e1eac4e18e250f5e1e543b287cb04ba286c5528439080e1c144c78a5f03fe07cc4b189a902d22c3c6b88a828f5f1fac55247ab8cde1a04106875f0f2a1ebc3d882b10f5639fa3d8c703041a1eac84347af841a0adc1598f6f0f571fac3dd8aae8f2b1e5415b82b31ee904fe00b8025027e036a3cace8505623a423c7c78f08ee3b644e1478f8422084c20e81ff0f1d091602d908f048a1e54368809512c51e8e7898f3106c23be23cac20f041a1e54368c1ff1289091602d908f048a1b423cac47705151b464e180a1841e0834050424593861b4421c8017004a044406d8435041e084c106879908ee06c40db82450f463a0c7438e9b1cfa1e5473c47a3841e08344ee82af016a3db47be8f37071225f23ccc67d0cde1c4a368c67d0cde1c4c21c8017004a044406d84351d1e11dc368820d041e0a2c7e08f991ee6084c0db81b1048a3c1c7a4879586be21fa3c7c017003e00940e380db000d1e365038a9f0e8a2a921f7c3ef1a951dde3958aa48ed70c8c4ee473d87e6025476c464184062a94503820103ea26a451e872b0fba15e479489630c8227cc0fd8349077e1cb44c7873d0316064c53882a915051d461a4873c8e5b0c84176472b900e2aaa38cc5590ca90aa631f82a88e0f0d7c4a987748dab20344038a9a8da710041d946d1936e02d44ba46cf8d9a29144078a428d9b204c40a8aae8d970efc68946c98f1e192a363c3bf14311ace0488225051503e60b180f91cb11abe00d801101b91a3631e80f68d17023c5a28d7e87a70d341e983768d131f74309884e8d0731e4409881119123234320c675165231e43418c8516ce080456e86891aae1902344c86910ba35a434b8c808d0718ec3c088ef18f219d4594884516ce109418c84691846110c1008add01e219d459486970b6a32040c586590cff42b40f1467b8aa2447a33ac1fb191207e4336cc791026323a32ec0f10316078a32dc78f0f160ec232bc6311ab9192e31f87f88c833ca461146018aa643b20e9c1d303a9076e30a816d03b517de4038c908bb31ca439183b08b6f2e9c5e2880717850e361c683891f3516867a5838b1e71167e165895a8a1b190c286408b8126022c0164599a00a3d3a026c7bb216d0066051804d003116065de8ba710262f0a2bcc78312a1020e23a80830f49035624e80d50a3d151e2b0862d0b4d149e31b91228a3b18c476a864e8a27190c27387230a6d006600c907689ab00645ca44c98032358212bc01904ad125600c903a891f00643954487803243ea242c0190d19120e00c8db684ab006412a410b8032042a082c019020903f600c80fc88c700643c643ad80320eb2202c0191a490af600c82bc878f006486043bb80322ed21d8c0190d0500b600c802c874f18fc3c087f880430124010439f809612aa1b7c6b510ad0db634c871086d722e445b4329828e0382116c01905ba0b64051822c864f104c2028372819b052437540c58032031406642fb85f60c9c75784f71d410c9e27d84ff20490bee82c8eb909f240ba170c3d30c9506d60da87d885ab18ec3fc42c788ca4342156c45b065a425213bd0671f6e0ba47f64271856e0abc7f1426988b642a2023c41b008d099e09d8131000d011e00082d88033011c551801904ce2a52015c32d0055099e4078aa884cb0f748c741eb886a07aa129d143171d052e1ef814a84a311ac18c42459b760eca11ac8670c9d07ae1f2847a83cb114c5d541db971e074e8b18580833f079c8568b8e82eb117c18c416f8c4e033c0ef414f8f361ff20a5c34d08ca3bea090c34907821dbc6844117903628c207dc3e904460de203fc0e703c9011e023807f1389023e3ad8b3a804f11945ff4021850208e200cc0190c7200842428027008e154c299808f1e5207d4087408f811e2aa200cc6390032121424185570a6604d42698a56811f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11e424387dd109e237c2d28769040620444a88a4a890f11e455b86330902121c2d2876912a1121e0e188df0907380422e447988f2120c55b44858406291a241c63b0c0e07ec4ca86190e32299a23cc61b102211de0fd82031301118e1118d9488bb11fc240884e880f153c49842719d6609c21fbc32b10b10f1e36d822320de1b3c3db82a10eaa00b21d8c50f1dad090637c90b88287050c02281fb17dd01961738065048104e61b28d83044100661408138800f001c00c408b800e022a1d6c0070bb10e36003865a845b001c11640c5800e031219fc0070991095e0038256857b001c24a4211800e123a107c007090d08360038484840b001c241410b800e042a082c0070209053e0038462828b001c1d6413f800e0af206dc007078d00b600383b0804b001c01640178aee00fc3bb4007800e036c1fb400781b6005c4e180070cee19bc107820d086e0fb468c873f004904860db873a81b7036c00b89c3000e083c106864108ba371c0a7401f8842101a00bc01f0cfa19bc00b87110e260ce434b83f6802f005c00f8145024219ec2f883f7004a11e41084121802e04fc1fb40178242007c33780170aae30140a2911f071a12b2090c59f003e0cfc09f83f703fa048451e413f803e11e419c8205027e00947048210804b009423b43f78cfa19dc337868107ed167e00f8799066e270a23bc66f0cfa19dc3408a9087ef0fdc54844398176354c494438d8e9e12c200fc38d003e00921c6c38d003f3ca400f438d871a167a00fc01f08721e0c51e4439803e167c1fbcaa5102628f200fc01f066a270a1c6c20308ed036e101838d1479009606d8aa4803f2a9400f8963004a0b2c06dc805155500961018340803f27cc1a0847904221a04337867d0cee007c1fb8017004a10e406d896313ba19f4337820d0f1a25cc0788d591a660adc3898e088f1b02d469980f113511e0e0fd81208873071c21c821080bf158c31e805e8efb055403188188eef055448343b78d7a1d9a1aac77d06aa0eda296c5f50be614b46c082a28edb1594452476b829236ca3b1c0e7031634da2d0c78922190f5638e85a084e309c4746425787aa095a2a3c5bb0a8d035631380d4874b102c1d244df8002137a0a8c61d02a11d3e30e86008e7b10dc624472b8c3a45620bdc69b02f503f620680fc8dab19d459440218d3e0082023c409008d138e38684e287f711341fd438f889a0e3a283c8bb0a0d095e23082568da33b5c58643c588420f1205cc43101711b3e34c8d9887af11641eb441b87d631aa07ec41b01f91b362a88f6502d116862708551159d162e4048bc48a17158c6c7430b82fe142a0edc31f03b5084e6bf830b011d084610882130fca117c20e44778eee28f222ec3e90c81101e224810d08cd0e5e05b81da87230c840ed43678c62162a13bc42b0cb109766b98d68848b02bc0edc65701e220ba0a7c213041a10ec1b94121871a0484320877707d6084c10687810632100476185b482430e343bb863b131e2a940fa846d0c823e241f58121087608047948341000e270a090c20d04260dcc0b2847510b641c450d89a908ce2a0a050c56103b5001e0038391153d00a618e8470803f072412e400781420f6c1228007072e053c1b380a10cee3d8c1f38029003e06ac1008407102a29f450b876f032604847b485c1140909163d08367014219bc34083db07ce06cc3b186770d02457413b85b4800f0e5c3d0814f06ce0284003866f0d02268c1ed83e7036608045078a010ec628dc0908a35048a18fc8ae439783e2053e0a7896286cf0d9c1c8814f072e2a7a203c815134d0e5e1cb8201080d0e5e3668396880f20444b543678722053c0508007148625340f889a3077a0f6c1f381b3037207dc5078a0112fe0d240908367146a28cc2b1874f0b290e461f980a0829f02841f9814e871b2a944088a9e84bb1f94235908e829f02841f3825d022202841de80070cee1a040d9838d0722290c5008a0f12fe0d241b38a33080e081c51b8809149211ac323915d029d101e5078a01148607d44d181210fda28d21c8c111002e00941c680db131e277419180b51d150e360fd839107190e5e4088a9a87231b34165438d800e07ec3678a3684ef18fc3cb425d87b6028633b866f041e08340508d18848b202452440a19c4a1b9476c8007041e1cf40db81b104ee02841228a2f04ba0ee41c68a0e84bb083c10687cb0f061e041bc8a0f146a19042cf85bf1c2a3ef2122c20d04ba1f2c3c183791436281c1df8244814302843e5800704ba09de51e876b12c5097610783b9071a286a050c007041a0de432080a0848b3f0c7b783651df9028651e86d50e562ad2003c213041a001c20080a104ba0f941b98397048a001c22d8476848b001c050825d0802084c10683e506ea0dcc0d6827708be083c1c687cb048a27344e48203080d097613b80a1000e116c22c845f080219dc3408213041a1e5c1c889e513f6097422e83e31d85117610783e30719097618f825d13990e4605083e30d02001c22f84590cee1e5c13b80a10802083c109820d06e611743688ed9035e0e363b6838d0b423cf21c6c391071a3e4a3b6cfc5071a3d2a368c20f138e1db47e2838d035a3d2a22ec00708b6117423bc9b9136e0c7c368445d9db2028410680070802084c6e2427784ee001a1cbc1b71db109de22c8a1a8143) (ReplayFast.packedGroup 6 0xb860d382e08ba706942e945dd99c633442458cf08ba70674012459f95ee203c57a452d96fe203c5be445997020f664028b7e872f0e5c5c2880f170d0e5e402880917050df657c880515ed086616b82db0d32452a10bc45907b1065e10b82190ba5003e0aa819706fa003a1c7c7790421057e39c815f0add049667d852d040604945788397071d12463b58144872f30fc1908cae871f02e467d429b8856075a135c543072d02e629682030171063e3ea891d0fb502e605c81259e5204920c6c0e7113902e605c81258cde32ba05cc5e70a5a2bc4657866316961a5c2bc8c850b3e30fc2138cd70a36218442e888f116e02e42388c07077a0efc6338bbb044635fc672812503ea2dd2092cbbb0a36217c429885b20e202dc30d8a810fba03c46ae81e3071e18bc09285dd031606340c7829b0a8201dc0df826b198e05942488e888bcf07ec296c52d05962bc22cfc4470bcd14b6409852c88f3165c3f286470eda11e2296c59f0a59199619683e316a5167e578859f0595174e33b86648b3f3ca42cf452d95e2174c38c852d05951c6667981f30b3e2bc40fc82cb16961c645ba8631187e301c6ae873fa15a466238cc0cb1775174e2e98cac8e2737ec28d46818fce437233ec67d10e50016002877c81070014041426b800a09aa007c005001d19fe00288288cfb001440c4665800a199233dc00511fd19de002882684b3001412c466f900e33f2331c81119f1184e3098749113d196e3d28aed024d02e618f82990171156630f8559227119061f483428c5f41b43d2462b893e451c0934617905e127a2f3c445183d1766190844705322c144a445d3902632ba23fc32d08fd167e4028cfc85ef195c0788453053221b444a8da105ed14b64078cf88993201467d448790d221ac41188a31179083632187fd0ef20832240c3eb1ad911fe1f28b5288fb02540a9445d8d3a0eb21b4c6a7095100162438005101e2a9a002caa106d214b423e8ab70fba0014243860f0382120423f83f103fe25c426489e7161e117442d44c9800a121c30781c1090211fc0f9873d136a13244fe447d890e0da42968005090211fc402919b0b3e21a443283f103fe11f48cc89e303e61cf44d8865713f1117622e88ae8b3f0014243860f0382120423f87df0c5e179a22ec63108b914b61b4852d090e167c525450d87e2117c321850d041a1dac3fe43698ba614b451f8175150a17643b4836903e626aa1b4c4870c5a12041b445d98a5a341451f45d3906228722c9c7850ef600b22a6c55121c5128e2708b9088f3128c25283ad08f236ba132c62304c91216270854d1b550356313855b038e138431e868d01aa181407f81010ad60092002c005090a164c4c645ab81220d7404480248b5315345f94485890a26422d3c75b0f210da60c9846706d216aa2cfc80d147d12162428aa68b270b2c0fb895c8a5b2a9c002881315251326318894f0cad125623585a8890f0014549448583f2204c51f447988f2229223ec96d100a25c223cc567020900161018005147d11760f989b484cb13842a48563039a072c06081a522b9030606d8025094a164a002c0050d2e2982002c00514aa07ec4c882650a820302002c00503ea26aa060c47d08fe35a430c80c084cb08044b240819162140a006c6350fe900161328479040207ec002800d0c761f740e1848108fe0204457884f10b621a422e89650a36357434b8f2913d511764a08d5d12f21cbc8c640818c0e186c30b86550ab22612006c26508f200140fd8201090a201c3ee81c3090211fc4b889970c3622bc42d851b0d2e29aa002c1fb04021214224862b0c6a18cc0028971132e2a342a986010d2e17ac4938a6b0b62039c28d818b0cfd00163198201090a12cc32484870f42174c475883d0f4212cc00680050e9e180434b8f2908ba17ac247895914ba27bc05b80f106420204092448f8f023d3a243c811154112161018a3e8907187c38c4479840207ec101896d132a291c212844908f22adc31c86010d2e3ca42f58a6713f21964078885b20e2355c0f18a8b031616c223cc1c3090211fc3ef863508f2179c4328d690d2e299a23bc7930b69117623b84490c72154c0fd8993130e26242418635132e1e0466d865484cb1d3c132845c8907070c240847f0d1221a40f4876303cd11762a9863903c219541008697150a17b42f584b308fa00143318dab2032249c2d881a7036244ac26c8e5d1f4e1a7449284b105c63b82132c45d0c66070c10081fb0406099442e84830c0e121430d861708ee26142ac88072272265a242c60712da26545238d690c2a10945338a790ab214b432a426584060804319848110d2237c23385a70b4a062c3b48265144e252c5088d5d13d207744038a2a84cb21a413284798c0e1802132c20108f225b46ae89f904ca272a23cc3df0af207ec0e1848108fe1f742f388650fb211e40df816508ea11dc403899688f311f4266901888bb18cc0e1848108fe11e455887dd090a288422e886911be169c2d2818b0ed2121c2f38865040207ec4b489931aba146c23a87a513ea29940b280af05c215648888a09171e29d2243c4871561117655887dd03861174243c61b03f6264a242c6330902064c2d388e310e2119a23cc48108f21dbc2278193074511e623c8a2704062044508447988f2200c405848488f318cc0e1848108fe)) (q (ReplayFast.packedGroup 6 0xc9e33586f0864b07cc6d142c385ce0e241928064843706fc2da81890dda086a132c3272111089e31e826482d3089c35640dd85261bfc14540c9877608b2003c0d7086e2f440034009a26e0b72003c0d7086e1ecc40d847b08221034205862f03e618f400380090ac6017c132841b22ba3d3c13081b10ed620542ed88190dfa090489483828013035c21b87b314da206c00380090f6900863db87da80131b94004400781ae1ecc40d86490c5e001c2ae87b5086e11ec208840f02d218f42068a6d0586002437086db0192008447682230c8241ba064c63d0a5e138c476802c804310dc23d8411081e05a4270863d02ea36bc47684510c82032428a83830ba61d4401089ec80131f64231881e800f18f406b84370f66206c23d8411081a102c31781f3000e017c132841b00121f4c40c87db067e1b5c37c85348013035c21b87b3103611ec208862f0c7a001c132805f081a07cc0ba80dd1be215b416e8815001241a2055c04f0156201466f80b716ad037606b84370f66206c23d84110c5e18f40038265079e102c20d805f081a07cc53681750d4a02bc35790c90d66037427485371dd60024256838307b200845c486750f5e02ac08c83a88f5f3f2425e8e4687b30f3c14980770157013c1ec88050c5603c4626404f99c231cc5c08c4f16b2195c8568276800f035c21b87b3103611ec20680ab000e1f4c3ec90e70f0a19041c182dd1f1a013c06488550ba617ac6c740078156035c21b87b3103611ec206840b105e209c6a18223211241bc1b980070f5d209e06b87b3086e18bc40d81f3105e008c23d840d01560b0c5368175103e062464c879d05ae008441488271cd23abc08e8fde905f02ac31e87609053151433a4827870e171433acccd100a333a055c0d7086e1ecc40d847b081a18bc0f98a6d02ea002c31e86751be23b8401182dd211206240048c99015519d63528827044619d483748278d5e18f440f86db21921acc06e84e90a65207e3ec87db007a1aa46ca481b87e2035a40ccdf11dc24582023c7e70c82011a3dbc4d10f6e13623e9c7df0fa520562c9880d867e1f523a1c7d90e861f6a3f6c80519bd1f7e3c280cc8fa71f547a7869b0bf61bac35e8daa8f8706c46c747b78096436a3dac17500151ece06b8175066a002a1c3c38719d91ec60f980d68943014425087aa8ce3199c33846738cd619cc37547af8cc619023d5d14d05b51e6673b85b4846b18c411a8656807b439c01e477d989a201462747438d52164a38cc4d909a6052425846fd8ada0b74364c2410e211a9616e8675801214d2322c6fd0e6118be0fc80d68adb0b7435282d6892b1ffc87844518cf21cc4320877c858317f42b6841c84a710b42158b32845f183c2e2825281af035c0dacadf10262bda06bc0d7034306d4086c8151026342a082c49501b320344098d0e81af041408684950fca09448c9878106321004207822f01b2035c0b48b490582068206bc7812326094434685b500de008c3ce80d681b303643138644821b041440688131a1e14ac12891930632323c5bf8c4d081e110c1908657045e41c463888b5084231b2082c10d036a04340828563091e1252086c8151026043468541a98e521b22086c813101a343c128845104a204343cc4105835206d40d48495020a350c18c83a708160eb42a5c3eb1a6904160d48105036b32e44078cba820b04140d48c9b0d2612540d0c3a70e460c643c08f290c7a06842a588ed0cde06d431744958f5632f20d0cca516da192c2e28631046904160d486930e8619d40d080e5092a14bc38d8719020a325482d474383521d0c3d5c80519751d0e1288cbc8ceb32f44048cb8835320544068813035219d4228c813102a342c409880d1a1e350c21d88131e520c641d38c4d16fe1d0c1d68391015e114233acd0b04a2343a0d4c813101a06a433a8d0f0f333ca45ab8c4d19be2dfc190826a8ceb06a440688150f3231bc5be8d0d084211242958f290cea1d8c62583bf18c2195a3ccc1a9102620340868d0e8c8b077c0d685b4821b14ac79483190cea110c6268c7116fe0c8432b8421021906a6409880d102a07bc32281a904a2342a0d4cc7319de33845ac8c4f08422e3c2a180b70642111c430885d109a22dc094847101ce0efc0d48c908c9730b432b8b6c8583151464b422f8c7a350c3c0864b0ffa1034205843b0e3e0eb4320822f1a6a114483783e905811e5e0a487da8da312a435386d08f2b1abc16e47938dca2c023c8c32116351e3e306860f16650a5e37082968f1b3c142bd8fca8dff1a7c37341b5836a16d206bc63d0b5e17ac47687f901ae1bfa3a8c1cb1f291bfe2708531121e0eb2082cd8f0ad217ec072849508d61bfc082809308b918be3e98d6509ad129e1df875081af14bc06b862f0192009206bc0d70e521e0431e88ed0b5e0eb432084a70a491e0e26c84d30d3a12c23bec2a105b911766d584d308ba1362160c7e5058211a41a147778522415426b476f86422d823b1c32118951d0e2a187399026337a38cc71918ba32fc3a48ca68e333c9c62f874318ad1a4e2a18c9c8ba317ac2e846418e1e1c34016462f8c5e0092291c51f0d26148a22ac56921211146206840b045e34d432082d68897112c22a8450820b041436cc56b1b1d19be36c86df0059198e3c285b48c8f15a42d9462f877644d22f3ccb11b1d) (ReplayFast.packedGroup 6 0xc3418d84e30b020ccc1cb830d018e0c6c1b58b79188e1b4c22487e5003e33d418c82ed08022d4431380ce86d70e5c18688310b020cdc1998b7703861f741b544e389c621146c5818b0ed20f1464446d39062322a0d5c015002206aa2e9c0550959104e361802c8767103420983db07650e7631e85d30b71031e0ff80c686a7100c369417986a605e48b241d38c2a0d34472837502ca1d040e9416f83260e7423340cf819e05ba362c4a50a3d1ace2a887608a9b45dc78f45238c86040c2a640d58c861d82067c63d019e071c270855101aa148a2a6c72f0a99031e0638cd88d4b040401240c7818e1fc4186469587d60de21b5cc43181231a41b58c8882cf0fac19b809502ce2b8a33fc087004917862aa8d2e8a971554269407b84b201ea197c17703020092130d0711ae906a6108918a818f031c659411f90620e5a063c1f70bc22d3418681f103ee2bf41978b7704c2310c681867f1912031c67981a9072e0c643c083a70816103c39190e90bf2339c314811f0ad20eb4253854b18d117e63c082a9067e06cc3ea40c79a061f74212863308ce064c434911510ba05942fc80af177a031c634801f06920efc24342ed884a0efc23888b5116e41c442e82ec8cff20c45e942ed971e33a417682a88bc332cc1648b4d1aee302421c8c4284cb0cdc11183e704c90a7e14f917485db062c0f385e105d919de0b68f1c8ccb18742ca414f829e254212fc63504bd19163b986ca8c5f02ec61b892886d7111c1df834906d600a22fcc6192169172e27386048b8f058c72a437b8b7a37da063c43b066e088c84480c70f56104c1bd45998f0216d2211c781031616d20a5c78105a904e639c8c9c80f31a5409c40298846111c01440739e523062013c079004e01cc0a5458b96aa203c5ab456d9e520f3a28acb59100a2d5a264c4c919f905660ac88da8a0f0c8457b450580de29621e8c3d11b3d13ae4158cec89c704ec28c447b861a09441cb43e180be0cfa134c3e104d111ce5fe8c12876b2d7c3828b7e874b0924148407f8492463c1da818b00fe0e92231c4611679086e10d8b3488ab19fc464441d901e337216ec433222a1e940b280af06ee359c16e44119822203c60744058382218c8cb43e98a7e08ba039c6c500e50f1e08090c882cf0fa41e3406f82ce044403743f78fbe1bba1ecc7e70ed90e863e48706872f06847d8430d820a0c32129c42104a50e0e00381248033133c00c4359853a0fda01dc11100750c961df872c85db0efc17642c18846141a156c03f120d0a9e307864e84d71f0455d401d8a6a0074361859884c3111c2248b6084bf115c31e9071126e07a40f380e7031614d4802871d1b3616e210dc92917d1085e5eb8b2482cf30b418f8be481af350c3ac802c819313ac153406f93be0c8c5e6406d8e4e075a034c1ad0a15013e02584b0808f1fa48454007800e167c06b800702ea0df200ecf65003900ae03681b10f31007631e8535124e4014322400781ae013c003806f00d2007439e81b3086e0cb410b85b507420ab47948514803b1cf422d832d053a10dc282802b0d8a43940238665042e097c2da801d06b217e420e406f81ae013c196803b0e7a116c14e84370cca085c0d982c11b1d01a606b8167009d016e02d8382809f001c027845080b720244078d0e809f035c21b83351306013c31e84e104c207cc1f681f91dc2008c23d840f0822117c7d78069090a0264895805b04360e4c03780c880d3013c06b81f909c210dc19a83ed08f6103c31e84111f5e2d2422f81f3000e01a2130c04f01ae2d3c00387b10d1a138431e8437066a0fb40fc847b081e10447d78b4900d30e5c33a84a10a8a1714034823507b101a6404880f19a631542e58234809f013c06b80690649013e13080d703f207cc863840d04d601a41d580071be2422402788090ced098606b83ed00d209ac13043d987b2314a130c4730bf613a46c790e90ba6098435943d9900a31421e7c4e318950e0e68588051a190c968bd838281570f6437440a98ba6363a034c0ab000e035c21b852f04d607cc7708405079e0c940348b030f3a02a42b688e709a212c40d8850a879f0f3c06b8007015609ac2028462879f035c00380ab04d610140f98ee10a5e18f421b845f08f607e40d983a922ba1bbc1e784ab167e03e466584a10a5a162c2714405886e085c89581f31dc20fb423d81f9081a117c5f782dd0726016c0d8845487271be435e873086f71a841bd40ab81ae10dc135862f08f6117c221840d03f202ac35e821703e6001c7758679072610148488d191e9e166411185b50ac614f40c58b3f070e14b428e85c7009e19de4028d0a8c5f035c00383ed08a102ae06b843704d6085c055458b8b8e08d2202c6c5080a1e548644515836611562da84551b1d0e0e00384628157001c1c1846301ae07e4135838303e63bac33c8515171a016c03b8099079e02aa28ac6c5080a43243578514870718f406b826b086e192422f847b03f206cc0de8d370aba45741c184d68a2b10dc16e840d218d138e4078c4c81d303b4074867684d7035c18d800703e607e429684e3101e2d5c626826b19bd138e66e8c4b04d62d52250cceb101e33b2231c58b178111465e0880f1785016e1f682928077016c01d8703128d047e3f2811e87b31afc2da43a989b2134c34e885087074154250882117e9))) (q (q (ReplayFast.packedGroup 6 0x1aac0d4438b87b2316a1a3cca5102633b2014c1ff00510b76637880f18e1095e3a485bb0141095636a8aff0d962c8a06acb611846009c6be8c3a80531924186811f005207dc24381a10c9207c4398854708ce21a442e80d50b7e095c12a906b199a059404b858107e60cdc37281bf2102176a12ac25701aa16fc0d08649061a16746548c970c861c7c2aa82550e4641a212ac1a10c92095212bc0d50b7e07c439885470326113c0fb848703421924186862d0b3a204c88a8525192e0594321871f0aaa1824186871f0e46095619f88970b0103560f887310a8e119c434885d005207dc243860f0342192406a8cbb20d642d46268165015e16041f9826518e20bcc1df8dd281ab07c43988547032607dc243860f089e147429e846710d620b4434892f10ba00a40d08649061a18b4409911502ca1c7c06a872304ae095462d8d7d194a160420a833f07e6352c24e4255a22a05941f584810876083412a840b05b9095e19b858081ab0684324830d0e3e190c3fc876910ea182465240298c920c3408f862f03ee07c439884870a8e119c434885d125204e412b81f70c9207c439884870c1e151c233886910ba01b40578193089e035431781c10a3a14f41a38cbb189a00a423e8580868f07dc324830d03e21cc42a384870c1e113c393846710d221740ea81650c5e07040d087dd102630b414c8823068e0d2462d83eb0b02025469f820d0802106c1c58ca481ab1924186811f03ee121c0f8862f0c9a04e406a82578b7e16ec3528ced04ae3332352c813192e095c65240d58c5e07dc324830d03e2151c39884870c1e119c83888f70c9a04e4316864f0a7a04ec06a464d8e621924186892910b641c4233811f0a8d18be5f288131821151e324830d0d06323a243cb2f10262d5a1d1c7dd11710e2e31681bf0316079c435882d0a8d0aee10a8f8d22320aea179c4670326070c210801f077e0d24243402988ce41c445a886d112a21bc0c98449063a0a6401482c105e617946de838b0c9a0e8a304d0690a620cfc86a4525994a16ec657449d993a14fc64b4015802a127220ac64301a2154431188a10396243c386855b028a438c39483ad019e10545dc444b889630cc2268c7c802b00540544371889e112463d41a58d161b420cec0c30d4902a62b580a881831f9431f8563055206740d28371018102e630480b88a2f10bc31744e587ce1b4a0e5c6230395138e22484e487570404271429f86b60eaa061c0c3053d121e22684868937117c28b4079807e01e2151c49b183a0a6c0b280af05462fac350852485472fac15185650ebd09c61388f808af715ec78846c586921b520cfc631033d152e3828cba88bb18fc476845c810f021c2a5467d8082082433e80be8acf1b946a3455b8aa21b12272c45708a630ca0cdd05d204e13fc7584179833605e223cc34907fe119a1b8c1cd09c90d3612485da840b20041b841c988d607243ab820c83930724311872d0ace11ac23c834d0409149629290be89cb188c30284e50181101680582b11f750d360c184a50b2d095e04b849b0ab6134a11bc349089a10120d1c3db231d058e1a681a320e6095c11b8d4502c5072e0e585670e5916a62d48b488be71cfc6ab45c781c202b21e9c17d087a071c1a684610f5e0f4a2d4c1f91de516563708b1485c31e2417040f78c7a024c045810b015a03dc07044858be617a42ca424b84960a4210dc21b1941118e665880f19990dd627085a886d71a34183848485270dac1534163869a118c0008374824743642e381630245093612686db05251ebe83982568f3b0c8c5c946dd8dba1b8c0164269886a09a23ccc799191d1b1631184e1020203fc06286c500491e664028c908e5b1f9432190f887571cb41d581ff024919fe33186ea875719fc396802703fe0eaa3cac7ed19c10eae003863103f20eac1be8d5d08e621a442e91990a291dce18f8f1e875705d400384530c62167c20883ab1aba03c414c831f1e6919fe39680d90ee614b2046c08d0cfd1dce0ba84588edb151411a472d83421cb439cccaf102633ea396cd4307d61cb2378c3a71a861bc2398cb6d10262dfa396c1050d660e9a378c3eb0d671bc438a449d8aa212722e2c4e10aa236aa22ec48f0aaa17ec22e44f381a20b6a24ec0970d1a134c08080ff0939138e31e86b2804f3064013877c81731714271402787f20f3c06c845f03f207fc05c80cb189a2d8458d8383004e308c316844f032644540b28481041902e61fc83cf03fe07e406c84f301722d82383c44f0326147205cc17508be07ac18d80b916362f345698b0f10b641c42338831184513ce1fc83cf03fe07e40ba80d916c62c7c3078c41179e2b548cb885b20e2119c38343f989e60fe223ec0e708f91b4e04a917089e7204c616449d893a009222ec09708b90fe63698c3083af217427f84f303ae0fe442747079062309a1b5c8e1233103661b580d903e6316a37fcc73100a31c236bc31f17a90dae0f980d90dae0dac3d081a086d70dac65c46fd8696020a378c75907591b5e0f9810489c71514327410d8876138a06cc0d9021908160d682048da7204c62644e387d61d6c20d90970fb61f541a890ee81b303641ecc81318e1036606c836b908a11ac1f5820d05db1d643cb41878eb6061c07d40c18c460302063cc0d018d033e45083d90c81031e6598c69072e) (ReplayFast.packedGroup 6 0x2f2c1a3408f8172001c09c800b01ca01f406a400b8052039406580b90182078400381391a76002c077919307a6023c0928547033e3292077c00700fa1924013829f06ce08d431785bb194a061c2c040d5816e0352072c007005206d205cc00700fa00a406581b50172002c21e862702fa077c05780d5872203ba05cc0290196001c0da807d017210f46e0862702fa18bc0ef80af01a902e601480cb000e03040da807d090e1e3c072862f070602e400385bb0b7e32942d38c9681cb00a400381b500fa02d406ac1db01dd032e003807d0715030600381a0817308d4077405b863e05d2005c0291a22001e065800703e61162003c0c10196016c1f2802906fa11b403e80b9000e11fc1c1810d004e16a41c385bb0eda19d400583350f25002e065800a817300a406080cb06fa18c402d83e5086a11cc06a826908b6084c0f581f9070e145449f885b10ba41c447c80b90cea0394092834f05c21e6422781e903ce039c0c5836b01ee363c0df80e10bce17f42ff8181015a0c0c17e807509a9039601480c101960df402d847301aa09a4109838708b607e428a893f10b641c405a842f07ca10d42dd856101ca119c29e85430f321e540b181d31a9a275430140d580520304065837d00fa0a7c01385f303f21452065c0cb03e6035429640cb8182032c0ab845f218e11420abc3ab01ab0304065c3e508be190c10682ed11dd0306060807d03e62d92060c07d0dfe0b7406080cb1735030603e86ff01de01f437f80d501821b5c17b40ef9e52009a06ac07d17a9030603e802915ad01f6060810503f2030428a802906fa016c1f881f308b218c4077873d08e6466442d907102ae1e5438b80e101aa1e64233844f024a079c31e818b054a198c0b7838707d219d400585b507de01f4353859282df20543b5900881ab0304014837d03e6055c3ca854300b60fc4077873d08e603541c380e52262049206ac0c100b60fc40f980ef00520df439e8473015a466442e88f90c1e05e42d084c901aa19d4045800b06620d320abc0c100520df402d83f101de1cf4239919910ba23e442d907108b218c40ab879908ce113c09281e901ce1a3433a80b9070e002c11384091889055e060805b01de11640ab83872262132412b8d0f062e2f0a0abc0c100520df402d83f10e7a11cc8cc885d11f2183c1ad85a10992035433a84a306ea0e6400583310acd03be06084590c62183c014837d0efa3574434907110ba23dc13b919905362e3c3ca8473015e0e1c1c180d5094619d2075cac317c10396316819681ab18b42a285bf0c9d030679480c103de03bc06080d508d6211401480e50706192424380eb1026095c652820d03521daa075c0d5090e094c07780c11b1619b401481b5197631341908445077e11c445b885d171e09dc1a381c90271030679480d50e6200a40728383000e06d4077864901d61f743068813085a192c616886b08a620b4060854702ae16041f986430e3e08dc0b787690ff21c8c0bf876d213a325a0bfc80d0a4905be072843f00520e0c0c980d5036a05bc43a82e5194a0c2c312817f0d2609140ef42378052035418240eb81aa1cc401480e5070606d43248cbb189a0c8400f811f0cd9039679480ef046e362c06a866d01ca1c7442287690c5e00a40da8505047e204c61680eb03de121a11fccbb189a0efc1e28b190bb108de06a8731046e151c79480d50c5e00a40da80ef0a0a08fc09283a70e3a05d41fc423f889e0d240e180d508ce007c4348cbb074630b20cbc5bb052503560f981f901a905d632b80f108a6153206ac17501de10dc24d80cb046e2c240778029070603545bf82570a1a2dca06ac0ef065a00a41c180cb032e143406a865710d221745c78bb6846f20c407741759e5205d2117c725041e12443ea4175805203bc0ba8125032e08dc3ee860d085a20c411f8b6715fe2d7c1178b60847f1f7428682a7047e035458d42a797be30046be8b12847f195c4348453038617cc36288b8846f30445bf8b570be631320cbc02901de065c0658ac8832f3ca40148ad3157a03bc0ba8af1159a0a64229842915ee1f740ab883115b9055e0e1847881df192411b839681d711341a4842b0382466405a8299063e216c430893b1122223c2f287e10fc61dcc17a82b901ce03ac077820b047e14640cb818b02ad08de0f9823685470cd41eb42378052167c29683d9070618c479483cf0cae08dc434885d0052167c3078b8f05460a6c13b84a10a8a02bc23184a3083a337a151d07111ee21a442e80290b3e0d6c30782a704ee2e3c2df85c10942118c151841d19c50f6629683ab882215b4014859f0cae03c4229886d112a36843b9423783f2162a0b7c349089e05ba117c299046d067e2dd8706818b1e043ec40c18c92047a014c1ff034200a4324830d0e72464c060829f071503060cf8649061a00a439c80c508f614ac2a380c103ee0d1c24386c70e821c540d4c3f30b01067e324830d00521ce4062881308f61cc431883a702721c7c22e8723199a14fc0fb8487045e17e467640c58352192418680290e720c64221847b0e620e9c3c0863f018232940fb8487033e062c2e885b30ad215ac1d685510756031448741a98c920c34014873908f61cc431883a703ee121c38f845d0e46127464b822f0bf23292014c1ff020a3ca4014408f88d2023c6bf82331072)) (q (ReplayFast.packedGroup 6 0x2e2098c2031939033e23684a71022201c6488c8d04a21a0a061c257018607d45af40c3819e2f940618b13180e095c1008acd026a04c45ef4135884a095c233886910ba196434b8bf68263095c2bc8bda819f080c12b40c380b607f412b40a9825a2bb40e84087876a2dc202ccb1322aa2d02000c41700020dca00ac1ff072e07fc1868059019e040c21d81f7002a1f94321871f01a20834205840f083618a404380a902ee439c2b785cb005902a621d8103041a102c20d840f01a21c7c32187e5055a0b2c1bb802d0ff202a427381bf0c0a053409a9004810f10ec081820d0816106c38f8643010e0b2c0cf8376810f030c1978181020212c404386eb0d92059a081c7590f2e1f52068cd43074e0c6406283ad08163692067c1f703fe01640ba82dd044e05f40398811040e0c3438f852b074e1c541078723094e0cfc10940a98c860514273858c812f19c4896405980b2025c0ff81f702e9025e1f5808d87c60e5a02cc1ff00b207e40034059836606f40ff8015012e02a40f980591a6e051c16d8671011a03443518122811b1a6489780ce80b300540de81b3012e06e40ff813105b602348c3819d00b21a8c068c7ab219e10046b5830c8153155469b85e109b204c40da82da812f06cc061809701a202a42aa819d1a6d03460d981bd002a2d140f9812304fe1a7c0674097836606f4118822500ae025c26980cf01f207ca067c67f0ddd025e0d981ff027a18f42d885e70ad20eb41864015802a025411f408d880636a200ac015011a08d406881f70aa2054c0ff810302ea18f404b80cf032a0e5a067c0d1083215440678641027506562a884e10cce017c3c286630eca04ec6ce8dab03660e4c3eb413b81a2072c0ca409783fe0e5c04681f703fe05d42b4863d0ef616ba00ac08d046a03440fb85510186025c00a81ff02a6055c09d408d81a208d42a8808d04ca08fa046c0c3030205dc046819d02a508d619b83390b0107e61f5839683973e34279413b8276156c0e5830c82770404133813b01fe039c15181f904920c320fcc1f1052e040c11a8453035207dc12284330c3603442a884e1032a147c381870f0e1a17ac2f481f910d2217414781d505a20594134830d072e0ab438f864083f3039c24f8b9903c607e414f818b071a16e2124c2a303e20a5c291823508a607dc12280d10352190c3f2824905b61c0c351830f051e21a45cc829f0ad20eb42e2428f8866186c42e892f03aa2e3c3f7839702ca0a3c3a08694849307dc7c6801502ea088c12442cb887612041d682ad86a20fac6b74269848a0594147817502da0a8c311919483d7133402584ae83bf1f2417241db8aee0ab2063c4bb1166428c165407380e6077c5b2407398e201cc63781eb1022316a039c26905fa2b5c0ed8b2303d6316c039886910ba35a417b407383d6316c06381eb18b60bf456b807318ce11248c985990cba3062039c1eb18b601cc063c0c718e501ce31982fd15ae07ac62d81db164609a431d807310d221746b48c6511a6076c591886910ba35a4632854f04d101ce17e8ad71aba01ca17ec20104d10bde34b8c64818f201c6384007800e031a176c00718190b2600382c885cb001c46042e1800e2a3a16ec0071a050b3e00388168597001c2e642b9800e173a153c0070ba90a8e0038ca2853f001c656429b800e33ca14bc00716d50a4e0038b76851f001c62c4269800e31a212bc0071811094e0038c0a8493001c5d24245800e2cb211fc007177908de0038c42846b001c615422f800e3362113c0071699084e0038ce6841f001c6444207800e34020fcc007196d07ce0038cc883df001c57341eb800e080c63441e9808e41d20efc00703ea31a20edc00703f631a20e3cb33016e327a072c0e5038d074e4038cec838f0d641ae810a81cb0e54072832b0492089416d90cf0d32024414740e581ca3084230843f053a071c340832b072a09240e983dd052e0af20e9c0e505460362097cb5710222d52072c35903a60b3c195824901460f6c14540d981ca032e06c80ca8147028c0978d7883a70cac1ca835904920a7408180a30d5e0cec5f78d79045a08948678699051d0726357892a836b1a6486741a9800e080465a41a18fce1fa40164111840204443728ac8833f1f2c3fc41118aa61b9436f8187172e15645d98111227217ac3108bc31612146c42d9071091e07d40928d5716b5061e0c3819788d2446a0c3c38f231905fe34f82810dd505f60038cb282eb001c0ab8cb282df0fcc1174157800e0804681800702de08040ab81f1169a33cc6348b7702ea047c6444175800e18cc22487dd0326129c17986cb222a339c621876902ca11a43fd87fd041e12120b7c2010619058e4038b5882af08041cb4139837a1f6a023c04707c1043628890ca820b184446b40f781ee3efc3e08fe681ef1efc3de8fbc81df141c56a40e59a1632e44038d0c81b320444018cbc81ab2f0c4088ba68197343c4058cba818309245f640b9800e2bca047c807170101f60e1842d0fba0d241ff844080b707ec014c0071aa1009e00382ca80171cbc23488fc800f002c003807d01b21cc2005c007020a002c07285430a7a0784003807d005219241c58139040e370431786431e52138401385310e3a016a005c00b01ca032c05c80070272182c04784871e52001c03e8027053e08d41c885bb015e) (ReplayFast.packedGroup 6 0x3c442d90711aae078c2118124816712b44ff84aa811b009c0f740839076091a03dc461018100e61f5810280532e3c4998612802b01cc0c08d0b0e9233aa003c029000e005401c808d00e500e6003803907da0e5a01cc35b000e047c0ff83f4802b001c1f9823e800f005401380b9000e08dc199823e800f009c05c81f1052603340e080bb004e02e400a82ed01f60b8c19e809504ae0a6408f820f02fa111416e8431000e0d6c3ee831b027a0b8406783c3040e03fc06b885b111611d43d28039016603f410a827b2176031414d819308ce21a443683fb1046225407a834b070a0e0417a808304b201ec1bd8905158a390a07ec11f041e0f0c10382dd0862111417182990382035c42d847502ca34fc14886db01f903fe12b80d1059210e207ec11f041e0f0c10382dd0c36070414c82e3088a10c406b885b125a11d40b283790e821d543f781090059035e16e87dd023e083c4568381028d033e14c811f041e111416e84310fca26f423880d1116a22dc2a8907104c22174446846701ce11d43d2829b05f21b34346851302ca02bc39482bb10220de406b82068177009c05c801505da03ec17182570532047c107817d088a0b74218831b027a08f40f6829303ee089c05d89bd08e203440a388b481770bb408f82e3027a07b401380b9002a001c07d833d012a098c0fb820f0526033c233829b044e09bc11e8257053205f422282dd08620c6c1e180bb040e216c6bf845d028e07cc7cb8122819f0bb408f813d004e02e400a800701f60cf40fb8227041e05f422282dd04ae10c418d886f10d222ec42e80bb08e1005601382ed027a02e40678073072e0054234823f012a1654106401581720bb40be81f7044e005411f809502ae0a2c10a80cf00e6139412b82370532145c068855109c204f4321822b0452047c10780fd0a6614c41e180ff02021c8c1d68207004a05143aa835682af02e4176817d03ee089c0f8823f012a0a4c0678073023e083c09e80fd0786081c2ca80bb10b641c4233829b074e350c1d640bb823e083c1e1820705ba11d43d28165015e099412b80bb01a2190c27085510e3e0f1c2994147846e047c10790711122098423382f501ce0f5414d40fd81723ee400ac1f105da0e5c11f813d002a11a40a382ed0526033c039811f041e05f42228095049a16541199193042203f414d87fb0626064c5c5876904b50056176801502f9051e176846f02f9005611b831d0029033e17680cd02fa047c1ad82dd027a073c0ab863f1022033c10382130f021fe438a87530eae0eb200ac01504ad04f6176830c823f009c05c81ff023d04ee09d8147027a39720c0c7450e8e33b2075cbf101d602d45954177965e2d644038b5682eb18742a4416f8d621ad47d640d3887e034a063c575018d054e0258888829b0afc255804b037d052e0fa81f1005100f6354803c81ab03545e04147827604f42608e5e827b1314261903e8277396c81a84c7206d047e08f830c826b3fd480584f91d35023e0478b7e82632df44088b7e81f7080400a40d1845e04ec1008c9d029a03440b78c8081a308bc05c813119ae053464e813d045e034403981fb16822ecc2228cdf0c360fac21284670c66064c434911510ba24bc0b291970f4a2fdc057822301f6359c16f4131993a053411780d100e60fac6a18153028e3382068c35b01a204c411740d180e6052c06883bf026a32020b7c22f0af233840a9c80719bd04d6117857919c204ec66f88071939034666f822f04060344039822f193a04d42bc81fb19022d040a9816f19a904d609a8c9c81a308bc0fd8b410276034464e413b840608ba09ac80719c103461178cdf084a08040fa80b916e2112409d8471116a22dc838885d161e2fdc11783eb03ea2dc466f880719c215e40688135190105be2538cde82770c6c11783eb19be04ec05c832306422fdc61c8bb3044610ec14e82d720de02bc3818807126a33843a081870f2e065a0a9cc9d168206040a9817482cf080405c4153845e05dc039815316e208040b380b919ae0c843228c39176633840b7918c82ef0fac0bb4181877a0efc039817797661a2c3ad8d4a82eb11142128471116a05d466b815302ce2dc20bad071045e119c09e4167845e080405c861d0ac620dc0398cdf0fba201c6709193055230e40c5832482a707d4117414d993a052e66e881119bd04f60fa8b7082770804117413588ce335a066c1f7044d02e60668abd03ea02e2066c0b904062bdc0668af9100e2b7a066cadf019a02e431d813515e204ec57a85790f0207ec55c8af7019e448c577413595be04f409a8af4827b02e4066857915ba1b2c3b4819715a60bcc3ee8af6819b033457a80b9040604ee56f813590222bda066c073038602e457b813515be109c0fd83eb1572186c4038af90af22b7409e886910ba1e9409d8af10c66052c3ea87db0efe053408880cc829b02e4039813503f62bdc55c83eb03862b7c213861b100e2be42bc8add027a21a442e87a502762bc4661863302961f543b481d502ca21bc22487dd12c234fc0c38ad301f6352c5668ae905320b041bd882301ea1bf20a5c92f01722bdc3a0875b0fde2bbc2b0868909ea1a5c575413b81722bdc09a8adf07d6201c09d8af8828f1acc0a5413d826a2b7c2338af10172204457a813b9a86052c3c087d90faa1a6c1d641358406)))) (q (q (q (ReplayFast.packedGroup 6 0x3bda06ec28704ea0c4a054d04104924072038c74106c61e8a032c1ef01a100d601a80438406001a01ac6e30dc2010c0718035050e01943f5827a80cb1a6c34e8272806b1b8434c869b000e00d42ab80b901b23ca402180650d3e1a743718667015201c413487bb0f8e4112038c0dd1e523dc408c90c900e2045a08ccf71000e18e4163852f022f04640e2824504d63f1a054c6e10d36001c01a855701b23ca431c804300ca1a7c13a80a908ca0b1c0d7852f022e3dc40908c6f06c23f6a08bc46f04d230b43dd87c71f6a0b9c27740a981c61b8434c869b000e036479480350aae010c0328167015211bc282826918f20aac1e0811681531a6c05481218f761f1c7f440a98d3e3dc403b869b000e155c2a780b902420de43678165181e0ad415b80a903f60162090c12118dd038e01a86e10d361a6402186e3000e036407182871e52155c0ec87bb0f8e41920ecc2691fad06be1bc81af07a1038e34e869904a5010e03286991ffe1b8434d80652006038c7fd403580ca059c34c869b0dc200d4805900d0fd6342c3dc8668806b1b8434d816700ca00d4003820308de32e43e38668806b059c34e86990dc6010c01a8006808740a47f182871cd6023482c40358d3a059c03286e3006a3eec1438284806b1a6434e907f0d361a7c0b38f8100ca1b8c37086850086033c143826f006a087410f8d91103a088475a82ab06be03840ec8f2c843b21e448f887320f61a7434d869f02ce3e0403286e10d0a08748158fa10fd60d843dd874b18ea19841bc86f7035a3d5a10ec6990d3a41fc34d81670dc61b84148821d0fd6099a148c1670d361b8c3dd8266843b1c2c2ee40439f923f9402187bb0fd60d8443c85dd123e15c43a64043808608741588fc8851f0de400a428b8e763dc2142cff1200e0234727421d8086087446e8ff08087010c05e84051b223f94158906084ff10048ab41199dc63f4c08c8ffb208a39c413dc7bb1a1509ce82281c59cca02348104103819e02e2071c7eb0f72342a032c0650d3a1a6434d86e1204240743f58d0b0f724062032c6e300ca02341398fa704f61a7c7c186990512040c071887320f63634821887712220ac434d904504fe1a143f587090cbe14bc4788ee280cb09fc13d827305121a7c34e86990d361b8c37086670cd61a1471e8e411cca398402180e310e621ec83d8915118e39742b9849909da033c2ae82851cc614bc71a82e700ca07141bf86bb1cce1e6c193872b1e521ee461e42858de60ba435c872084ff059c144869d0dc60996132901684f71a7c14282890dc600ce0198fd284d3089c05c42679cda023482d42659cb6023481a410382063982131cf71050e38ea130c12f165d059e37186990d3a001c29e907f01a207bc0b3425b9e5230ba12bd0491cc2070c82042539cc204d680e8103811a410201acf81006a010c72b40fd826a040c07e42518f12069c2e8424d9e8e3d0c0dc8f44849307c482442459fb61fac7eb423f9faa3f1c0f88fd2831b18dc838818d093d08f681e90350b463d6a08dc7db20ea05d43954115823604541154237811a070c751400b83ea089414e831b001616da11ac0bb079908ce7718edb03e23b92118c5290ffe0af2117cea91d4e07c474e422b9d3e3ac40f88eae804f080c0134229a27a42f433240a78c721d840538b0a844f1d8c65c4225a1c22e9a0fac79d174d00ce1148e45011a3f1c34e80330f9e424a019c08d1f8e0894019850f07623f74003852703ea089c1db86ef1fb20b541f683e707b61fcc6498cc1170a31dc00f8a02844f0fcc04b40339fba02347e38f790d3a3dc410482db1fae00cc34882270fa23f6c39987eb07e644fc7ec86b70de61fcc33d893d059d089e7ee83b704a63f6416a87f3182908961128289044e08a472287a10d7e02343b38fc684533f440e88e44844b06f41128f9d0d7e089e3d68fdc844b089434e85391fb61e9c7ee4225844a02343dc8fce844b1ee472541f983ee428c0fc42158aa6001a01bc0c1006d084e602913884231cd4209420f95f602dc5b44207809602ca100c5a31cf500be02584ab0c3a00ba0ffd033032a418a0fec4b3092d07e6259849283ef12cc153408d897a02320f9c4bf011907c625d808c83df150404641ed8b9202320f5c4b90119075e25b808c83ab123404641d1898602320e5c5c30119071e2de808c8387131c04641b9898202320cbc4fd032d020e35a808280fb113c03e419f838e067a0d4d1270895067e0d48ae082bf16b40af4001881200020cec69d03d501fe230807e832f07040eb41758d3a174a066c0070632103c378863f0f021f942cc90e902ea336c0d980cc832b12d404640fb867a03ec1a1411780e6045c5f241878ef6191a0c0c553124e18020bec35f00e5055e7a08fd30b463f720a3c791165d04f632a80068277187c00341238c0a047e31c800682130bfc1b440f981f2136c046410389f6353a080c4f701a100ce01981011d020ac47554101855e0acc7c340ff89b204ec04640798e6601e207ec1351d2613dc74a40df8246023205dc48b011b02ec64b820303fe023205dc0bb1996204466640bb81fa001c06f80bb186903f679480df999e11b406f40f58d2e001a06bc1fb000d033e1008006819b1f5424a87d8818b02dc06840c18bd61bd205dc1f503f61a5c59c8447040203445b780b91ad2) (ReplayFast.packedGroup 6 0x6dc04c80910166075c0d381bd01ae010c2ce871b01da1c0c0528015018e32346758c6f03fe0efc0148b3081db06dc04c80910166075c0008027034e02240d880d70296010c06780a50db200946c785690b6a1c6c29e8af501fa2df41dd8371020a1b0c848872301d904166c785fb0b6a01dc2f3870101ce041c134823f022a09e4356838c81db05a401640a5836e026404880b3000206f40eb871b02ce1f1c3dc90028003009c0db8099012202240d881bd01ae052c02180cf069e034400082d5014a02cc0eb802501da14f403b80fd0172088c21d83bb05be0b646f98379015e050c18d874107fa04b4425810502422dca082c1ed020903b60eb80bb16e602a427f80ed0652050c111843b1be60ff405c812181e230ea052c0b303ae0b54012853d00ee03f4111843b07760b7c16c8df3028609b41198b7d017233ac0788611185e029458e4115921a18d46864001811202441a78025039a06f40db8001004e0a4404c80b303ae06c406b8043019e0a6c16a84e90c0a15a407e822306f21a843ae40fd81c202b4282820281db03b43e38e9881db3adc3e28e96814b0a3418d80a5025a2bb485a40a5815e0b7c10240958656171a032c0650205009e06780b9036e026404880b303ae034404c84ed073e0254048803901ae07bc076828705020a2413a8f81041204540ea80bb004e0aac13f82db017a0cec6bc80a3014a0b444398879013a0c440c488e901fa3b4c78781b1000a3d4207ec0fd1dde3ecc795835f182e0b9c7ef40fd8b3a1f1c15c40278132035c01c8091012a13b41cf81ef01da0a1c1408289022a02ec7c081a70b3a038417d827101fa02f45ee802710f22f8c47483c3057104562768ff1022a3a7c16d8bf0822b40a47c08fc90562082419d8d7901460b4404e8edd03123c6401f89d9036221cc0028f5681db02640f784ed073e00e406b813302b203b417d81f11dba04dc08a826d024103b604c84ed073e07bc0ac814b01ae00e4099809501220cec6bc80ed026e39341368e1f1fe20b447c0818900e60d7c78c4137807202640f79029204a16747d086b5026e0bc41418ff1036e06c478c88571ead04de343827d1fe21f2404181b11ead03b604a84ed01c20aac6bc809d067602640f7809103aa02ec0f88b731dde03b4078817d1f66082c35a82431102300c12c80bd1f02088c0c48f2b02aa04da0becd79067639341368e1f200e0b447c0818902fa3caa0acc09903de40da099c4ed0146066c07cc20703e2405a055c61502b2160a034c29b03ae0aa40d6818502f64022027c1b701f100e614d82dd019e02e4099806900720b5c06b871703f6013c76b806501f206dc0688ebf038a2d5405b822b05a60a3a027c04f015507ee34c81b50e221bec6d540ab9b1e06c407f404f8ad217ec099806900720a6c6d5911d031a06c40278099015602120c6c4d90dba0ea2034c069054d04ce01c80f502a204ca01cc14b0086033413580cd046a343c11a804319760a6c081823504be030409e813b053a094422b81fb084a11c464780d1077e35a4039885b0072433c0c6429d88ae18d414d88b520e224dc850818b0b661da414e87f484bf08d406b8b56846b08d412f82e102a21c0c0818807008603d465280d100521c4c28d8073185a216c6a18039057a0632170c0d704be201c0218b2e853b1c740c6425f819a0a6c38180d702a204f42f6813b16b233bc01480730072433c6d54235819a052c021826a83f7097c0fd8807020607ec19180cd18260c84627829d04be035c5ac8bc506360b5c06787030536054409e8cef027600a40628073126a350c84480390e820af4800853483f7097c08180cd05360b5c0a58043019e1c0c06b826b165e054409e813b04a2031400589350f4a1d0442d8861112e1f6c46781fb036a063465582351941097e12f80431975097e08180cd0536052c06b8d0f16fe2d5c212813d0276034432c825f10b507fe1e083bf197d075e2b182c0838b07140ff81b903ae40c216ec13b027902ae34c80aa85af06cc01b42d582b616d2168c0e1014a41ba167c0cf06890b2e7e881951f8d052634d81490fa90b2665282c781760342103d019206a075c81f4007840e001a01bc037000d084e1098006805f00bc003411b8236001a160c939000d029e0538006831b063400342298452001a15fc665000d0aee24180068303060400340c18182001a059c0b3000d0ade88580068223044400342b58ab2001a0a1c143000d0ace203800682a3054400342af8e9e001a156c527000d0aa63958006854f44f400342a3a0fe001a14fcc05000d0a6e31b80068533187400342978aae001a149c54f000d0a463298006850b1944003427b8c42001a0a7c007058e1be40a74085810a001a135c08f16d9037e26b80de84cf180400342498dde00d4373424583863f52027c6a3009d088682a82db0d46433a063cff7202640440638f1484070d0411f41a7834e001c898820308ee03620a3c935028d03be07783211899051e0a380b882c724d40b18b2e843f08741908c4f100e313210ecb2f126a32ea0fdc065017107667b88feb1fd23c241d08fc2838b417c81581f120b506be0e881951ca9059e7fd8f21208a40fc1b187bf18dd056e377803521250486090819503e23f82090cfc903723f3208ccf4508de3d4a08bc58902b5038e28480550b0e)) (q (ReplayFast.packedGroup 6 0x12e0338063036e012c01784ab0aca16142568b45000e06dc1bc86671ee20184780876b0f360dfc0ec80f706ca31ba033c0cf000e0452031c23f00c3033c089806301260184033409380c606f40db81b11e02055c7e886bf02b604043e5817f0f4209d47b8809301c638540648f4081c700fc89d8fda81273ef40648f3c80c7133c7e884cd03623f1c266810b1fa615d402084cf01260264067805b037a018c34281fd118a23a40fb869905461f1c3dc80e280c73f1c02085751fa2055c35f80cf0dd21e8408c81f900c613e474541198aea13b409d82a3057617d428f89d51ee200fc0fc4061819e14f4266819d0d3a01840a89093022b04940d881568227001c09240678a7a019a085c1b71e0104167ef8fc91fc23eec0ef8f02803f033c0038125029601dc00f853d019e02e45ad863303ca2e5c7948104803f010c0de87db019e001c092814b036e2e9c5d08b5b003e064c039824d1e7a3bd408c8f470eb2024c0ef810504263cfa083c04302ed041602185b681fb010c1a280fc8203133c48e40ad82b602b45fd40fd97e23a2a07cc3eb07ce1bba076c321189d038e34e869b1fee1a640809014819305540ed8fda818f3ab41008ea6817b033c09240b58f8a40fa059d047204607c482640a79ebe07c47aa40799d4e3a940ca8e9c80c72fbc053406181ea012c1cf8847095a1d5c09c405780ae018470c808d1bd901860e181f31bcd015e6958d2703e2347202ac06302aa115424c404d9cc2013481c81d12081013612b8253006300c41db804302b62fec06c40319ef23aac704869d00aa1afc0d0828501660a4473080310f961f3c3d082971e4a3ffc8288363037e052c02b85090c0a057c252807909be255c7d58fd700c20474454804c80f341447ff80311f0e02e489d811306fe3b9c64c822880af41447ff87a1168a211c0b0811b1f0e2c440d54055a082015402b8f6b1d8e1f5202bce6100aa015c82980c7052e0ab409285a31ec2382426f8fab168a14240d98f251c1638247ff87a9017a414202ad053018e0a6434e8f8700aa44fc8278bfb016a3c9403c85fb21aa24843e88fff06be1fcc5ce40b59c16382405a40559f0e414c0638f791c16382402a88470a1202d403cc5710f423c94064807920a103267058e09017b0a1417f40559f0e3aac14b8055094a3c9406b83f3017a3ffa063c69d052612a205ec35f0172034403982df17e102d614280b381c605d2052c0a51fa502b635e8248814b0914722409d823e04f2048c6710e2e025c0bf82870431022e06f824106d900f601e820680cf0b2c7e9402b84ca06bc0158e5c806f410c80f808d1cc500ae13281eb203100560138f2e801f3ff47f781f11ff5001e00780cf002a012c0db8007036200ac0074007800e224c159402b899600da007c067001e00ac0d881bd1eba0e247fd4067805602947d3400f814a00ac7d3802b03623d7404881b703ae003c0d380f501a202ec641400f80ce082c048802b036206dc2ce86d9011602747908041001d02960d88015034e05c2048c02b203101c637781490dd500ae0158085036200ac6c785eb0536133c09e402b836216d400a83f7005500f601e81b901f100f681b8195203500ae0db8027036200540d381711b1e17ac0eb81bd01ae033c14d859d027a00f427681c9005615d40f88f5f1ffa3aa47d4838915b602dc593403d8362363c2f5829b027a0a4c068402ba0363fbc7aa836f1f3d006e009801b013500a61368e1f037614847bf40279e2e07c4791402597ca02d4597401580020a4c000813b053604f2000c099019e009c0448091005600940e681bd000200543ed8741019a0a440db80b303ae06c406b8043053600a408580ad012a02bc6c7823f1962157c118875900e6034401e82c90176074c677403d807a11bc7f7403d965e32940b680aa805706c436c4029837a000400a87db036e026404880b303ae069c02180cf005600a418d8505051a088c01e40298002033404c81a7008606a401580cf004e06f400a87db0f4214f404881b7016602240d8814b00ee167401482790db2009404e8071015245cc2f380e7014a09ac05c890d0256177c2eb884b119a140406840a5814a40fc0b78ffb1eba3c8442b8fa6814b07c47fe8f5f1e463ea46e5904a80e301c405281f11ffa3d7c7918fa91f0a0554033867c814b40fc041c68f1ff63d740418fa680e3406c01ac6871fde3d540418f9e8053005404c8091036e02cc11f401583620a6c0008187004e0a4404c8091036e02cc04481bd01ae052c02180cf006a1b6c0d0802d09ce1d4400a8024802f051c077821c802b0a6c0c380350db600b414381d70b3a16d43e580150482039c0518107002e3f6c80180710171005e13a8281050e1e8403b87170556005c7dc8f71005202f44128879227623a470a85730571005e00b80b9014a01c42b9857a802f02e400b80718a7a01dc2378b2f1976031432d4015850216d43e583790536061c01a86db005a0a1c06687a103ae0a94064852f002a0a041bc828704d602e403880c71f723f5c1458ecf0fd603c460d40c7858e029661d8321059101c613a8281050e01dc0148071002f3fcc7bb8f4d002e3c2a038c46f19761fac8a48f1b1eb23e8c0388577079500a61318f3f1dfe005c7e540159fb6400c2378b2f0592329433b8072800302640d882d50002) (ReplayFast.packedGroup 6 0x22c1398cb1026a1fac38e800d18a9016e05e80090532166c05483b90d820cfc0d080c709ce03dc0914057855e002407a8007016601a402b8046805b062c0d68b8b03ae02f200ec01d01ea01940048043011e034408380030892186405b81170176216c430885f20e221344678853079a140c38185df0bc604640f3818b00b60a9405581c7017a001c331812f005a05242db874306560a52055c07100123fcc2bf857d08de05943a0878d065602c202dc0b901d201dc0df816501561fac626401d81ea085404780d1020e045c42d907100b604ec00e84491732039c0c0413b84ce17c42f78215018223ec01c80ef08ce02f202dc0f5042a034408b885b20e2023c22480430182016c01c80bd1732119c07380ef06b216da01cc215000e00e47a78083054a1b7c2c9405b81ea0854068811710ba22dc212808f0892010c02d813b003b02f4003801d022a1e0a09dc21501ea034408b885b20e211240218b9901ce14d477586790b6e1d946a540ef8bee323a05cc0b9100e03ba08fc0d10a962f92078c0f10185042611e85b5017903ae16783a501890276180830301d5018e04e813b00ce018c0a990db0fb5040e0d590da81fb047c084403f807e040a067c103019e03f204ac0cf0129006e067801a8117047c0454143841e040a0a0c25d020504f610f8102816b02d40814139823e08c209bc1f5020504ce3ce81028263089c081412f823e061a096cbf1020503be06780ee82571c4c081406f80de040a01dc03b020504a6067833a824f1dbc08141258c2e040a090c0cf160d047613b81028237033c35741199aba040a08bcd69020504560678ee080bb033c02e4023819e008a089c0cf1af1043e0678df08217146c081410597ce040a080cd57020503e632c810281ef033c5ec40f3823e1ffa078c323020503b60788102816f02dc08140eb823e14da070c0cf01c103a6096810281b7049c08140d38252040a065c11f0a750326067810e818b033c1a040bf8642040a052c061014902e6076810280eb06b406d81b700e902d6062810681670a6408d401d842a0072058c009031d011e14c8046807b134401e400d88ae0032054c737022d029e13d80d281430a642c8409f819e03ac05c405b877a0fcc02d84708137018c3ec408987b616ac0df4083842a136203dc0cf00863ca41a0850501ae0384745407380121f6a038c00902c20da43ed40638086018c1f985b680c7010c005c009056a0344067883107e6002c05c40098012018c0de80fe80c7010c14980cf07e60f7c05c80d10017002c031406b823e0904351871080b7089408140338016040a004c3f301ea025c02187cf01f206f42db80cf023e19cc3fe87f903ba100420683ad01f6002434f8abf0065015613a86c100e100fe078825a806b04bc5984029808632f2013c46d0195009607a80d0802f0abc002401580860362007ce051bfe070c6904005807a0a5c092801501be001418d803d052e010c02d81bd0362052c00780251eba11bc013870300521f6c3ec90e70e8200fc5d380b916da2cbc0c98c790f0e01ec2828641018a005a014c00501be06f4007846f008632e401280df037a02d4007402781be06f4007846f0086009c3ed90450f7632e2013c04301be06f4007846f03623d740a58b6d032631e40c88a3b165e0a5c05c8f2102aa01dc29e8741004e3294050816b005232e41e48831114e22ac65e825901d202c431540298f8a40b414982c8804f010c06f81bd001e11bc0d88f5d02962db40c98c790c662cbc14b80b901520c6c160855f004e32e43e2902d0526034405b8197045e21a40e481431aae066461640278086037c0de800f08de3d745b6819318f22cbc14b80b910621f643c3833f197a32ec14982a501a21c4c616402581be06f4007814b0362010c01e8285002a001414b8027038e072c23780a70b460154059806b004a02a465c8ca50eb605e43ab807306be020c0f88ba7005200d2041c0df037a003c18d8f851c3e012411d823907660d4c7d482ab011208b41618232804b010c350814f004a04fc65c40258e061d0402d8043017232ec5978163004a1c34062406b80861f6c2cb8ca680ab010c5b68041832631e201fc6f9019100560db80de800b037c0de800f036e001481f8005002a00f411f8043052e04940e380df052e406c01f8f8506be02fc43c90af21ea020a01fd01b0082037c70f839b04f201247d49049059e357c04d820b0d1e0b14119806b045e027c05384ff00a900161de803d052e049406f823f000a009c0e581f1007e3dfc70f839b04f2012480e809b00d600d201fc03d052e04940e380df0eea0d7c01f8879215e05cc0aa80838362029a002c04301be08fc79080831f0608243ba887301e641ec80c804101be091c7d3814104da08bc07d83010466027c0024083a0320ef406f823f007a0a5c70f839b04f20124054809b00d602d404140e382622db206ace67011a411a04dc0cf0135024e14c81e880cf047c15b402b89a600aa031c0b9077a010c1f583df01ae2e9c0398ba1161210843b8406180c20264031406180ce01847e981b91fa9018e03180670a7a010c0de80610362024c14c813b01aa00840a6406380c60184033853d09a103263508210812714f404e4067837a01840db8093020a0854033409380ce132c7e8406780ce0a4c7e84067837a))) (q (q (ReplayFast.packedGroup 6 0x119c0c580ef0346002e3b5813e8003000c07a80430016035c000821504ce17b4303814b01a20064078800d00360314167809d07e61b943bb401b817a04b438b80e11d1a3a3c69e8d41018613ac278808700b244042b0863315b1003604c82cf00c1000600180f501ae0384005800900ca01c4012812d0036007400080e9001a02ec0038e308003035c070846f02660004717401d800603d406b8025025a01c40708032803703d403280d7004a04b403880e1001602f4078801d001a00cc074400d9096217408b8b468017010c07a801f04ce09ec04f82150e2e181c00d80bd0296002c083826b00da216c8388937020230b415280292142127c0c5801701ce0f7c230853506aa1c743378ed10019002e00f814b0016008a00fc043003602f407a807101ae0344070809f194a00760e380bb1d41006e021814b003203d403880d701c2027c003804c803303d410a818101821f0c7a7871900720452007c00901ea011c05940038296010c001800f02221b942db4017808202f2007c085042a0abc07a800f00c606cc010400f84ce1b7c14f81810026004402880c9055e099c10a80f503023b2c18382208007005c07a80430012000c3ec87d50292003c0388ee902ea211c3ad80a701a200b41358107037e32f40c590a110d2217408e810b18bd003e004801700061f543ec814901ea010c007801901a2035c015801b04d6041c65e8291003e30b4195803b027200dc3f980d52045006e3ec81490faa43ac5fd840f009e0eb200cc00900061f640a480430dd61c7c2db400f8006007400487d901ea003c14380d7003602d408981b1000e014a007c003003a010c2db8003003a010c135800f003203d406880090fb20a0413a82db008a035c083811b0252028c1dd8311185a32f400fc12b19750066001801d008600243ea87410fb2052407a87030e22433c04b82a1050e037400c843f016a04f4025401981ea025c13a82870012052486787030086007c048400f803a00243ea87410fb2052407a80430802003c00c87030122025c1668275003f035c05780a300c20c5409e401981ea00243ec8149001e100400e8043003e1b6c00d80d7022602d403c812100320124658839d0362014e06380bc803f1bac0bf828704fd003e35e800e803b00243ec814901ea1c7c8758bfb001f05fc200840d036a23cc16c4003801203d406b800f003a000c0668f290ef200140a48145041a0eb427383090802032c0878090800703d405a801f000e010c083826b01a218640e0801d00ca02f400281b70f961afc37582870b2e068401d80030176071c7508de9204a0a44094805a803f03d400e80090292001c002401d801201c43b58ee8801f035c00480f50086007c038876b01a2174c00e81a5037e041c135815d00a602cc049817b001d014e0c580f5001201c43b584ad0ba602f40d58787027e0ebc0d084e700a6166c00780fc80a70024021818f057e03942ff84e31a722e2c20f886910ba03e200fc0d7001203d402180df029224743e580d1003e03344188f290ef2051410683ad017a139c2058037019628c4073805d021e1bb40268143016e067c58b8b25164201f40c982ef1e75007e07a80df0f96034413986bf123a035c0048043020e02d4135804d0252014c72a80bb000602cc05085970aca0bac3cf808b003e38d2029c04d01be1f2c13986bf123a1da400480f5008601540298057000602cc05085970aca0bac3cf808b1db6007e072801e80af03d43b480df0f9601546f08ddf009a00ac14880d10c32070413986bf001205240d080650ae2016c2bb85931e2e041427382eb10b6048c0458edb126e0a94076806880a70134015829101ea037c068861903821afc0048149034201940218de91bce015c001805b0b26139c091855f02be06fc0b280530209016e05e917f0c66158409184dd0101015e06f87cb0d7e247400480f5008602cc05085970aca0bac3cf808b1dbe03948a480ed186101560688009008602ec0468003016602842cb80bd0abe059431985a51bca0412026ce3300673a740468ea6803f013407687eb1861005e0a580d701ea005c02a801f21d62fec20780230012019403887d90faa05241d68033009f14a414880f2806704240d8802a8047044404d401f802e0154005801700aa1de438f8f291062033407a800900e200140a486eb0f9608340a283ad081610042738309019628c402e8023021e04540c48091037d002e41880cd01ea010c10a8111003e136c019800b0fb500ce3e6804f020606fa00fc1111e5220c402181b1013200cc07d801e809f093c0274055819a03d4157801d000a03d4157801d0d16019400480d11e520524106802d0faa23543b487f700aa015c07380ca80ab0abc07a868b01a2033405e8f291062015202bc12702822bfa02ac05510d2217408b825480ab04042338c22805b1d4c0bd83ad17f500760048831019a00740ba88991ab6211a00ec009106203343ec80730ed6163c7748d5b0959005e07a801d055e023c0688107001201942248619016e045c42d886120e224dc42688cf002e122428185df03ce062c0a984ad108e36ca00bc449055e00240168057017a2e64080846701ce03bc00b805b036e01542cb859b0771016e157800900ae005c0a480f500ca06fc0c1805b031e1f5405080e50ed202e4074806981ea) (ReplayFast.packedGroup 4 0x3c0038082801f03d40028267042a3b2c00081b5008608540608f4f04ce3b2c06c80070f160c240c64005800200140568014801b08dc0f98eb6800b03d4004800501fe0e7c01e400581ae052c02180f500ca0024000800701be043425580d901a2038c01a801300223ca405b8131019239d4002803e801303d402180010012002e79480d880130abc03280010262035c0a580d1006a038c65c8005828203b4625400381da050406840018006000400282af001203d4021800f0166017c01d8717067e0a9406240058296035c157800901ea010c05e800d01a2027c03d8005063601bc09b8717020e09ac152861900da18cc42d9071002e002c03f4017817a09ac2338017214231f2002c00d0009005e00b826a800b03d403380d70086027c03d80bd02960abc004801900e6001405287570b1e16145a2802f095a031416781bf01d6092c85840198086019406b80d10032039c04f80e1003a03a4425885d04362d7422b801a803b010c03b803300d6047c018401b81ae027c06880e11092212c838885d08ce2e2c10b818b1d16033c062809504de01d40444019813e034c425885d16ba049410d400d81ea034407880bd01ea035c070812d1d1603d406b812d00f6010c06282cf0e2e052c06b82af00120a94083808f022e112442d90711716)) (q (ReplayFast.packedGroup 3 0x1c05e4005800a03d400180430016072c0f680bd034e00240688cbb194a31e4616810b089e03b442d907103c6062c285400b800203d402180650006073c0f080d10c3202dc65d810b10b62184838884d119e002461680ed08a6046408080db03c6177c05e818b0a060b5424481f3001a043c77840098002002a001c0091e52003c0328011017e000a007c009001e07847948007017a0404008c00510223132007c86910ba045c0684007855e3ca410a8181022a001c3c14009804e00160028001017a010c06b803501b203d479480d10296038c004885b20e204046254009816e00240008ceb17f2042c65f4005800a) (ReplayFast.packedGroup 1 0xa5804300060004071400381ae000c021800104c1000e021800501ea000c0f0800901a232ec616810b0256216c65e90710202))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28309 : (runProg 6 (evenMask 217) (s28309,get4 s28309 0) p28309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h56 h64 h76 h80 h99 h103 h108 h120 h126
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3263,(R (R Z7701 u35 35) u99 99),(R u1 Z3 1)⟩,⟨(R u80 (R u76 Z821 76) 80),Z4426,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1484 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R (R (R Z6575 u35 35) u99 99) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3500,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1031,(R (R Z4677 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5676 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z6950 u35 35) u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3773,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1180,(R Z5073 u20 20),Z1180,Z1180⟩,⟨Z1945,(R (R Z5863 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2731,(R (R Z7229 u35 35) u99 99),Z2731,Z2731⟩⟩,⟨⟨(R u76 Z499 76),Z4147,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1362,(R (R Z5309 u56 56) u120 120),Z1362,Z1362⟩,⟨Z2159,Z6218,Z2159,Z2159⟩,⟨Z3031,(R (R Z7531 u35 35) u99 99),Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3321,(R (R Z7738 u35 35) u99 99),(R u65 Z27 65)⟩,⟨(R Z907 u20 20),Z4503,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1501 29),Z5527,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),(R Z6644 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3572,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1077 93),(R (R Z4711 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1754,Z5724,Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R Z6994 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z369,Z3850,Z369,Z369⟩,⟨Z1209,Z5116,Z1209,Z1209⟩,⟨Z1973,(R (R Z5994 u35 35) u99 99),Z1973,Z1973⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R (R Z7258 u35 35) u99 99) u108 108),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u76 Z545 76),Z4206,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1395,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1395,Z1395⟩,⟨Z2196,Z6402,Z2196,Z2196⟩,⟨Z3052,Z7589,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R (R (R Z7777 u35 35) u99 99) u108 108),(R u1 Z44 1)⟩,⟨(R Z957 u20 20),(R (R Z4540 u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1552 u126 126),(R Z5575 u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2421 109),(R (R Z6809 u35 35) u99 99),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z272,Z3633,Z272,Z272⟩,⟨Z1124,(R Z4785 u20 20),Z1124,Z1124⟩,⟨Z1835,Z5751,Z1835,Z1835⟩,⟨(R u113 Z2605 113),Z7056,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z391,Z3979,Z391,Z391⟩,⟨(R Z1251 u120 120),(R (R Z5161 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2043,Z6055,Z2043,Z2043⟩,⟨Z2946,(R (R Z7334 u35 35) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4294 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1417,(R (R (R Z5412 u20 20) u56 56) u120 120),Z1417,Z1417⟩,⟨Z2248,Z6470,Z2248,Z2248⟩,⟨Z3068,Z7638,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,Z7809,(R u1 Z91 1)⟩,⟨Z988,(R (R Z4607 u56 56) u120 120),Z988,Z988⟩,⟨(R u93 Z1590 93),Z5610,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),(R (R Z6851 u35 35) u99 99),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z297,Z3719,Z297,Z297⟩,⟨Z1147,(R Z4857 u126 126),Z1147,Z1147⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5813 u56 56) u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2669,(R (R Z7137 u35 35) u99 99),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4033 u56 56) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1322,(R (R Z5231 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u45 Z2084 45),(R (R Z6134 u35 35) u99 99),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2995 u126 126),(R (R Z7365 u35 35) u99 99),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z724,(R Z4362 u126 126),Z724,Z724⟩,⟨Z1450,Z5455,Z1450,Z1450⟩,⟨(R u45 Z2304 45),(R (R Z6535 u35 35) u99 99),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7661,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3270 64),Z7706,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4459,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1488 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),(R (R Z6582 u35 35) u99 99),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u76 Z175 76),Z3506,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1035,Z4684,Z1035,Z1035⟩,⟨Z1712,(R (R Z5698 u56 56) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6971,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3797,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1186,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1186,Z1186⟩,⟨Z1951,(R Z5868 u126 126),Z1951,Z1951⟩,⟨(R Z2756 u56 56),Z7235,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z510,Z4167,Z510,Z510⟩,⟨Z1368,(R Z5313 u20 20),Z1368,Z1368⟩,⟨Z2172,Z6288,Z2172,Z2172⟩,⟨Z3035,(R (R Z7535 u35 35) u99 99),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3327,Z7743,(R u65 Z31 65)⟩,⟨Z923,Z4510,Z923,Z923⟩,⟨(R u29 Z1505 29),Z5531,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2381 u126 126),Z6668,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z3585,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,(R (R (R Z4716 u56 56) u120 120) u126 126),Z1091,Z1091⟩,⟨Z1759,(R Z5736 u126 126),Z1759,Z1759⟩,⟨(R u113 Z2557 113),(R (R Z7003 u35 35) u99 99),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3866,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5134 u56 56) u120 120),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u103 Z2006 103),(R Z6004 u108 108),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2830 103),(R (R Z7263 u35 35) u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z557,(R (R Z4238 u56 56) u120 120),Z557,Z557⟩,⟨Z1402,(R Z5373 u20 20),Z1402,Z1402⟩,⟨Z2212,Z6418,Z2212,Z2212⟩,⟨Z3056,(R (R Z7599 u35 35) u99 99),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3392,(R (R Z7782 u35 35) u99 99),(R u65 Z64 65)⟩,⟨Z967,Z4550,Z967,Z967⟩,⟨(R u29 Z1556 29),Z5580,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R Z6822 u108 108),Z2435,Z2435⟩⟩,⟨⟨Z283,Z3641,Z283,Z283⟩,⟨Z1135,(R (R (R Z4795 u20 20) u56 56) u120 120),Z1135,Z1135⟩,⟨Z1856,(R (R Z5779 u56 56) u120 120),Z1856,Z1856⟩,⟨(R Z2626 u99 99),Z7095,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z395,Z3992,Z395,Z395⟩,⟨(R u29 Z1255 29),(R Z5176 u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z6068 u35 35) u99 99),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2965,Z7338,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4306 u20 20) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1436 u12 12),(R Z5416 u20 20),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2256,Z6488,Z2256,Z2256⟩,⟨Z3072,Z7644,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,(R Z4616 u126 126),Z1019,Z1019⟩,⟨(R u93 Z1594 93),(R (R Z5643 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),(R Z6856 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z302,Z3729,Z302,Z302⟩,⟨Z1155,(R (R Z4864 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5845 u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2676 u120 120),(R (R Z7141 u35 35) u99 99),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z466,Z4039,Z466,Z466⟩,⟨Z1342,Z5259,Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z6146,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R Z7381 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),Z4375,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1454,Z5463,Z1454,Z1454⟩,⟨(R u109 Z2313 109),(R Z6543 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7670 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3277 64),(R Z7715 u108 108),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4471,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1492 93),(R (R (R Z5504 u56 56) u120 120) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),(R (R Z6590 u35 35) u99 99),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u76 Z181 76),Z3536,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1039,(R (R Z4694 u56 56) u120 120),Z1039,Z1039⟩,⟨Z1730,(R (R Z5704 u56 56) u120 120),Z1730,Z1730⟩,⟨(R u49 Z2529 49),Z6979,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z353,Z3813,Z353,Z353⟩,⟨Z1195,Z5093,Z1195,Z1195⟩,⟨Z1963,Z5954,Z1963,Z1963⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7241 u108 108),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z530,(R (R Z4175 u56 56) u120 120),Z530,Z530⟩,⟨Z1380,(R Z5320 u20 20),Z1380,Z1380⟩,⟨(R Z2183 u108 108),(R (R Z6365 u35 35) u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3043,(R Z7549 u108 108),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R Z7751 u108 108),(R u1 Z36 1)⟩,⟨Z928,Z4516,Z928,Z928⟩,⟨(R u29 Z1509 29),(R Z5540 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),Z6721,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z249,Z3595,Z249,Z249⟩,⟨Z1108,(R Z4723 u126 126),Z1108,Z1108⟩,⟨Z1763,(R Z5741 u126 126),Z1763,Z1763⟩,⟨(R u49 Z2576 49),Z7010,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u80 Z381 80),Z3875,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1232,Z5145,Z1232,Z1232⟩,⟨(R u103 (R Z2024 u99 99) 103),Z6024,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R Z2835 u120 120),Z7284,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4247 u126 126),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1406,(R Z5381 u20 20),Z1406,Z1406⟩,⟨(R (R Z2237 u99 99) u108 108),Z6444,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3060,(R (R Z7603 u35 35) u99 99),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3413,(R (R Z7788 u35 35) u99 99),(R u65 Z68 65)⟩,⟨Z971,Z4566,Z971,Z971⟩,⟨(R u29 Z1566 29),(R Z5584 u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2470 80),(R Z6832 u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z289,Z3691,Z289,Z289⟩,⟨Z1139,Z4816,Z1139,Z1139⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5786 u126 126),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7119 u35 35) u99 99),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u80 Z399 80),Z4010,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1287 93),(R Z5185 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2060 103),Z6078,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2972,Z7345,Z2972,Z2972⟩⟩,⟨⟨(R Z692 u16 16),Z4316,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1441,Z5434,Z1441,Z1441⟩,⟨(R Z2266 u12 12),(R (R Z6500 u35 35) u99 99),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3093,(R (R Z7652 u35 35) u99 99),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,(R (R Z4658 u56 56) u120 120),Z1023,Z1023⟩,⟨(R Z1627 u16 16),(R (R (R Z5648 u56 56) u120 120) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2511 113),(R Z6864 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z308,Z3738,Z308,Z308⟩,⟨Z1167,(R (R Z4890 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1927,(R Z5850 u126 126),Z1927,Z1927⟩,⟨(R Z2680 u120 120),(R Z7152 u108 108),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R Z481 u12 12),Z4047,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1353,(R (R Z5281 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2136,Z6178,Z2136,Z2136⟩,⟨Z3012,(R (R Z7503 u35 35) u99 99),Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4402,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u76 Z1458 76),Z5472,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2317 109),Z6554,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,Z7689,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R (R (R Z7734 u35 35) u99 99) u108 108),(R u65 Z23 65)⟩,⟨Z901,Z4496,Z901,Z901⟩,⟨(R u93 Z1496 93),(R (R Z5517 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),(R Z6630 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u76 Z187 76),Z3545,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u29 Z1044 29),Z4700,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1737,Z5714,Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z6986,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z359,Z3823,Z359,Z359⟩,⟨Z1199,Z5110,Z1199,Z1199⟩,⟨Z1967,Z5974,Z1967,Z1967⟩,⟨(R Z2785 u126 126),Z7249,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4190 u20 20),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1384,(R Z5342 u20 20),Z1384,Z1384⟩,⟨Z2187,(R Z6374 u108 108),Z2187,Z2187⟩,⟨Z3048,Z7573,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3355,(R (R Z7771 u35 35) u99 99),(R u1 Z40 1)⟩,⟨Z933,Z4536,Z933,Z933⟩,⟨(R u93 Z1529 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6770 u35 35) u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z263,Z3616,Z263,Z263⟩,⟨Z1116,(R (R Z4764 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1831,(R (R Z5747 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u49 Z2588 49),(R Z7017 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z386,Z3881,Z386,Z386⟩,⟨Z1241,(R (R Z5153 u56 56) u120 120),Z1241,Z1241⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6046,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u113 Z2933 113),Z7320,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4258 u20 20),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1410,(R Z5400 u20 20),Z1410,Z1410⟩,⟨(R Z2241 u99 99),(R (R Z6460 u35 35) u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u64 Z3064 64),(R (R Z7634 u35 35) u99 99),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨Z87,Z3430,(R Z7798 u108 108),Z87⟩,⟨Z983,(R Z4584 u126 126),Z983,Z983⟩,⟨(R u93 Z1580 93),Z5603,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),(R Z6841 u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z293,Z3710,Z293,Z293⟩,⟨Z1143,Z4839,Z1143,Z1143⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R Z5807 u56 56) u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2662,Z7125,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z434 65),Z4027,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1304,(R (R Z5189 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2067,Z6114,Z2067,Z2067⟩,⟨Z2987,Z7357,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z708 80),Z4336,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u76 Z1445 76),Z5444,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2299 45),Z6516,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7656 u35 35) u99 99),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨Z148,Z3493,Z148,Z148⟩,⟨Z1027,(R Z4667 u126 126),Z1027,Z1027⟩,⟨(R u80 Z1646 80),(R (R Z5659 u56 56) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2515 113),Z6912,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3759,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1175,(R (R Z4900 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1937,(R (R Z5857 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z7210,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4135,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1357,(R Z5305 u126 126),Z1357,Z1357⟩,⟨Z2154,(R (R Z6198 u35 35) u99 99),Z2154,Z2154⟩,⟨Z3026,(R (R Z7513 u35 35) u99 99),Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4415 u126 126),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1472 29),Z5478,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),Z6564,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3258 u128 128),(R (R Z7697 u35 35) u99 99),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3265 64),(R (R Z7702 u35 35) u99 99),(R u1 Z5 1)⟩,⟨(R u80 (R u76 Z822 76) 80),Z4432,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1485 93),(R Z5492 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z6576 u35 35) u99 99) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3501,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1032,(R (R Z4678 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5689 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z6954,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3793,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1181,(R Z5078 u20 20),Z1181,Z1181⟩,⟨Z1946,(R (R (R Z5864 u56 56) u120 120) u126 126),Z1946,Z1946⟩,⟨Z2734,Z7230,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z500 76),Z4152,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1363,(R Z5310 u126 126),Z1363,Z1363⟩,⟨Z2161,Z6222,Z2161,Z2161⟩,⟨Z3032,(R (R (R Z7532 u35 35) u99 99) u108 108),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3323,(R (R Z7739 u35 35) u99 99),(R u65 Z28 65)⟩,⟨Z920,Z4504,Z920,Z920⟩,⟨(R u29 Z1502 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),(R Z6648 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3575,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R (R Z4712 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1755,Z5733,Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z6995,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z372,Z3854,Z372,Z372⟩,⟨Z1215,(R (R Z5123 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1974,(R (R Z5996 u35 35) u99 99),Z1974,Z1974⟩,⟨(R u103 Z2827 103),(R (R Z7259 u35 35) u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u76 Z546 76),Z4210,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1396,(R Z5360 u20 20),Z1396,Z1396⟩,⟨Z2199,Z6410,Z2199,Z2199⟩,⟨(R u64 Z3053 64),Z7592,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3382,(R (R (R Z7778 u35 35) u99 99) u108 108),(R u1 Z45 1)⟩,⟨(R Z959 u20 20),Z4542,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1553,(R (R Z5577 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6812,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z276,Z3635,Z276,Z276⟩,⟨Z1132,(R Z4788 u20 20),Z1132,Z1132⟩,⟨Z1836,Z5754,Z1836,Z1836⟩,⟨(R u113 Z2612 113),(R (R Z7059 u35 35) u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z392,Z3982,Z392,Z392⟩,⟨(R Z1252 u120 120),Z5162,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2045,Z6058,Z2045,Z2045⟩,⟨Z2958,Z7335,Z2958,Z2958⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4298 u20 20) u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1420,(R (R (R (R Z5413 u20 20) u56 56) u120 120) u126 126),Z1420,Z1420⟩,⟨Z2250,Z6472,Z2250,Z2250⟩,⟨(R u64 Z3069 64),Z7640,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3456,(R Z7820 u108 108),(R u1 Z99 1)⟩,⟨Z1016,(R (R Z4608 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u93 Z1591 93),Z5618,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),(R (R Z6852 u35 35) u99 99),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z298,Z3724,Z298,Z298⟩,⟨Z1148,Z4861,Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R Z5814 u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2670,(R (R (R Z7138 u35 35) u99 99) u108 108),Z2670,Z2670⟩⟩,⟨⟨Z455,(R (R Z4034 u56 56) u120 120),Z455,Z455⟩,⟨Z1323,(R Z5233 u126 126),Z1323,Z1323⟩,⟨(R u109 Z2110 109),(R (R Z6136 u35 35) u99 99),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2996,(R (R Z7366 u35 35) u99 99),Z2996,Z2996⟩⟩,⟨⟨(R Z745 u16 16),(R Z4363 u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u76 Z1451 76),Z5457,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2306 45),(R (R Z6536 u35 35) u99 99),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7662,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u64 Z3271 64),Z7707,(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4462 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1489 93),Z5500,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R (R Z6584 u35 35) u99 99),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u76 Z176 76),Z3527,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1036,(R Z4687 u126 126),Z1036,Z1036⟩,⟨Z1723,(R Z5700 u126 126),Z1723,Z1723⟩,⟨(R u49 Z2525 49),(R (R Z6973 u35 35) u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3799,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1187,(R Z5087 u20 20),Z1187,Z1187⟩,⟨Z1956,(R (R (R Z5869 u56 56) u120 120) u126 126),Z1956,Z1956⟩,⟨(R Z2757 u56 56),Z7238,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z512,Z4170,Z512,Z512⟩,⟨Z1369,(R Z5314 u20 20),Z1369,Z1369⟩,⟨Z2179,Z6350,Z2179,Z2179⟩,⟨Z3037,(R (R Z7536 u35 35) u99 99),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3328,Z7745,(R u65 Z32 65)⟩,⟨Z924,Z4511,Z924,Z924⟩,⟨(R u29 Z1506 29),Z5537,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z6680,Z2382,Z2382⟩⟩,⟨⟨(R u65 Z233 65),Z3586,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R (R Z4718 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1760,Z5737,Z1760,Z1760⟩,⟨(R u113 Z2558 113),(R (R Z7004 u35 35) u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3868,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1228,Z5139,Z1228,Z1228⟩,⟨(R u103 Z2007 103),Z6006,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2831,(R Z7265 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z564,(R (R Z4239 u56 56) u120 120),Z564,Z564⟩,⟨Z1403,(R Z5375 u20 20),Z1403,Z1403⟩,⟨(R Z2215 u35 35),Z6426,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u64 Z3057 64),(R (R Z7600 u35 35) u99 99),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3393,(R (R Z7783 u35 35) u99 99),(R u65 Z65 65)⟩,⟨Z968,Z4551,Z968,Z968⟩,⟨(R u29 Z1557 29),(R (R Z5581 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2446,Z6826,Z2446,Z2446⟩⟩,⟨⟨Z285,Z3661,Z285,Z285⟩,⟨Z1136,Z4803,Z1136,Z1136⟩,⟨Z1857,(R (R Z5783 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2628,(R (R Z7098 u35 35) u99 99),Z2628,Z2628⟩⟩,⟨⟨(R u80 Z396 80),Z4003,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u29 Z1266 29),(R (R Z5179 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2056 u56 56),Z6070,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2968,Z7341,Z2968,Z2968⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4307 u20 20) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5422,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2259,Z6494,Z2259,Z2259⟩,⟨Z3080,(R Z7645 u108 108),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1020,Z4619,Z1020,Z1020⟩,⟨(R u93 Z1595 93),Z5644,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),Z6858,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z303,Z3732,Z303,Z303⟩,⟨Z1158,(R (R Z4872 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u109 Z1917 109),(R (R Z5847 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2677 u120 120),(R (R Z7142 u35 35) u99 99),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z477,(R Z4042 u126 126),Z477,Z477⟩,⟨Z1347,Z5263,Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z6154,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3005,(R (R Z7492 u35 35) u99 99),Z3005,Z3005⟩⟩,⟨⟨(R u80 Z755 80),Z4387,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u76 Z1455 76),Z5464,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2314 109),(R Z6544 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3169 64),Z7675,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3280 64),Z7720,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4476,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1493 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),(R (R Z6592 u35 35) u99 99),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u76 Z182 76),Z3538,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1040,(R (R Z4695 u56 56) u120 120),Z1040,Z1040⟩,⟨Z1734,Z5706,Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z6982,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z354,Z3816,Z354,Z354⟩,⟨Z1196,(R (R Z5098 u56 56) u120 120),Z1196,Z1196⟩,⟨Z1964,Z5958,Z1964,Z1964⟩,⟨(R (R Z2782 u120 120) u126 126),Z7243,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z531,Z4179,Z531,Z531⟩,⟨Z1381,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1381,Z1381⟩,⟨(R Z2184 u108 108),(R (R Z6366 u35 35) u99 99),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3044,Z7567,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,Z7756,(R u1 Z37 1)⟩,⟨Z930,Z4526,Z930,Z930⟩,⟨(R u29 Z1510 29),Z5541,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),(R (R Z6722 u35 35) u99 99),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z255,Z3613,Z255,Z255⟩,⟨Z1111,Z4726,Z1111,Z1111⟩,⟨Z1818,(R (R Z5743 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z7011,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z383,Z3878,Z383,Z383⟩,⟨Z1233,(R Z5146 u126 126),Z1233,Z1233⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6030,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u49 Z2895 49),(R (R Z7311 u35 35) u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4250,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1407,(R (R (R Z5386 u20 20) u56 56) u120 120),Z1407,Z1407⟩,⟨(R Z2238 u108 108),Z6454,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3061,(R Z7605 u108 108),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,(R (R Z7789 u35 35) u99 99),(R u65 Z69 65)⟩,⟨Z972,Z4568,Z972,Z972⟩,⟨(R u29 Z1567 29),Z5585,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2476 80),Z6834,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z290,Z3694,Z290,Z290⟩,⟨Z1140,(R (R Z4822 u56 56) u120 120),Z1140,Z1140⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5788 u126 126),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R Z2652 u20 20),Z7120,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z402,Z4011,Z402,Z402⟩,⟨(R u93 Z1292 93),Z5186,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2061 103),Z6082,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2975,(R Z7346 u108 108),Z2975,Z2975⟩⟩,⟨⟨(R Z693 u16 16),Z4330,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u76 Z1442 76),Z5436,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2267 u12 12),(R Z6507 u108 108),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R (R Z7653 u35 35) u99 99) u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3488,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1024,(R (R Z4660 u56 56) u120 120),Z1024,Z1024⟩,⟨(R u80 Z1638 80),(R (R Z5649 u56 56) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2512 113),(R Z6866 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z314,Z3741,Z314,Z314⟩,⟨Z1169,(R (R Z4894 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1930,(R (R Z5853 u56 56) u120 120),Z1930,Z1930⟩,⟨(R u49 Z2682 49),(R Z7155 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z483 u12 12),Z4122,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1354,(R (R Z5294 u56 56) u120 120),Z1354,Z1354⟩,⟨Z2150,Z6182,Z2150,Z2150⟩,⟨Z3018,Z7507,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4406 u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u76 Z1459 76),Z5474,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2318 109),Z6558,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3216 64),(R Z7690 u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R (R Z7735 u35 35) u99 99),(R u65 Z24 65)⟩,⟨(R Z904 u20 20),(R (R Z4498 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1497 93),(R Z5519 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),(R Z6636 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z190,Z3546,Z190,Z190⟩,⟨(R u29 Z1056 29),(R Z4702 u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1749,Z5718,Z1749,Z1749⟩,⟨(R u113 Z2550 113),Z6987,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z363,Z3830,Z363,Z363⟩,⟨Z1201,(R (R Z5111 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1969,Z5980,Z1969,Z1969⟩,⟨(R (R Z2786 u120 120) u126 126),Z7252,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u76 Z541 76),Z4194,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1385,(R (R (R Z5348 u20 20) u56 56) u120 120),Z1385,Z1385⟩,⟨(R Z2188 u108 108),Z6378,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3049,Z7576,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R (R Z7772 u35 35) u99 99),(R u1 Z41 1)⟩,⟨Z934,(R (R Z4537 u56 56) u120 120),Z934,Z934⟩,⟨(R u93 Z1531 93),(R (R Z5568 u56 56) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2411 109),Z6796,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z267,Z3618,Z267,Z267⟩,⟨Z1117,Z4765,Z1117,Z1117⟩,⟨Z1832,(R (R (R Z5748 u56 56) u120 120) u126 126),Z1832,Z1832⟩,⟨(R u49 Z2590 49),(R Z7019 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u80 Z387 80),Z3885,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1248,(R Z5155 u126 126),Z1248,Z1248⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6050,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u113 Z2934 113),(R (R Z7323 u35 35) u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4276 u20 20),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1411,(R (R (R Z5404 u20 20) u56 56) u120 120),Z1411,Z1411⟩,⟨Z2243,Z6462,Z2243,Z2243⟩,⟨(R u64 Z3065 64),Z7635,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨Z88,Z3451,(R Z7800 u108 108),Z88⟩,⟨Z984,Z4588,Z984,Z984⟩,⟨(R u93 Z1581 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),(R (R Z6848 u35 35) u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z294,Z3715,Z294,Z294⟩,⟨Z1144,Z4842,Z1144,Z1144⟩,⟨(R Z1870 u108 108),(R Z5809 u126 126),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2663,(R (R Z7128 u35 35) u99 99),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z441 65),Z4030,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1307,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1307,Z1307⟩,⟨Z2069,Z6118,Z2069,Z2069⟩,⟨Z2988,(R (R Z7362 u35 35) u99 99),Z2988,Z2988⟩⟩,⟨⟨(R u80 Z711 80),Z4350,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u76 Z1447 76),Z5445,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2300 45),Z6524,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7657 u35 35) u99 99),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3495,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1028,(R Z4668 u126 126),Z1028,Z1028⟩,⟨(R Z1654 u128 128),Z5660,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2516 113),(R (R Z6923 u35 35) u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3763,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1177,Z5062,Z1177,Z1177⟩,⟨Z1940,(R (R (R Z5858 u56 56) u120 120) u126 126),Z1940,Z1940⟩,⟨(R u113 Z2713 113),(R (R Z7218 u35 35) u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z491,Z4136,Z491,Z491⟩,⟨Z1358,Z5306,Z1358,Z1358⟩,⟨Z2156,(R (R Z6200 u35 35) u99 99),Z2156,Z2156⟩,⟨Z3028,Z7516,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4418,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1473 29),(R Z5479 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R (R Z6570 u35 35) u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3259 u128 128),(R (R (R Z7698 u35 35) u99 99) u108 108),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3267 64),(R (R Z7703 u35 35) u99 99),(R u1 Z7 1)⟩,⟨(R u80 Z823 80),Z4450,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1486 93),Z5493,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),(R (R Z6578 u35 35) u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3503,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1033,(R (R Z4679 u56 56) u120 120),Z1033,Z1033⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5694 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6956,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z341 103),Z3794,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1182,(R Z5079 u20 20),Z1182,Z1182⟩,⟨Z1947,(R (R Z5865 u56 56) u120 120),Z1947,Z1947⟩,⟨Z2754,(R Z7231 u108 108),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z501 76),Z4155,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1364,Z5311,Z1364,Z1364⟩,⟨Z2170,(R (R Z6258 u35 35) u99 99),Z2170,Z2170⟩,⟨Z3033,(R (R Z7533 u35 35) u99 99),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3324,(R Z7741 u108 108),(R u65 Z29 65)⟩,⟨Z921,(R Z4506 u126 126),Z921,Z921⟩,⟨(R u29 Z1503 29),Z5529,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6658,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3581,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4714 u56 56) u120 120) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1756,(R (R Z5734 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2555 113),(R (R Z7001 u35 35) u99 99),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3855,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5127,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1975,Z5998,Z1975,Z1975⟩,⟨Z2828,(R (R Z7260 u35 35) u99 99),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z547 76),Z4216,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1400,(R Z5368 u20 20),Z1400,Z1400⟩,⟨(R Z2210 u35 35),(R (R Z6414 u35 35) u99 99),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3054,(R (R Z7597 u35 35) u99 99),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3384,(R (R (R Z7779 u35 35) u99 99) u108 108),(R u65 Z62 65)⟩,⟨(R Z960 u20 20),(R Z4546 u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1554 29),Z5578,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6820 u35 35) u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z277,Z3637,Z277,Z277⟩,⟨Z1133,(R Z4789 u20 20),Z1133,Z1133⟩,⟨Z1837,(R (R Z5757 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2614 113),Z7083,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u80 Z393 80),(R Z3986 u20 20),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R Z1253 u120 120),Z5164,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2048,Z6062,Z2048,Z2048⟩,⟨Z2959,(R Z7336 u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1426,(R (R (R Z5414 u20 20) u56 56) u120 120),Z1426,Z1426⟩,⟨Z2253,Z6474,Z2253,Z2253⟩,⟨(R u64 Z3070 64),Z7641,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3458,(R Z7824 u108 108),(R u1 Z100 1)⟩,⟨Z1017,Z4611,Z1017,Z1017⟩,⟨(R u93 Z1592 93),(R (R Z5621 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),(R (R Z6853 u35 35) u99 99),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z299,Z3725,Z299,Z299⟩,⟨Z1149,Z4862,Z1149,Z1149⟩,⟨(R u109 Z1906 109),(R (R Z5839 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2674,(R (R Z7139 u35 35) u99 99),Z2674,Z2674⟩⟩,⟨⟨Z459,(R (R Z4035 u56 56) u120 120),Z459,Z459⟩,⟨Z1327,(R (R Z5243 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u109 Z2115 109),Z6138,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2997 u126 126),(R (R Z7368 u35 35) u99 99),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4366,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1452,(R (R Z5460 u56 56) u120 120),Z1452,Z1452⟩,⟨(R u45 Z2307 45),Z6538,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7664,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3274 64),Z7709,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4466,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1490 93),(R Z5501 u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),(R (R Z6586 u35 35) u99 99),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u76 Z178 76),Z3528,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1037,Z4691,Z1037,Z1037⟩,⟨Z1725,(R (R Z5702 u56 56) u120 120),Z1725,Z1725⟩,⟨(R u49 Z2526 49),Z6974,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3800,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1191,Z5091,Z1191,Z1191⟩,⟨Z1961,(R (R Z5870 u56 56) u120 120),Z1961,Z1961⟩,⟨Z2770,(R (R Z7239 u35 35) u99 99),Z2770,Z2770⟩⟩,⟨⟨Z524,Z4171,Z524,Z524⟩,⟨Z1370,(R Z5316 u20 20),Z1370,Z1370⟩,⟨Z2180,Z6354,Z2180,Z2180⟩,⟨Z3038,(R (R Z7537 u35 35) u99 99),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3333,(R Z7748 u108 108),(R u65 Z34 65)⟩,⟨Z926,Z4512,Z926,Z926⟩,⟨(R u29 Z1507 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6696,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z244,Z3589,Z244,Z244⟩,⟨Z1102,(R (R Z4720 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1761,Z5738,Z1761,Z1761⟩,⟨Z2574,(R (R Z7007 u35 35) u99 99),Z2574,Z2574⟩⟩,⟨⟨(R Z379 u16 16),Z3873,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1229,Z5143,Z1229,Z1229⟩,⟨(R u103 Z2012 103),Z6008,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u103 Z2832 103),Z7269,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4240 u56 56) u120 120),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1404,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1404,Z1404⟩,⟨Z2231,Z6432,Z2231,Z2231⟩,⟨(R u64 Z3058 64),(R (R Z7601 u35 35) u99 99),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,(R (R Z7785 u35 35) u99 99),(R u65 Z66 65)⟩,⟨Z969,Z4556,Z969,Z969⟩,⟨(R u29 Z1564 29),(R (R (R Z5582 u56 56) u120 120) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u64 Z2452 64),(R (R Z6830 u35 35) u99 99),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z286,Z3672,Z286,Z286⟩,⟨Z1137,(R (R Z4809 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1860,(R (R (R Z5784 u56 56) u120 120) u126 126),Z1860,Z1860⟩,⟨(R Z2649 u56 56),Z7107,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u80 Z397 80),Z4006,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1281 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2057 103),(R Z6074 u108 108),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2969,Z7343,Z2969,Z2969⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4310 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z5427 u56 56) u120 120),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R Z2264 u12 12),Z6496,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3082,Z7646,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1021,Z4654,Z1021,Z1021⟩,⟨Z1606,(R Z5645 u126 126),Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6860,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z305,Z3733,Z305,Z305⟩,⟨Z1160,Z4873,Z1160,Z1160⟩,⟨Z1924,(R (R (R Z5848 u56 56) u120 120) u126 126),Z1924,Z1924⟩,⟨Z2678,(R (R Z7143 u35 35) u99 99),Z2678,Z2678⟩⟩,⟨⟨Z478,(R Z4043 u126 126),Z478,Z478⟩,⟨Z1348,(R (R Z5264 u56 56) u120 120),Z1348,Z1348⟩,⟨(R u109 Z2128 109),Z6156,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3006,Z7496,Z3006,Z3006⟩⟩,⟨⟨Z776,Z4388,Z776,Z776⟩,⟨(R u76 Z1456 76),Z5466,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2315 109),Z6546,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3173 64),Z7685,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3283 64),Z7724,(R u65 Z21 65)⟩,⟨Z883,Z4492,Z883,Z883⟩,⟨(R u93 Z1494 93),Z5507,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),(R (R Z6594 u35 35) u99 99),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u76 Z184 76),Z3540,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1041,(R (R Z4696 u56 56) u120 120),Z1041,Z1041⟩,⟨Z1735,Z5710,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6984,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z356,Z3818,Z356,Z356⟩,⟨Z1197,Z5099,Z1197,Z1197⟩,⟨Z1965,Z5962,Z1965,Z1965⟩,⟨(R Z2783 u120 120),Z7245,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4183 u126 126),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1382,(R Z5329 u20 20),Z1382,Z1382⟩,⟨(R Z2185 u108 108),(R (R Z6367 u35 35) u99 99),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3046,(R (R Z7569 u35 35) u99 99),Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R (R (R Z7769 u35 35) u99 99) u108 108),(R u1 Z38 1)⟩,⟨Z931,Z4530,Z931,Z931⟩,⟨(R u93 Z1527 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),(R (R Z6739 u35 35) u99 99),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z261,Z3614,Z261,Z261⟩,⟨Z1113,(R Z4730 u126 126),Z1113,Z1113⟩,⟨Z1829,(R Z5745 u126 126),Z1829,Z1829⟩,⟨(R u49 Z2579 49),Z7013,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u80 Z384 80),Z3879,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1238,Z5147,Z1238,Z1238⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6034,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u113 Z2921 113),(R Z7313 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z599 76),Z4251,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1408,(R Z5389 u20 20),Z1408,Z1408⟩,⟨(R (R Z2239 u99 99) u108 108),Z6456,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3062,(R Z7615 u108 108),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3422,(R (R Z7792 u35 35) u99 99),(R u65 Z70 65)⟩,⟨Z979,(R (R Z4575 u56 56) u120 120),Z979,Z979⟩,⟨(R u29 Z1568 29),(R Z5586 u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6839 u35 35) u99 99),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z291,Z3707,Z291,Z291⟩,⟨Z1141,(R Z4824 u126 126),Z1141,Z1141⟩,⟨(R Z1867 u99 99),(R (R Z5798 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z7121 u108 108),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4012,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),(R (R Z5187 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2063 103),Z6084,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2976,(R (R Z7353 u35 35) u99 99),Z2976,Z2976⟩⟩,⟨⟨(R Z694 u16 16),Z4332,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1443,(R (R Z5439 u56 56) u120 120),Z1443,Z1443⟩,⟨(R Z2268 u12 12),(R Z6508 u108 108),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7654 u35 35) u99 99),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3489,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1025,Z4663,Z1025,Z1025⟩,⟨(R u80 Z1640 80),(R Z5650 u126 126),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2513 113),(R (R Z6892 u35 35) u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z317,Z3756,Z317,Z317⟩,⟨Z1170,(R (R Z4898 u56 56) u120 120),Z1170,Z1170⟩,⟨Z1934,(R Z5855 u126 126),Z1934,Z1934⟩,⟨(R u49 Z2687 49),Z7176,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4126 u20 20),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1355,(R (R Z5299 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2151,Z6190,Z2151,Z2151⟩,⟨Z3021,Z7509,Z3021,Z3021⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4411,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1461,Z5476,Z1461,Z1461⟩,⟨(R u109 Z2319 109),Z6560,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3237,Z7692,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R (R Z7736 u35 35) u99 99),(R u65 Z25 65)⟩,⟨(R Z905 u20 20),(R (R Z4499 u56 56) u120 120),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1499 93),Z5521,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),(R Z6638 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z194,Z3547,Z194,Z194⟩,⟨(R u93 Z1070 93),Z4706,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1751,(R (R Z5721 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2551 113),(R (R Z6992 u35 35) u99 99),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z365,Z3843,Z365,Z365⟩,⟨Z1203,Z5112,Z1203,Z1203⟩,⟨Z1971,Z5990,Z1971,Z1971⟩,⟨Z2787,Z7254,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z542 76),Z4198,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1386,(R Z5351 u20 20),Z1386,Z1386⟩,⟨Z2189,Z6382,Z2189,Z2189⟩,⟨Z3050,(R (R Z7579 u35 35) u99 99),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,(R (R Z7774 u35 35) u99 99),(R u1 Z42 1)⟩,⟨Z936,(R (R Z4538 u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1532 93),Z5569,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6797 u35 35) u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z268,Z3620,Z268,Z268⟩,⟨Z1119,(R (R Z4780 u56 56) u120 120),Z1119,Z1119⟩,⟨Z1833,(R (R Z5749 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z7041,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3888,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1249 u120 120),Z5156,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2030,Z6053,Z2030,Z2030⟩,⟨(R u113 Z2939 113),Z7332,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4278 u20 20),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1413,(R (R (R Z5408 u20 20) u56 56) u120 120),Z1413,Z1413⟩,⟨Z2244,Z6463,Z2244,Z2244⟩,⟨Z3066,(R Z7636 u108 108),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,Z7803,(R u1 Z89 1)⟩,⟨Z985,Z4599,Z985,Z985⟩,⟨(R u93 Z1582 93),Z5605,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2494 49),(R (R (R Z6849 u35 35) u99 99) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z295,Z3716,Z295,Z295⟩,⟨Z1145,(R (R Z4845 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1871,(R (R Z5811 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2664,Z7129,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z446 65),Z4031,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1310,Z5211,Z1310,Z1310⟩,⟨(R Z2082 u120 120),Z6122,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2993 u126 126),(R (R (R Z7363 u35 35) u99 99) u108 108),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4354 u56 56) u120 120),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1448,Z5447,Z1448,Z1448⟩,⟨(R u45 Z2302 45),Z6528,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7658 u35 35) u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3496,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1029,Z4674,Z1029,Z1029⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5662,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6927,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3765,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1178,Z5068,Z1178,Z1178⟩,⟨Z1941,(R (R Z5859 u56 56) u120 120),Z1941,Z1941⟩,⟨(R u113 Z2719 113),Z7227,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z497 76),Z4142,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1359,(R (R Z5307 u56 56) u120 120),Z1359,Z1359⟩,⟨Z2157,(R Z6206 u108 108),Z2157,Z2157⟩,⟨Z3029,Z7517,Z3029,Z3029⟩⟩,⟨⟨(R u80 Z818 80),Z4419,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1477 29),Z5480,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R (R Z6572 u35 35) u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3260 u128 128),(R (R Z7699 u35 35) u99 99),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3268 64),(R Z7705 u108 108),(R u1 Z8 1)⟩,⟨(R u80 Z827 80),(R (R Z4454 u56 56) u120 120),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u93 Z1487 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,(R (R Z6580 u35 35) u99 99),Z2329,Z2329⟩⟩,⟨⟨(R u76 Z172 76),Z3505,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1034,(R (R Z4680 u56 56) u120 120),Z1034,Z1034⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5695,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6966,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3795,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1184,(R Z5081 u20 20),Z1184,Z1184⟩,⟨Z1950,(R Z5866 u126 126),Z1950,Z1950⟩,⟨(R Z2755 u56 56),Z7233,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z504,Z4163,Z504,Z504⟩,⟨Z1366,(R Z5312 u126 126),Z1366,Z1366⟩,⟨Z2171,(R (R Z6260 u35 35) u99 99),Z2171,Z2171⟩,⟨Z3034,(R (R Z7534 u35 35) u99 99),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,Z7742,(R u65 Z30 65)⟩,⟨Z922,(R Z4507 u126 126),Z922,Z922⟩,⟨(R u29 Z1504 29),(R Z5530 u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),Z6664,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3582,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z4715 u56 56) u120 120) u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1757,Z5735,Z1757,Z1757⟩,⟨(R u113 Z2556 113),(R (R (R Z7002 u35 35) u99 99) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3861,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5131,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1976,(R Z6002 u108 108),Z1976,Z1976⟩,⟨(R u103 Z2829 103),(R (R Z7261 u35 35) u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z548 76),Z4234,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1401,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1401,Z1401⟩,⟨(R Z2211 u35 35),(R (R Z6416 u35 35) u99 99),(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3055,(R (R (R Z7598 u35 35) u99 99) u108 108),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3385,(R (R (R Z7780 u35 35) u99 99) u108 108),(R u65 Z63 65)⟩,⟨Z962,(R Z4547 u126 126),Z962,Z962⟩,⟨(R u29 Z1555 29),(R Z5579 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),Z6821,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z282,Z3639,Z282,Z282⟩,⟨Z1134,(R Z4792 u20 20),Z1134,Z1134⟩,⟨Z1838,(R (R Z5775 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u113 Z2616 113),(R (R Z7086 u35 35) u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u80 Z394 80),Z3990,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1254,(R (R Z5174 u56 56) u120 120),Z1254,Z1254⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6066 u35 35) u99 99),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2962,Z7337,Z2962,Z2962⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4302 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5415 u20 20) u126 126),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2254,Z6478,Z2254,Z2254⟩,⟨(R u64 Z3071 64),(R (R Z7643 u35 35) u99 99),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3460,Z7849,(R u1 Z102 1)⟩,⟨Z1018,(R Z4615 u126 126),Z1018,Z1018⟩,⟨(R u93 Z1593 93),(R (R Z5639 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R (R Z6854 u35 35) u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z300,Z3726,Z300,Z300⟩,⟨Z1154,Z4863,Z1154,Z1154⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5843 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2675 u120 120),(R (R Z7140 u35 35) u99 99),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z465,(R (R Z4036 u56 56) u120 120),Z465,Z465⟩,⟨Z1330,(R (R Z5254 u56 56) u120 120),Z1330,Z1330⟩,⟨(R u109 Z2116 109),(R Z6142 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2998 u126 126),(R Z7370 u108 108),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4367,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u76 Z1453 76),(R Z5462 u126 126),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u45 Z2312 45),(R Z6542 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7667 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3276 64),(R Z7713 u108 108),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4470,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1491 93),(R (R Z5503 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),(R (R Z6588 u35 35) u99 99),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z179,Z3531,Z179,Z179⟩,⟨Z1038,(R (R Z4693 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1727,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1727,Z1727⟩,⟨(R u49 Z2528 49),Z6977,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z347,Z3811,Z347,Z347⟩,⟨Z1193,Z5092,Z1193,Z1193⟩,⟨Z1962,(R (R (R Z5871 u56 56) u120 120) u126 126),Z1962,Z1962⟩,⟨Z2779,Z7240,Z2779,Z2779⟩⟩,⟨⟨Z529,(R (R Z4174 u56 56) u120 120),Z529,Z529⟩,⟨Z1374,(R Z5318 u20 20),Z1374,Z1374⟩,⟨Z2182,Z6362,Z2182,Z2182⟩,⟨Z3042,(R Z7547 u108 108),Z3042,Z3042⟩⟩⟩,⟨⟨⟨Z35,Z3335,(R Z7749 u108 108),Z35⟩,⟨Z927,Z4514,Z927,Z927⟩,⟨(R u29 Z1508 29),Z5539,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),Z6720,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z247,Z3591,Z247,Z247⟩,⟨Z1107,(R Z4722 u126 126),Z1107,Z1107⟩,⟨Z1762,(R (R Z5739 u56 56) u120 120),Z1762,Z1762⟩,⟨Z2575,(R Z7009 u108 108),Z2575,Z2575⟩⟩,⟨⟨Z380,Z3874,Z380,Z380⟩,⟨Z1230,(R (R Z5144 u56 56) u120 120),Z1230,Z1230⟩,⟨(R u103 Z2013 103),Z6014,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2833 103),(R Z7272 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4246 u126 126),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1405,(R Z5379 u20 20),Z1405,Z1405⟩,⟨(R (R Z2236 u99 99) u108 108),Z6434,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u64 Z3059 64),(R (R Z7602 u35 35) u99 99),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3401,(R (R Z7787 u35 35) u99 99),(R u65 Z67 65)⟩,⟨Z970,Z4564,Z970,Z970⟩,⟨(R u29 Z1565 29),(R (R Z5583 u56 56) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2457 u16 16),Z6831,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z288,Z3675,Z288,Z288⟩,⟨Z1138,Z4810,Z1138,Z1138⟩,⟨Z1863,(R (R Z5785 u56 56) u120 120),Z1863,Z1863⟩,⟨(R (R Z2650 u20 20) u56 56),(R (R Z7109 u35 35) u99 99),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z398,Z4009,Z398,Z398⟩,⟨(R u93 Z1286 93),Z5184,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2058 103),(R Z6076 u108 108),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2970,(R (R Z7344 u35 35) u99 99),Z2970,Z2970⟩⟩,⟨⟨Z671,Z4314,Z671,Z671⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5429 u126 126),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R Z2265 u12 12),(R (R Z6498 u35 35) u99 99),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3087,Z7649,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1022,Z4656,Z1022,Z1022⟩,⟨(R u64 Z1624 64),(R (R Z5647 u56 56) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2510 113),(R Z6863 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z306,Z3735,Z306,Z306⟩,⟨Z1161,(R (R Z4885 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1925,(R (R Z5849 u56 56) u120 120),Z1925,Z1925⟩,⟨(R Z2679 u120 120),(R Z7145 u108 108),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R Z480 u12 12),Z4046,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1350,(R (R Z5273 u56 56) u120 120),Z1350,Z1350⟩,⟨Z2133,Z6170,Z2133,Z2133⟩,⟨Z3009,Z7501,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4399,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1457,(R (R Z5469 u56 56) u120 120),Z1457,Z1457⟩,⟨(R u109 Z2316 109),Z6548,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,(R (R Z7688 u35 35) u99 99),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R Z3285 u56 56) 64),(R (R Z7733 u35 35) u99 99),(R u65 Z22 65)⟩,⟨Z900,Z4494,Z900,Z900⟩,⟨(R u93 Z1495 93),Z5514,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),(R (R Z6596 u35 35) u99 99),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u76 Z185 76),Z3542,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1042,Z4698,Z1042,Z1042⟩,⟨Z1736,(R (R Z5713 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z6985 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z357,Z3821,Z357,Z357⟩,⟨Z1198,Z5104,Z1198,Z1198⟩,⟨Z1966,Z5968,Z1966,Z1966⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7248 u35 35) u99 99),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z536 u12 12),Z4187,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1383,(R (R (R Z5336 u20 20) u56 56) u120 120),Z1383,Z1383⟩,⟨(R Z2186 u108 108),(R (R Z6368 u35 35) u99 99),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3047,(R Z7571 u108 108),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,(R (R Z7770 u35 35) u99 99),(R u1 Z39 1)⟩,⟨Z932,Z4534,Z932,Z932⟩,⟨(R u93 Z1528 93),Z5554,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),(R Z6757 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z262,Z3615,Z262,Z262⟩,⟨Z1114,(R Z4731 u126 126),Z1114,Z1114⟩,⟨Z1830,Z5746,Z1830,Z1830⟩,⟨(R u49 Z2586 49),(R Z7016 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z385,Z3880,Z385,Z385⟩,⟨Z1239,Z5152,Z1239,Z1239⟩,⟨(R u103 Z2027 103),Z6038,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2927 113),Z7315,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4254 u20 20),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1409,(R (R (R Z5399 u20 20) u56 56) u120 120),Z1409,Z1409⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z6458 u35 35) u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u64 Z3063 64),Z7630,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3427,(R Z7797 u108 108),(R u65 Z71 65)⟩,⟨Z980,(R (R Z4576 u56 56) u120 120),Z980,Z980⟩,⟨(R u29 Z1569 29),Z5601,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z6840,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z292,Z3708,Z292,Z292⟩,⟨Z1142,(R (R Z4834 u56 56) u120 120),Z1142,Z1142⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5803 u56 56) u120 120),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R (R Z2654 u20 20) u56 56),Z7122,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z429,Z4016,Z429,Z429⟩,⟨(R u93 Z1299 93),(R (R (R Z5188 u56 56) u120 120) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2065 103),Z6086,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2986,Z7354,Z2986,Z2986⟩⟩,⟨⟨(R Z695 u16 16),Z4334,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1444,Z5443,Z1444,Z1444⟩,⟨(R u45 Z2297 45),Z6512,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3102 u108 108),(R (R Z7655 u35 35) u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨Z141,Z3491,Z141,Z141⟩,⟨Z1026,Z4664,Z1026,Z1026⟩,⟨(R u80 Z1644 80),Z5651,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2514 113),Z6907,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3758,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1172,(R (R (R Z4899 u56 56) u120 120) u126 126),Z1172,Z1172⟩,⟨Z1936,Z5856,Z1936,Z1936⟩,⟨(R u49 Z2693 49),(R (R Z7206 u35 35) u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u76 Z488 76),Z4132,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1356,(R (R Z5303 u56 56) u120 120),Z1356,Z1356⟩,⟨Z2152,Z6194,Z2152,Z2152⟩,⟨Z3023,Z7512,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4414 u126 126),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u29 Z1470 29),(R (R Z5477 u56 56) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2320 109),Z6562,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3255,Z7694,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3320,(R (R Z7737 u35 35) u99 99),(R u65 Z26 65)⟩,⟨(R Z906 u20 20),(R (R Z4500 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1500,Z5526,Z1500,Z1500⟩,⟨(R u109 Z2357 109),(R Z6641 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3566,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),(R (R Z4710 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1753,(R Z5723 u126 126),Z1753,Z1753⟩,⟨(R u113 Z2552 113),Z6993,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z366,Z3847,Z366,Z366⟩,⟨Z1204,(R Z5113 u126 126),Z1204,Z1204⟩,⟨Z1972,Z5992,Z1972,Z1972⟩,⟨(R Z2809 u56 56),(R (R Z7257 u35 35) u99 99),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u76 Z543 76),Z4202,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1394,(R Z5353 u20 20),Z1394,Z1394⟩,⟨Z2193,Z6390,Z2193,Z2193⟩,⟨Z3051,(R (R Z7588 u35 35) u99 99),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3373,(R (R (R Z7776 u35 35) u99 99) u108 108),(R u1 Z43 1)⟩,⟨Z954,(R (R Z4539 u56 56) u120 120),Z954,Z954⟩,⟨(R u93 Z1534 93),(R (R Z5573 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),(R Z6799 u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z270,Z3632,Z270,Z270⟩,⟨Z1122,(R Z4784 u20 20),Z1122,Z1122⟩,⟨Z1834,(R Z5750 u126 126),Z1834,Z1834⟩,⟨(R u113 Z2603 113),(R (R Z7044 u35 35) u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3922,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1250 u120 120),Z5158,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2041,Z6054,Z2041,Z2041⟩,⟨Z2942,Z7333,Z2942,Z2942⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4280 u20 20),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1414,(R Z5409 u20 20),Z1414,Z1414⟩,⟨Z2247,(R Z6468 u108 108),Z2247,Z2247⟩,⟨Z3067,Z7637,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,Z7805,(R u1 Z90 1)⟩,⟨Z986,(R (R Z4606 u56 56) u120 120),Z986,Z986⟩,⟨(R u93 Z1583 93),(R Z5606 u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2495 49),(R (R Z6850 u35 35) u99 99),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z296,Z3718,Z296,Z296⟩,⟨Z1146,(R (R Z4855 u56 56) u120 120),Z1146,Z1146⟩,⟨(R Z1894 u39 39),(R (R (R Z5812 u56 56) u120 120) u126 126),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2668,(R Z7130 u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z447 65),Z4032,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1321,(R (R Z5218 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2083,Z6130,Z2083,Z2083⟩,⟨(R Z2994 u126 126),(R (R Z7364 u35 35) u99 99),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z722,(R (R Z4356 u56 56) u120 120),Z722,Z722⟩,⟨(R u76 Z1449 76),(R (R Z5450 u56 56) u120 120),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2303 45),(R (R Z6534 u35 35) u99 99),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7660 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3498,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1030,Z4676,Z1030,Z1030⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5668 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z6948,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3767,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1179,(R (R Z5069 u56 56) u120 120),Z1179,Z1179⟩,⟨Z1943,Z5861,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z7228,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z498 76),Z4146,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1360,(R (R (R Z5308 u56 56) u120 120) u126 126),Z1360,Z1360⟩,⟨Z2158,Z6210,Z2158,Z2158⟩,⟨Z3030,(R (R Z7522 u35 35) u99 99),Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4422,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1483 29),Z5489,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),(R (R (R Z6574 u35 35) u99 99) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3261 u128 128),(R (R Z7700 u35 35) u99 99),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28309 ok28309)
