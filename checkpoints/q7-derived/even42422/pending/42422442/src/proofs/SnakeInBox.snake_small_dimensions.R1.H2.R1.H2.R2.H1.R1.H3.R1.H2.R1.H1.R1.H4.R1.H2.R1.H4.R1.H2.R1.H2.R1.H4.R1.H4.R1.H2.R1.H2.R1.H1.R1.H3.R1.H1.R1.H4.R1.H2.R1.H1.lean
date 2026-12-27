import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s15717 : Store4 := (node (node (node (node (node (lf 1161938600137375748) (lf 3825524773) (lf 990909030104334484) (lf 100065222246416)) (node (lf 1006739467) (lf 1089971177462849682) (lf 7047258181) (lf 7822239228152575868956)) (node (lf 1543675923) (lf 4094074909) (lf 2007221) (lf 116560312827956)) (node (lf 1253401) (lf 114912455614661) (lf 3506497) (lf 11812503588))) (node (node (lf 4630683653) (lf 15772016811) (lf 5973401685) (lf 85772107743256)) (node (lf 95118293049483) (lf 134702859460757) (lf 6912794663) (lf 7822203200455068467230)) (node (lf 83418980840614172431630340) (lf 12819292319) (lf 16443580601) (lf 116561923440716)) (node (lf 84122707067016) (lf 15772262603) (lf 3211609) (lf 15570698344))) (node (node (lf 2617319431) (lf 6936768500368374268044) (lf 1728667) (lf 7895990173451506008088)) (node (lf 1171471) (lf 9076653869361651925142) (lf 15906726059) (lf 6715398563727063498796)) (node (lf 117110136283269) (lf 117111747289221) (lf 3211529) (lf 11812274184)) (node (lf 990878240020267148) (lf 130305886822541) (lf 3219847) (lf 127557308317776))) (node (node (lf 7305658333200028598407) (lf 8781505959783715651750) (lf 778271) (lf 1245208)) (node (lf 44531361898505) (lf 516157) (lf 7449944145) (lf 98967723868206)) (node (lf 87421443301511) (lf 126458200121478) (lf 3473695) (lf 936845488912203788)) (node (lf 99517413499013) (lf 14027391120) (lf 7822122127965194256400) (lf 107763951403076)))) (node (node (node (lf 1138823) (lf 7046897703) (lf 1098999269653250196) (lf 7822338300747308433424)) (node (lf 11476787339) (lf 64324987297813) (lf 15906709733) (lf 112160655638556)) (node (lf 12013723795) (lf 1548469) (lf 16443547829) (lf 112162400469046)) (node (lf 31337759301641) (lf 114912455614601) (lf 3195205) (lf 135250937036836))) (node (node (lf 11074084997) (lf 11068316684945203691532) (lf 5973385241) (lf 86871619387416)) (node (lf 112709673787525) (lf 9002857885867424759956) (lf 16577847527) (lf 98966650126366)) (node (lf 99516339626131) (lf 175926021685304) (lf 1941693) (lf 116561923440716)) (node (lf 101165338624136) (lf 44535388872717) (lf 3408225) (lf 114361557975096))) (node (node (lf 4764917767) (lf 8707709976289488437388) (lf 761933) (lf 98966247473176)) (node (lf 96216999387275) (lf 1515577) (lf 15906726093) (lf 7527091331768779194412)) (node (lf 7822230218758660702340) (lf 1630279) (lf 3244301) (lf 9127526408)) (node (lf 1302559) (lf 8707854109071898132620) (lf 5829855753602429288464) (lf 135253889826896))) (node (node (lf 110510650499207) (lf 8781505959233624260750) (lf 1585318752055656528) (lf 6420178592157042720796)) (node (lf 97316511015053) (lf 94905178124558540946620442) (lf 7986913395) (lf 109962840309806)) (node (lf 118207768879239) (lf 48933703852103) (lf 3326247) (lf 936845489046421518)) (node (lf 125355869642884) (lf 16309199059) (lf 7526983229984559317008) (lf 1098992670099800144)))) (node (node (node (lf 872488965) (lf 7046733833) (lf 65426915254295) (lf 1179664)) (node (lf 42333143965709) (lf 101716973740197) (lf 15906676933) (lf 1277980)) (node (lf 1220629) (lf 1564735) (lf 16577781975) (lf 117659958689846)) (node (lf 48929945329673) (lf 128106595131529) (lf 3162439) (lf 114360350015526))) (node (node (lf 13221601413) (lf 11068532865973856010252) (lf 778315) (lf 7527046284777389129752)) (node (lf 95118293049477) (lf 1499191) (lf 15503777959) (lf 112160789856286)) (node (lf 99516339658901) (lf 46734412161093) (lf 3227907) (lf 117661971955796)) (node (lf 1302683) (lf 114912724082885) (lf 3539297) (lf 135253084520516))) (node (node (lf 11208302727) (lf 105015240155303) (lf 14832804045) (lf 7822320290746845429784)) (node (lf 96217938911367) (lf 466997) (lf 15906480301) (lf 7896107278036934131756)) (node (lf 30238650343447) (lf 1468229559387742214) (lf 3162391) (lf 828759097586679816)) (node (lf 855771350710796430) (lf 5436448841) (lf 7526956208386795044880) (lf 135255768875116))) (node (node (lf 110511187370117) (lf 11879694480) (lf 193520221225040) (lf 94568469331996)) (node (lf 97316510998665) (lf 1564851) (lf 2007157) (lf 1425454)) (node (lf 100615985488007) (lf 48933166964745) (lf 3522861) (lf 135249863294996)) (node (lf 10847144912193109417990) (lf 1744981) (lf 94567664025616) (lf 134152230699096)))) (node (node (node (lf 1409392645) (lf 11745468587) (lf 999917328870719638) (lf 6715317487938654404632)) (node (lf 81000834017446539126980612) (lf 103916265447589) (lf 15369543845) (lf 7822194193255813709854)) (node (lf 46731190542357) (lf 4228309039) (lf 2023669) (lf 112163608428616)) (node (lf 84122774184073) (lf 8560226109437932765320) (lf 3342663) (lf 13154779204))) (node (node (lf 7231862348606289805445) (lf 97318390243469) (lf 1810587) (lf 7379481339386699038744)) (node (lf 7526974222789667537028) (lf 101717107859607) (lf 15638241481) (lf 116558836432926)) (node (lf 117110136316053) (lf 11953940565911115702276) (lf 3482023) (lf 792710509358055432)) (node (lf 10478164998020038606868) (lf 130306155323589) (lf 3309941) (lf 129755660517446))) (node (node (lf 13355835527) (lf 131403519221903) (lf 14832738461) (lf 7896125281440327368728)) (node (lf 783713206178758790) (lf 101717107974297) (lf 16040935598) (lf 116559775957036)) (node (lf 84023517546404981246148614) (lf 126458200129735) (lf 3440925) (lf 11812306956)) (node (lf 8191210140077751713934) (lf 663569) (lf 83572547584016) (lf 936845490657034278))) (node (node (lf 900803497552822404) (lf 12148170899) (lf 1925351) (lf 7822203199355556839452)) (node (lf 936828446616682632) (lf 499765) (lf 16443662549) (lf 100067638165556)) (node (lf 7896026205551489900690) (lf 57730333810761) (lf 3350935) (lf 135249997512726)) (node (lf 126456052433063) (lf 64327135043605) (lf 98965710602256) (lf 126456052433063))))) (node (node (node (node (lf 1106053) (lf 2617548809) (lf 1098999269653364884) (lf 7527172381168909221904)) (node (lf 9597722763) (lf 1482805) (lf 7315693637) (lf 100066027552796)) (node (lf 10134659219) (lf 4094009373) (lf 16443547829) (lf 117659824472116)) (node (lf 13745439023113) (lf 128106595147973) (lf 3522881) (lf 114360215797796))) (node (node (lf 4630814725) (lf 1053937981860438154) (lf 5973401673) (lf 6346391613663047041048)) (node (lf 112710479093899) (lf 134702322458773) (lf 16040927463) (lf 95668115193886)) (node (lf 86321931657363) (lf 12819226783) (lf 1908921) (lf 117661435084876)) (node (lf 101165338640532) (lf 13758980235) (lf 3277145) (lf 16376004724))) (node (node (lf 4764803079) (lf 8707655931444491223180) (lf 1663131) (lf 95667712540696)) (node (lf 25840603766799) (lf 9076626847213796245654) (lf 1071986469458493610) (lf 95669054717996)) (node (lf 6641530511650192507012) (lf 1026932878649892996) (lf 3260681) (lf 101164197019656)) (node (lf 990895282651873428) (lf 8707854109071898132676) (lf 3416479) (lf 129756331606096))) (node (node (lf 1122313) (lf 8781442908838841073806) (lf 6376054815) (lf 116558433779736)) (node (lf 44531361882121) (lf 499755) (lf 7315726417) (lf 100067235512366)) (node (lf 100615985504407) (lf 1646665) (lf 3522847) (lf 11812323342)) (node (lf 125906229502117) (lf 114912656949392) (lf 85771570872336) (lf 936857585956028486)))) (node (node (node (lf 1204359) (lf 7046750217) (lf 1761367) (lf 112159850332176)) (node (lf 7453250302387237781643) (lf 93089501971846011145191444) (lf 16443580645) (lf 7822338307344378200092)) (node (lf 14161207443) (lf 12684992669) (lf 16443416757) (lf 7822338321638029361206)) (node (lf 48929945346057) (lf 128106595147913) (lf 3227973) (lf 11812519974))) (node (node (lf 13221568645) (lf 11068532865973856059428) (lf 5973286937) (lf 7822131139562495524888)) (node (lf 95118293082253) (lf 9002839869819446395028) (lf 16040911047) (lf 7379517371482252951582)) (node (lf 117108525670547) (lf 21475344444) (lf 134156258083004) (lf 117661435084876)) (node (lf 237595) (lf 59928820162573) (lf 3473761) (lf 127555697705016))) (node (node (lf 4765048839) (lf 1433647) (lf 761885) (lf 7527091320773662916632)) (node (lf 87420906365063) (lf 3825655861) (lf 15906726061) (lf 100067101294636)) (node (lf 7822230220957683957892) (lf 1468220762355195910) (lf 3244303) (lf 127552476479496)) (node (lf 10551960982613777399830) (lf 8707854107422429315212) (lf 6346364587667236257808) (lf 15570108504))) (node (node (lf 110511187370119) (lf 97318524526737) (lf 193520355475544) (lf 86871887822876)) (node (lf 97316511015049) (lf 1564861) (lf 16443662515) (lf 112161863598126)) (node (lf 118209782161559) (lf 57729796874311) (lf 3391789) (lf 11812372500)) (node (lf 125356406513796) (lf 14295916691) (lf 86871082516496) (lf 127555160834136)))) (node (node (node (lf 1409359877) (lf 7046897673) (lf 135804116164807) (lf 116557896908816)) (node (lf 42334217707533) (lf 101716973740181) (lf 15906676901) (lf 116558702215196)) (node (lf 29139004465171) (lf 516151) (lf 16577781943) (lf 1490998)) (node (lf 48932092846101) (lf 128107132035209) (lf 3211591) (lf 127554489745446))) (node (node (lf 11074183301) (lf 97318390292645) (lf 1827037) (lf 94568200896536)) (node (lf 112710479093893) (lf 31339772698647) (lf 9076870068535266164902) (lf 7822338308443889827870)) (node (lf 117108525703317) (lf 11953868503918762827780) (lf 3285391) (lf 1441947)) (node (lf 1269907) (lf 130305886871749) (lf 3285391) (lf 114362497499206))) (node (node (lf 13355786375) (lf 97318524477583) (lf 1810645) (lf 109961363914776)) (node (lf 783705509597364358) (lf 3825639449) (lf 1067481769849749676) (lf 112161729380396)) (node (lf 47830836387863) (lf 127008023060679) (lf 3490073) (lf 936845488643768328)) (node (lf 999886538786652302) (lf 663629) (lf 83572547584016) (lf 135255903092846))) (node (node (lf 110511187435657) (lf 11879678096) (lf 1892581) (lf 94568469331996)) (node (lf 114908697043081) (lf 1564843) (lf 13724904574675183108148) (lf 7896161322331974303790)) (node (lf 118208171532423) (lf 44535120437257) (lf 3391797) (lf 96766956077076)) (node (lf 100617059360903) (lf 64327403610181) (lf 95667175669776) (lf 135251742343256)))) (node (node (node (lf 2483134469) (lf 11611234443) (lf 1108007568553951382) (lf 7379400274593406222360)) (node (lf 86321394720907) (lf 103916265447573) (lf 7047274567) (lf 94568603549726)) (node (lf 46732801155093) (lf 4228309023) (lf 2023609) (lf 117661166649416)) (node (lf 101715094462613) (lf 1044945627757707400) (lf 3490125) (lf 13288996934))) (node (node (lf 1105927) (lf 130304007577765) (lf 1827027) (lf 7527055291976643887128)) (node (lf 7527046280383705464964) (lf 100617327796375) (lf 128108541542600) (lf 1294366)) (node (lf 99516339626117) (lf 117111747322053) (lf 3514795) (lf 792711608869699592)) (node (lf 10478164998020038606860) (lf 114912724033677) (lf 3252619) (lf 130855172161606))) (node (node (lf 11208417415) (lf 96218744414351) (lf 1810589) (lf 112160387203096)) (node (lf 1187857) (lf 12416639157) (lf 16040902830) (lf 117659287601196)) (node (lf 87421443301523) (lf 117661167575174) (lf 3473693) (lf 108861046964236)) (node (lf 1351717) (lf 114912724066449) (lf 6346382602065745772560) (lf 1044931881714122790))) (node (node (lf 900803498022609030) (lf 16308936883) (lf 1990887) (lf 95667980976156)) (node (lf 936845489248256140) (lf 499757) (lf 16443662517) (lf 7822320306140008218676)) (node (lf 7896026202252887867526) (lf 48933703852041) (lf 3375425) (lf 936845489583292438)) (node (lf 126455515504774) (lf 102762974726248130400632852) (lf 98965710602256) (lf 126455515504774))))) (node (node (node (node (lf 1138821) (lf 7046750245) (lf 1098995421161226388) (lf 109960827043856)) (node (lf 11476770955) (lf 31339638464533) (lf 7852564549) (lf 7822320292945868685340)) (node (lf 12013707411) (lf 12685058221) (lf 16443416757) (lf 1474612)) (node (lf 31337759301653) (lf 110514274869385) (lf 3547567) (lf 11006574628))) (node (node (lf 9463472261) (lf 1417261) (lf 5973401625) (lf 6641539518842936737816)) (node (lf 86321394720901) (lf 6936804533563976614036) (lf 15638257863) (lf 98966650126366)) (node (lf 99516071190675) (lf 175926021685304) (lf 135256306679992) (lf 1671244)) (node (lf 828746454143238280) (lf 128656552321162) (lf 3318163) (lf 16510222454))) (node (node (lf 1543626759) (lf 8707709976289488486540) (lf 999920077649821850) (lf 7379508360984463310872)) (node (lf 9961448974183116652550) (lf 9076653869361651826838) (lf 1941613) (lf 98967589650476)) (node (lf 7822122132367603810436) (lf 1026937276696404100) (lf 3326217) (lf 108860778528776)) (node (lf 990895282651873420) (lf 8117504253868195217548) (lf 3383707) (lf 130855843250256))) (node (node (lf 79791760533807327459983364) (lf 8781505959783715651726) (lf 14967038111) (lf 117657945423896)) (node (lf 1225023080250851340) (lf 516139) (lf 202317522370640) (lf 100067235512366)) (node (lf 118208171548823) (lf 44535120453701) (lf 3309861) (lf 108861181181966)) (node (lf 98967590576260) (lf 5839167571) (lf 6346391609265000529936) (lf 114361021169744)))) (node (node (node (lf 1204363) (lf 3825508361) (lf 65426915254343) (lf 116557896908816)) (node (lf 1155085) (lf 93091568025198314593337364) (lf 15638241477) (lf 112160655638556)) (node (lf 14161436819) (lf 1548461) (lf 16577880279) (lf 112162400469046)) (node (lf 48932092846103) (lf 128107132035269) (lf 3260741) (lf 101166210285606))) (node (node (lf 10000375941) (lf 11068532857727317475340) (lf 12691760790363645214744) (lf 86871619387416)) (node (lf 112710479126669) (lf 9002857884217955877012) (lf 16040911015) (lf 100066161770526)) (node (lf 117110136283283) (lf 21475344440) (lf 3195139) (lf 1736788)) (node (lf 253979) (lf 59928551661581) (lf 3490145) (lf 135252279214136))) (node (node (lf 9597689991) (lf 61026049777679) (lf 6241820701) (lf 100065759117336)) (node (lf 96217938927759) (lf 466999) (lf 15906676941) (lf 7822239236948668891180)) (node (lf 7822230220957885309060) (lf 1468229558448218118) (lf 3457297) (lf 135249057988616)) (node (lf 10551960982613777399822) (lf 8707854109071898083468) (lf 6715299469142098378768) (lf 16509747288))) (node (node (lf 84122371432581) (lf 11879694508) (lf 193520355475536) (lf 86871887822876)) (node (lf 114908697059465) (lf 1548467) (lf 16309182643) (lf 116559910174766)) (node (lf 100615985488019) (lf 44535120453641) (lf 3457325) (lf 108861583835156)) (node (lf 1026919682631049348) (lf 16309215443) (lf 94567664025616) (lf 129754184122456)))) (node (node (node (lf 2483101701) (lf 1400875) (lf 135804653068487) (lf 5829873772398985314328)) (node (lf 42334217805837) (lf 99517816152213) (lf 16443547845) (lf 117658213859356)) (node (lf 46731190509587) (lf 516143) (lf 16577650871) (lf 116560447045686)) (node (lf 48932092846089) (lf 1044949476249747652) (lf 3227975) (lf 135251071254566))) (node (node (lf 13221666949) (lf 130303739125901) (lf 1810643) (lf 7895981166252251250712)) (node (lf 112711552966797) (lf 101717107957927) (lf 1908841) (lf 7896125284738862252062)) (node (lf 99516071190661) (lf 11953940561512800755716) (lf 3318163) (lf 1441915)) (node (lf 1269899) (lf 112713566560397) (lf 3457393) (lf 13288276038))) (node (node (lf 10134610055) (lf 131403519221927) (lf 14832803997) (lf 112160387203096)) (node (lf 783713206245908618) (lf 3825639449) (lf 1957999) (lf 116559775957036)) (node (lf 47832447000599) (lf 118210990497927) (lf 3375389) (lf 1044931879700856840)) (node (lf 999903581552459926) (lf 5436448785) (lf 7822104113566684741648) (lf 135256305746036))) (node (node (lf 684626317392527492) (lf 3691421747) (lf 1925349) (lf 6641611578635998052380)) (node (lf 114910844559501) (lf 1466539) (lf 2007283) (lf 116559910174766)) (node (lf 118209782210711) (lf 57730333745221) (lf 3424565) (lf 108861718052886)) (node (lf 127005875364007) (lf 48933972254741) (lf 7822203192758487072784) (lf 936856480538820676)))) (node (node (node (lf 4630618117) (lf 15772000427) (lf 1108003719927611542) (lf 7526974227183351070744)) (node (lf 95117487743115) (lf 101716973625493) (lf 7449927751) (lf 7527055295275178770462)) (node (lf 29139004465157) (lf 4228243487) (lf 2007273) (lf 1638472)) (node (lf 101715094462601) (lf 1044949476249747592) (lf 3539277) (lf 13960085584))) (node (node (lf 1006706695) (lf 130304007577741) (lf 1827019) (lf 95667712540696)) (node (lf 7527046286980976582794) (lf 7010591510958326464662) (lf 16040960235) (lf 116558836432926)) (node (lf 117108525670533) (lf 125907840344261) (lf 3547567) (lf 90169080578056)) (node (lf 103914386137229) (lf 130306155323533) (lf 3449251) (lf 135253218738246))) (node (node (lf 13355901063) (lf 131403384938639) (lf 1826911) (lf 116558433779736)) (node (lf 9346855575561) (lf 12416639129) (lf 7449976937) (lf 98967723868206)) (node (lf 100615582834835) (lf 126457260597382) (lf 3490077) (lf 114358605185036)) (node (lf 3557138469) (lf 14027423944) (lf 6420169578360718196752) (lf 936849889374634040))) (node (node (lf 900803498022609028) (lf 12282388627) (lf 1990891) (lf 7379508363183486566428)) (node (lf 936845489248256136) (lf 499741) (lf 2007269) (lf 7896107282434980642868)) (node (lf 7896026205551489900678) (lf 57729796874249) (lf 3408193) (lf 96767090294806)) (node (lf 126456052375686) (lf 134704470204565) (lf 7379517363785671557136) (lf 126456052375686))))) (node (node (node (node (lf 1204357) (lf 3825524745) (lf 9003002017000365523092) (lf 112159850332176)) (node (lf 13624254603) (lf 64325255864357) (lf 6778560549) (lf 109961632350236)) (node (lf 14161191059) (lf 12685058205) (lf 16443547861) (lf 116560312827956)) (node (lf 48929945346069) (lf 128107132035271) (lf 3178821) (lf 127554355527716))) (node (node (lf 10000343173) (lf 59926403915789) (lf 5973385289) (lf 6715326495137909162008)) (node (lf 95117487743109) (lf 9002857885867424759972) (lf 15638257831) (lf 7896017198347805163550)) (node (lf 117108257235091) (lf 175926021685304) (lf 2007277) (lf 7896161338824648720460)) (node (lf 101165338640520) (lf 59928820162629) (lf 3375457) (lf 108863999754296))) (node (node (lf 4764852231) (lf 8707709974640019669132) (lf 761941) (lf 98966247473176)) (node (lf 87420906365067) (lf 9076653868811560468630) (lf 7315497005) (lf 98967589650476)) (node (lf 7822230220957885309074) (lf 1026937276964839556) (lf 3195149) (lf 114358336749576)) (node (lf 8117414155484147122316) (lf 8707800064226900869260) (lf 5756068777307456864272) (lf 134154378182736))) (node (node (lf 84122371432583) (lf 8781505959783715618958) (lf 1585318752055656528) (lf 6346391615862070296604)) (node (lf 79724190736521) (lf 417835) (lf 202317388120144) (lf 7822320302841473335342)) (node (lf 100615582834823) (lf 48933166964805) (lf 3227943) (lf 135249460641806)) (node (lf 125356406571173) (lf 14430150867) (lf 6420178585559972954128) (lf 1044949474571255888)))) (node (node (node (lf 80273610948740) (lf 7046897701) (lf 48934106488855) (lf 117657408552976)) (node (lf 24740957921293) (lf 93091568025198314593222676) (lf 15638241445) (lf 116558702215196)) (node (lf 7748434236364146507923) (lf 1548445) (lf 16577880247) (lf 116560447045686)) (node (lf 31337759285257) (lf 114912455598217) (lf 3293509) (lf 108862791794726))) (node (node (lf 11074117765) (lf 11068532865973856059404) (lf 778333) (lf 6715389545532692463640)) (node (lf 112711552868493) (lf 9002857885867424645268) (lf 16577781927) (lf 109961766567966)) (node (lf 86321931657349) (lf 21475328056) (lf 3219847) (lf 1753174)) (node (lf 1286299) (lf 100344827939109294114947084) (lf 3514795) (lf 114362363281476))) (node (node (lf 10134560903) (lf 97318524510375) (lf 6241755165) (lf 109961363914776)) (node (lf 96217938911371) (lf 3825655833) (lf 15906676909) (lf 100067101294636)) (node (lf 1237015) (lf 12027736550504451858438) (lf 3277077) (lf 792724803009429512)) (node (lf 105014031999119) (lf 1712209) (lf 7379382255796850196496) (lf 135255500439656))) (node (node (lf 110510650499205) (lf 97318457409680) (lf 193520355442768) (lf 6420241642551826022428)) (node (lf 114910844559503) (lf 1548459) (lf 1108019665060905138) (lf 117659421818926)) (node (lf 118208171532435) (lf 57730333745223) (lf 3506477) (lf 114359142055956)) (node (lf 1368103) (lf 14430134419) (lf 7822194185559232315408) (lf 130853695766616)))) (node (node (node (lf 4630585349) (lf 3154485291) (lf 1108007568553951430) (lf 6346382606463792283672)) (node (lf 81000833945388945089052676) (lf 134702322573461) (lf 16443547813) (lf 94568603549726)) (node (lf 29139004497941) (lf 516127) (lf 1112522164304265398) (lf 112163608428616)) (node (lf 10330573028832560988180) (lf 936859236700815496) (lf 3260743) (lf 12349472824))) (node (node (lf 13221798021) (lf 103915728511141) (lf 1810635) (lf 94568200896536)) (node (lf 6346382602072256233604) (lf 105015777091751) (lf 15638257865) (lf 112160789856286)) (node (lf 117108257235077) (lf 11953940565910847266820) (lf 3326211) (lf 16510050422)) (node (lf 1286173) (lf 130305886871693) (lf 3482023) (lf 127556637229126))) (node (node (lf 11208351879) (lf 105015240155279) (lf 1810637) (lf 7822338305145354944536)) (node (lf 783713206245908614) (lf 466969) (lf 16040935654) (lf 1409068)) (node (lf 47832447049751) (lf 127008023044231) (lf 3391773) (lf 792711609138135052)) (node (lf 999903581552459918) (lf 663625) (lf 7895891089861657165840) (lf 828759099599945766))) (node (node (lf 900799099506311300) (lf 12282405043) (lf 1990885) (lf 95667980976156)) (node (lf 114910844559497) (lf 855787295240175770) (lf 16443662517) (lf 117659421818926)) (node (lf 7895918115861830975622) (lf 48933166948361) (lf 3391803) (lf 114359276273686)) (node (lf 100067236438150) (lf 64327403610133) (lf 95667175669776) (lf 100067236438150)))) (node (node (node (lf 2483200005) (lf 11745452171) (lf 1108007568553853078) (lf 7895909108658213191704)) (node (lf 112709673787531) (lf 134702591025317) (lf 7449927719) (lf 95668115193886)) (node (lf 46732801187861) (lf 12819292335) (lf 2007225) (lf 116561655005256)) (node (lf 101715094446217) (lf 1044949476249731208) (lf 3391829) (lf 1441880))) (node (node (lf 1543577607) (lf 130303739076749) (lf 1728715) (lf 7822203197156533583896)) (node (lf 7527046286980976582788) (lf 9076653869361651925158) (lf 15906726091) (lf 117658348077086)) (node (lf 117110136348821) (lf 125908377247941) (lf 3178761) (lf 91268592222216)) (node (lf 846763051944411276) (lf 130306960629957) (lf 3187075) (lf 13959364688))) (node (node (lf 13356032135) (lf 7010555477762724118670) (lf 778327) (lf 117657945423896)) (node (lf 44531361898509) (lf 12416622745) (lf 7449976913) (lf 7822230230848925761582)) (node (lf 118207768879251) (lf 1035945575462789254) (lf 3359007) (lf 135249326424076)) (node (lf 10773348927599370608644) (lf 14027423888) (lf 85771570872336) (lf 1044936280431722552))) (node (node (lf 1138699) (lf 16308953267) (lf 133056612319460) (lf 100066027552796)) (node (lf 936845489248239752) (lf 4094074925) (lf 2007253) (lf 112162266251316)) (node (lf 7896026205551422750854) (lf 57730333745161) (lf 3473729) (lf 91270471270436)) (node (lf 1035927981531652230) (lf 1098999269653364932) (lf 100065222246416) (lf 1035927981531652230))))))
set_option maxRecDepth 524288 in
private def p15717 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x235443f847303d607a41488233049e0bdc15b81f691ab08dc14c81e491a70e0c1a148d184660bda12bc25704e1004600880dd119d0d3624e80430022038c466834c919f00f443388cd8aca0192465c277063e0b02464c43308350f1e05783c6918f057c08748c5809e067403c48c38052014445e48c1891e07a245fc19900e922f6253848f117707f40fd81eb100e07a245cc49903d522de1c984ba916b12640f448b3847207a22cbc1870a6708d420785330b2d2206080808100322202458c04f033a01d2440c8810469159e01481e48a6f14dc2cc8350893f127c2b348af80a201d2456c053071601da455c05310dd22a6015839100ed229e0268074879b04c4183845906590f1e1e3843707990d3e081852f02ed08d6024834e810b08d42608084914b09dc152484d84fe2132451c22108fd217e42f886687fb0ff41a34085810a088a450c05300e9227e2ab8470913b0bbc0e2489b8b0e21044254899825a043a44bc485066d0b1e17582c680030004062489586460742449c05100ed00062a5800091231144200843f0789223e02885ae911b0ff426c45ad80a616b2445c3a3011520361d483348b87122425d42a185420ffa2e0c491068516d604d800e8b5f095425681fa8acf09342b381f086bf12c41af45ad894a0d7a0acc18702b1166e25184ba839b11442da41b9835606e20d6c1ad039915e622c880c837706ac0dd41cb835a072a240c375090115de2d785ac8aa716bc2cd45478b5e154a29bc5790a6d0ba62e182e88a6317042a342e98aee0ba2000c531000114de29b80008aa306bc2a84867808e219a425c04b109520ae02d882a821f06cc08741bf835e06fa0e0c1af0381071e0d781c683a706c40e941d9836207620e8c1b103a1218e02d886290d7015c435454d88ae15321ddc3bb0685222617a82f3057d097612e80d6910f056c007452f818e003a124c19d0a5d090e12182ef0491120601084808537124414d4807863e201a2b4c5790ad1221615a82f69107014403c48818a5a164a43fc1fd03f60ad4127458588b2161243ec5a90b3f170c2cf448189020b1243dc8090649204e02f881290f3041c222487789360d321a7c40f069d16f615c85bc90eb021c222486d80b20d8220ac19f10d9104e20a841290e71144201435d894a014c1ae44f3890a0fe427948718b7e219a2a2c0650a8a15e42cc834a90df12941c5835c8acf159c06242c38a2a0b0a204c19900f110162028435081121b6013807890d3145420e45bf818a152c2ca455188aa07020acc02107ea040419b81590b0e16fc2a8429b806221a2149c29b05260bda435c253105121a61e083428827104c2224867893a0d322c7c383097514d629a858e903f066c40f486584420bda294c0170a51218e253882a90c30954414485f8b12164a294c48507e60cda20fc52905ed107620e843b083d206e02f881a90bb0f9c20d42c587ea0cda161c2c305e20b122ddc02501ce213a2b3c5670a9716ec2a542af80b20d72155c2af05da0aaa2dec05f0b79216e0b28465083505f60998455080505e60be800b02f1216601781e490030c5c23088348b6f040c0a14585801a028c400456d8b6e15b22b8c5850ae107b624c81ec90af020c05b41ff86420c8c0ff4855863e0af20bbc10302ed214e081814890a304fc154484f810602ea085c1b1021611120e2c1af038902e604180b8909b0fa4277484b89420d32424c04b069d211e13b82f68b2312b423f45658b2216fc29f41df8aca077a422c315064d210e17e8328908316fc2c8483f8f021e84102878a907b086417b40bf8206051205ec0bd000a02fa26dc32109b520d641a846a9077114419d83c4907306b418d8151039513e628384f908fd20de2368835865620ce2d685af0b0107560d881d4829b114c27f852a828f051c003814c906300a403ec497053e07aa03dc07d000601ea297c04f00f514b6000852f0a5920be24784ba905b12c40fd482b857207f2414c4a703f5209e13f82f6904b11441e448238a0a14922d1c035029114ce29985a30859207e081817a8b730e0c40f45358a6a16e2410c499006e0d0a40fc4a506b9171608282f6811706d4045424f84a2093c17b4575885a15d419b45b38b66168a2b1c4ab0962098229ec56308da14f42d8455f8b8a157a40ec4bd09ad206e258835c8b8b17142d34819827a04ac0074817824e04dc00741c388aa070a40ac4510801204e25883608a9316ec2a4454f8b66153a2c4c5c10b1116f625881fc8b4b155c2d4456b8b8615aa2d0c1af102515962c785a50ac915d62c485c10b4114ee22c853a8ab315d42de85589027116c18781c4902311ec23e84d6901f11cc23a84d68b6b05041a084088a7314e42da480d81660712405c2190489153618684d10a55039629c854d01c920262be85578b86155a085c10b03a915ce2e18572900f09dc402c219060a0bda401c30702620cb2400c1c503820c1c0a447ff827206a226dc1b102c6075226cc4950689035e26c847909b5035606a800901ad160e29e85828ffb040c00741d78362075a3fdc3e708051fe62bd855d8b8a157a29dc1af016a0c2c0e2432f85fa06ac195808f0b0206ec29d855c838706bc09981c2865b06bc0e142e1865e0b8419644718356112c17e81b888df06b42308317039510be238842f08dd1fde16783130659) (q (ReplayFast.packedGroup 6 0x5c448a449780b6098a152c2a5092e07a24e0c3e708a20cec1ff475782e205b4007474b8e7e016c12f402f805a00bc155473f84ca097c25681fc8e7b1d2c39f82050e791cee3ab8025001202da39cc7390e7603740708760933b2704275421584ee0852275c2fb065504862bc8307035e11641e684eb0b0a267409049c78642271a4efc50508aa277a24bc2a5092e0aa210ac3210429261613b8984842b0a9c17b81db042a08aa4efc13f0ff5273e15384930a8d13ce279822e9367085c11447c788ca07621e1c45107851eae232817503b11e364d982c08e87273c3a1878d04161eaa3d7c7bf0f8e0fcc3d7423d88b6168411e852a93bb113417e81190371276e399880693b30f7c3ce49d782ce24524eac43d0142022a277c3ed0a1a13dc27749d383aa01540eb49d1887607523abc02500e91cee39d875701c61da239cc73b0e72037c3a949b3895e26ca4e7c9cf0412081c3a549cf8f26084c39f49cd809e05ea3f7c05b0b5d1fb602881fc8fd71fbc3f584dd0fd9272e01382aa93930c8c40249c78a2a05d4160498788aa261a4e2c50502720aaa4e1c4c5045d27062bf8932937f26c41b049bd85fa0d824ddc04d00aa06824dcc16906aa10724dbc435087e0f2a4dac1db055526ce02b81fa843b087417b41e3860a078c28182a6910f058444349a1809a01da2b0c0b51341039607285609353056c486417d87ce05f24c8c31d035915b60d982791009156e06889a889e715b42ad44e989d213ca09dc1d701062642094c1290276003a4d8c809065521461838850935f0e8c4c849ad80b607ea4d5c2f505de0a9a4d4c0cf001d269e1ce83b9073526960ea810b02f513be13d84ee89e713cc44b4547854e0aa401981e8832f065c2a38580934709e4007498188a20cec4c083fe934311640e3499f92c20ab24cec129001d0a4e1498402933309844cc8264933700bc460499980ae07f2427c1c5065a00b4427499790120b823acc0e30eb1265613d82f69327256c41c499183aa075c02a80d2931f0c1414888d0931b00c41a3498b80a207da4c4c29105ed261e09f81c692fb11544be498586420bda4c1c14f034522ce01788b28af30c1c2bc446382ae118c0e54981887e0f0a4bfc1390809255e19d840492030b5c17042bf88fe144c0fa82be91ff090c123821904e1144e287851308fd0486183832c803f007c09044bb872612ea438c04710e11616002858491bf14144ab41ff80be07fa1b6c30112010d361b6834c901b123446f401b80362032162c0210589113e181844e91c3008c470452986ee14a244bc021112d05de027817691f30c2c47c457988aa23fa275c1af0af10a5e14b84ea87fb12541fe48b5806e22d21afc05f06bd07b601b81ec929f11241e9846c889f113c4a7497d865a0714041881892f704f40e3495784ee04fc4ab49798272142c154432585f60c924bbc44d011d0d86227836092eb02ac491497388be112c2354971859a0b824b7c46302a6072a4b6c425085d24462828910920b20cc23642bd82c60c8415e44b184c209940418904877f11640e24361812206ea144c3b3077e11120ffc4b106c211940ff81d482430fdc144812089d7041427543fd806a0ff24b5c39106b925a60278103033205ea4b3c4bd0956135a4b2c4a706c6170a4b0c02f12c1258e01b895c8a6b00b407c44f38a6a13ca4b0c493047e07a24afc02912bb08ec49040f381e6009403b495b8ff20ca2416c05f105915fe2b6857e86871244015838f068514b625385c286670b740b58515058104562c4852d022a0cca4acc4f509dd163e252858e92af0b6c15444a9895220722dbc0350b6d164625e859092ab0784120434387720d0a25dc4a70975254e24684ba92a30c5c19448bb8962017c45d494f812a06ea4a6c4650a2a05d420d494b889624024a4c5a1005a24a2284c16f02e6003a27dc4fb0a1211fa4a3c32108ca05d40ea4945873e0e5c252836092870c840b181d0928311940b281d2927f11940b281d4927b0c840b881d09277112c04789398b4a11b249bc55f085d0b8e21f843d083508c62af846a845b08c4171822c811f0c0c04781ba9253116c494493582620aaa499c2fb123524c622d880284cf0f7407e426384ce0bcc131492f82661542491c307124524b60b481a6925702b42d04929861e0cb2493c0ad038124960ee828a924704c40df4921892607a248fc49303cd24761d7843108cd246e10b822e92330c3c0e149178a36107248ac1f310a90276053809c92270b44193409d813a003a488c1390805243e25681f8921b0fac087490b87ce1062484c0ab0b41241e09c82a8920b015c0074903853a00cc0f54245815e0912480c117037123fe09f832c91fb033413248fb901e166a47cc0ab038923de1ff80350b8123d601981e491e701741ad4177833205da2bac19307ea00842ba48f1891e00a40f448ef8b5a0e2c0b580788b5b0e2c2d647fd80aa1ff2476c105050123ae0838142912f0fe444b458f891a163a1a2c4990689239601988e489d713ac14048bb893200dc45d42a38066125c15181ea91d3126401b8346868b00dc1a243bb891a0e341dd48e7806e22f2446c03511190eee01883ba91a7123446948e5891e0a740f548e380be16e2470c48706692036243880c91bf0e3425d48dd8742130a46dc2770581236602d88bc91af) (ReplayFast.packedGroup 6 0xa7c439403b89320df41ac87b507661d142218821076a1d6c1d887b301c60dec2e7803b01fe03e4435878e888706440ca876d12061e9a1bec3b310420ec41da8443006e126424f890306fa110c45d8742893f0d14410843f1172141443943b390420e8c1d883b3087e0d1445c80370932127c3b28079001e1e843ec88f30f661ee427187b68ecb01444d080530f1e08243db449f888625ac461803b0f1d0df63d9875b0e8a1edc10980e304160df43cd87a70f1e235c02b80f90c0900ee0f7882107620ed421f8037068a22e424c8a69007627e41ac8745040e1e9c472807d10e50d6641083a111721264252847f09de0d6201dc45114d600ec02789a100a601343d9875b0eea1edc3b280df056602042cd849f0f7529ae488807894d307bc1d1843f096a08244fc89a100f2003c3d087d9033a23cc3d349f98e8601f453449a180a629ac3d340ed81da268245ec03311790ba616589f8849303ac124410b85d215f2083c10702160bac1964a8385a62a0a550c3d9106d21c60408870931b077411645b5813e263229ac0a50b69050e29a800f0136050a54fc4930b211c5e1eb8716953b0b441704a9b85b2232a49ac501126923f610c88fc953303344a14a4787b2291a54bc5810aee2a4a54ac5570b522a4e1ec842e913f227c2d44a91819a0c8c547c21904d60992546c2f905a60ca247ec32311f92a2e2328884926f109449b424d8f2a1f4c12687668ea71d4c3c14a89819a1eaa442c0cd11092a1e18b84ea89cb13942174a8585fa0caa541ca510ff22542540c44b05fa2982301c3d30c0529fe2128153046120ce4198328931326242d44a7d8866101a53dc32102c6236a4bfc50512fd29e60568898838f116405681c6924f11644934a7786120aa253ac073035129ce2d2842e94e3053c2374a6f864624fa0efc4330659008e01181de8abf118418d855e910b0c8c0eb44c1856e221225ec4bd09820992531c47308f2134a4a9c4a712a510560288414939b06744e649078a16241a241c48314c50dae53787cb0f7e0dac3da440d881a1dd420887bc881b103c20687788e2f0f4c38b4a6f94de1f041b787b294df0de41b487b68fcf1f9c10787dc94db0e44246859a94d720c4534c90310e522fe02788be8fb70e2407b87da94c700745314a67831a14ca2b4c0f700f507c62b481f094cb13743e84a63875a0cd220bc511082d1f5e02887d68eff1cf4108820b0efd14d6013853494c30c5c230883683bf121c0ef4409809e009c204442d8316103c216499b8472266a424c4a1109126c64d88470886f10fc21b83fe867311441ff41df83be0ce2301c3d707b2180a0a2c00b028905460a8831b0461297e002800300e22892483c27705b2241a525c5011495139627285390b55297622585de91bb132446e4507899a141c2954a5b860206e211ec30d047916160d785849353049c4d448df860e237a4a5c301129522060238880869f01541a74129860e04a44d182ac90f70bf443d4a59862a0c4c3724a5782d621a24e2c5170a49231e16f89c490f721ec0dd47d9824a231a3a9c75304061f6252ac46108be1afa529c495068d294618b896e90870c5c42149918186264205bc009000602da2afc55f08d91f7e1e087de949f0bf441b4a4d887e10dc2014303860606e2525c3090a55292617882eb054d291e2178a4590660b82521c45b0a55266601780b8930f0bd413b899891330c1c4c347a187d622623c5c7410f42082c3c5498583622612520c23f126928fe094832c947b0bf40dd48c787de231a51dc449088e1822427c45b109d28e6245848f054d28de01a82aa946b1a4c21486208d17112c22484470d1528ce18484fb0a5528c616f81a893e30c1c4d1812905512636054800e913309e444c48c784f2231a4c4c557089d1f7e248898c8fb7014c3ebc02900ed157e2af81ca8ec71d8c4f8879c8463118411881ca8eb30a644c4475585ea0bbc15647518f3a1d643a0474f8ea21f5c3ed82130e9d1d463ef875504121d423efc20b040e1f7a517c2c9034d28b64d182f6877f02b41df4a2b88c20c5c236855f035928a64ad81ac821f10d40874a2788aa23e2404c44f101213aa512c8170351285e2788a16816302c409781be93eb27d44e64a23805201d250cc929024628644a14a1b88b204bc50d4a2182d201340d34561861615824bdc455061602c44bd4a1f88ca21722acc2750ab10a3617c828c943b00cc1204a1b8166070250cc9490ab526be21e89ae85d3085c17f82e8942f04441464a15925225240a4436d85a6265c1b64a13861a0bda507c4510796283c1e44559860215642264a11801a002c0694039868200e2507c33b07c12836268814c9417044414549bf85fa26fa504c4ff0a99281e169887b06d9156608f8558940b09f41604a03850e1e0a144c28907fd1eae19087aa8f1b0fac1f48280857b250c0b1878d0579280613e82f693ff123c0f549fd805207aa4fdc02903491136180844d023e06e24fcc3130651118e18d846293ef155c0dc48b9806e22e22acc559051927d6003800b00e927ce280845713d927c6070874093df0bec1154145800605124f6c309139e14aa152c0bf054927ae1548033054d27a600480030175279e184850b08a614aa40ac341028220524f2c04f03a11e5e139879693c710ec0ec49e187ce245619d881482e3))) (q (q (ReplayFast.packedGroup 6 0x184102878880c303b400a874d071e1f2427187d112c61e9201dc0150e9a25ac1c280ed0f9d005600880e30f9e00543c488e50f5a1cdc01a803b0ef22364026403b8022038c3e787cd002a1e2447287ad032a018c39b814f034e081c3ca88bd00ae00ec3d2404d840e1e5200ac0e30f9e00543de88e300c1005600a80e30f9e1f340318371040608343d287950f5a21ac25388630ece20343bc80e10316013406c40e3844a004407180ed0f9a082c3ca81910f7a126c1b184990412240c474805b0f5a0fc4533877881c703b4008833d04221e2448180e2844b08443c4419180be0642104c7a5002200d439b821304221eb446b8788832303b41c087c9133a03be2d787a481db004407687ad01de1e2410882050e9a10543ca40ef8932240a076c011006a084c10782090e9a1e243ca87e709320d1409c81ea80fb1f4c07b80ec808313743e9401180221f3c39b80410e9a01f43de80ef0f1222ec105879481df00443e7804104221d32076c4e10f9101f6020874d00221f3c03e80e384261eb203ec0110f9e126c3b887cd00821d341bf87a50e6e08443c4803700fa1f541fb859704161de43ca805b11ad0106020878900221f3c3d282050f2a223c3e984e109ba1f241a187d080bb206c3ca40418f9a1e9400887cf00820dbc1bc87bd0fb61f22020c7cd0f4a01043de87db070a0172020c7a512be1f4400887cf0082138c3e4405d8f4a257c015849903d622cc1a2882108a20f242828a4c808300443e7849b09321e94459875f00561dc41c780f701da01dc3b3804f11021de200cc81b0f7900463d280410ece12343b887cd00221d344b5802b0722166c3de87d3008e127400983bb01ee1d7c03b80190102013c3bc840d020214da009c76712d61ef424683910b361f4c3e4836900261d7c06f887112a60932009c7d30536137c3e840118f9a01043b88013032201743b3848d01c60eec1c6859b0b1e1d7c3e987bd06e20042071c76700c61f24070837b06ee036601e80650a7e210442588cf0f2a21843e9405d8ee21f340c8801300821d9c01e806301b21de402e805b0f7a1e541b880e301c2233442540e3891a0eec1c6859b0ebe00443e940d98ee21f340c880130082018c0a781a10f9a00ec3c4804d00c3080c3ca404d8ece00f403184a700be20343de840d01c20dc42a2403b8006018c3e6876713361d7c06e803b00c2107420684a70bae203407c403b933625741a484a50706234c406834500762092020c77101b2000c02a804d00b2015c3bc874d0f7a1e540c18013096a1e243d288c113fe1f344cb83710082159442440d98f9a1cdc2b387890b721ef44738795006e1dc4454874d002606441b887a512ba266c46089ff0fa21d7c1128237046601042a0853f0a622104424840d01de1f24071834d07561f4c04c825900fe03640e78a2c81df03bc1c683e08083010439b820700ca1eb406d8257131d22a614e87a48acf12d43ca853390d61e9225ac7a5053a080c3a643778b721ef214ec04d01d622a20c3c3770f99020e3e684b506c61ec44d287bd072a03dc0c38795111e1f4c04187ad041e1e244af8a648107223c3e9849b053a009c3b884810b0e210411a88670ef21d9c1298082853b22bc4588181033e1de429983f50ee1061e24d820504121e243d6802912be20c445887d10faa1de41f982350a66164c0c385890ee2120c14e875f0472159a4d2c3890f9226843ca82050f12257c27187d09343223c4cec4e10fa5265e02a80590819220e1878a42800f001c001817a8fcf00a4441479b8f36252a399c7e70f050ed618f82ed04fa09fc04e83b483e70c7c10c825f03e60c34399809d03662802399c30d063e08643998827904e0ed24c8c2fd1069262e17e857b0afa15742ab846f030e06e24c3c2f91505241e0d889c882d70b740b5478f88a61e3a45fc027117d11ee232847a8a0f0c2448343b788ae141a043c3b7010d123e24789fc92f3274c4d24115804204524adc315133924de1838a3e91ff0bc44c348f385be25e246ec93714a122e62d084ff029a0f041ff417d89fe05f205ac30f0a9a134405a8561054623fa45ac4ff061e04cc0a6887d92ae101414d877e9067231c45a897e8ffb20cc2354245861a134412247fb8ff211ba146c2cb04ea0a323efc5010a9914f6230873d07b214f23ddc2fd13611ee622487b785f22a823dac44708d91ece18083608f4f0f6454040e58e7a030c072479b8aae16a4234479388520df23c3c31510691dfe22d81c08e7b11844c842c38efe1cf43c982030f0d05ae0b582c28f1f13fc3fd47758602281a2acc2cb0ab11db61eb86048ecb024c04886728eb70f4c32a459184ca164412f474592b6072a3a1c27705b20aa22e7c315101116de11088dc897f11241ea8a60893f0c8c06681d0892b117c1be447b87de05bc20d4469884a25ca221c42107ca11a443e83fa876708641d943b584322a3c13583b384be202c54f824087630b7c0d14337880616dc1ff42b98aba11ba041c2b9131501ae038806b001d007600e8336805b020c01687fc874b075c17581c4857f11e416d827708f611cc15f408f932e023a1adc05906b503863e4876701c21d321bec44708d5059e0ae81670b690d662568255098207e214fc0310fbe0d1c24a852a810f12fc04383a4807710fc410834511720ecc01d87ff0272) (ReplayFast.packedGroup 6 0x2312022c0f1043e022a021c3150f75010618581c4807f12dc38e403d819a098a01dc3d9127500ce019803b0c36047c328403b822e046c34240338cfa191408c86fa804706fc0e082eb08660752010c307077d007e41c87f90fed007627f89c08037108441a40178646284a009c4570a55000602280810001004600987cf00221ec400b83750f9900660ef81d4802f006400987cf0022005c3e8801b0e9a020c3d2401b803a1e5400987cf0e6e084c10887a50f5a006c3c4401d80261f3c10582050e9a00743c440178f4a006400880130f9e005c3ca820b01061d3200bc0130f9e005c3c482110e9a223c020401780261f3c00b85af0081005e00987cf00221ec439b80090006015c028805f0ece1d343de82130f5a235400f823904661d7c1ac80170905007e46a81e503d20a442398475049e07e411184c0803300643a6873700261f3c3d282130f5a082c3ca82110f12006c3e884dd0fa603bc12a890f000609b415a82b711aa234200dc493047625740f3800500060a64148887f049e11e411184c103ed00663e680190f2a004c3e7801f0f12083c3d684150ee21e9444787d300361ef424d80110f6212042c38841046a219c3bc82490ecd007e00c87950f4a1f5c00987cf111e01f200dc05d003300643c4801b0fa200764af87a4803700643c4802900261f3c00887b109c61e943e487db01ee15a43de807700361624241875f047227a405b83cd03c9006e025859310ed006600982050f9d005623e84d28027004c3ca80150f12148c10087ac802b00543e6401790be1f4a00ac0150e9a22ac3de88f1002e004c3ca80110f62006c3b888e5054600643ea840b083a12141f98849009e040c45f8593013a162400e401b8a3a005c00887b100361eb43ea84850aea102c00f401b802a1d3445587bd002e004c3ca80110f6220c400d401d803a1d7a00fc0150e9a004c3ca88ab0f7a005c00887b100321dc428e801b8faa226c44b40198f5a004c3ca80150e9a22ac3de84a111e2123c182801700221ec415187d507e6299c3bc896902ee22244c24017802a1d3400887b106c61f341b3835d0f790056021804d0027005c3a680150f12004c10687ac802700543c48019002e1d34009877110c600ec29087790b1a1f343ea81010a9e007a00ac7a5002a005c3a6886b13361d9c06e875e802b005400c80170e9a00443d880130ee2008425387a510d61d9c01e801b0a82150c2c485b300761eb41068789105e0d8c1c387cd0f7a0fd421688cf0ef21fbc3e9401b80221ec40c38064802b1e94009877100221ec400b874d0f920dcc00d80150f5a08343c48019004221ac4cd87670ebe00f404083a900ca15042988115012d006e29980e0802b005c3a688630ef200fc00887b106e600640098771004201942a08589112e005200cc0170e9a004c3b8818f03061eb44318778802f00443d880130ee200842538737118601443f687891052092c00b875f0a661d9c04080190f920ea406f87a5111e1f4c00d8099044e1f442968363071621c43de401b8a92162c26f801b12ca1f4200cc0110f620e4c2e187d1075a089c3d2839300221ec42b488b705ba122c3d687d5050a0fe4011401780221ec439b88c30f12121c0288829094e1fb418f82b100261dc40128033002e21ac12e825b01ce12c4456889300ea1ef41b1815d0f9a1de4024801880670e4c07940178ece01443e48017006621bc3de40338ef2011400887b10e6e230c3c48487094e1fb415880130ee20d241b287cd003310340ac4017804a00443d8873711861e2424384a70fda0144009877111de1ef41b287cd058a161c42087a510ce223c3e94013894e004439b8013081600cc00b874d00a21fb401385ad0f9a20a418f840d0206066445f81770576003c1a781d7043e10ec219843d05ee022c0de8143054202fa00bc0330f9200443d8873700c6005c1b980190ef200fc023878911ca22f415187ad00ae1f540c480e1090a01942a08589066a0e9c1d487d112c21d7a023c20d0087148c3d6401990c61eb42538019135900ce00984a700861d34023838700661f32023c7cd00861d34009840b06be129c019c40d10c600cc4d640438026102c1c985ad0f9a1024206403b80221ec429087cd0a521f5200ac5210fa9004e291801500261d343d684a7041a20bc3c4403380321eb200ac0130e9a1eb400a87bd105a006639b820d0f121e9401988c113fe094414a8804802b004c3a6804306c61eb400887b10f9a0d2c2c985890a5208343ea82a30f11004e02880271052092c0098409020622fc1b1838b001e036c06487bd00fe1d9c02385bf0695004e02888290496129c3f6831f0e6e230c3c480270ef2232c160827d001e01fc009836307260e2c3e487bd009200542998766802b00443d8834b0b2616542c4854b11c20f540624013804e014425387ed04fa003c414873711861e243e680110f62224c06483b500320d241b3841d0dfa077436840118e6e004401a80150e9a00ec3de80610f9e12341c887cd111a1f540098795094e230c25d841500a207ec3f687890f921eb403c84091536295c1438369081a1bf2009c01100c21f3c3e680150e9a0e4401d87bd03de012c25084090ef210343d2829d14da004c1268569033e0d443d68599056607c2030c0150e9a03b41c787c90f4a01844d0879480c3)) (q (ReplayFast.packedGroup 6 0x119410686610d221dd438281f102031eec08c872c80971194025408785f62112025c45b0b422524119809b0202142402583ef010e220c28c841a846708d41018232846b0f64119c00b04de2762113c51b083508961a984b70a2212ca111c02b004e1002061c6bb01861bc2103c7a90e8e081c3c8420b836617120b5c63f084e18e20a3c64d0cc61564310410588ca059403c4033872a00ac1ce400b828e002c0b580330fbe0414101820b0446178c54085ea832b06545254223864624fc0fb4147828e05ac1ef820304e21e72105c3df04061efa0a3c7df0065041627789e7020a114c3c78195028e0504288835310460f7c20e88b1073907c627783e713ce04140ca8353082d05ae0f8816b0415084e18986ac841b0c5437841f1841600cc04b87df0e4a1c4c18989be8163115c51940338c220f640058705006602c40b5c7a70d7502c617c866b08c20c5c1868aa1097e111c3448a0d0d1d00ce38280330016082c058872d089a155c2be85a900a610bc38984290a2a0c843d58175129a21a433082e303e20fb41a9816b066604cc23f819505ea0974261420b80161a42019c0330eda002c01985df0bf20414302860d084e0832019c033020b0f9c229830d09fe1e3c0a6854d11ed00ce1ec800b00660f8408287be8413112c223868e820b0414213871c820b1a4c3d386bc8207287c2888104816f059423280b68067002c05883d907c21efc1ec83e10362002c4a380330a9a1344105851d09ea1f0c23d87c10502040c00bc219002d040e06b84dd0f8900ce0198a6f0206109c104420d94e61132058c20d02ca02c2106c3e7041a02c618680b0841b13fc2298336841714642a64133861a13f409941038dd21c64081868684131ca434981030de9051e18684b70a3a06542954033828e180c1f187bf0ede00cc213842b0cc508160b4839484070f4c3034201872e12341a341fb859a17f2005c00b0c21025e16d809683ef1764214861283e310d446441c382be1934165864882d312dc25c847e80f30c8c03c415f859e0b4c37c40b1943e02c40a6410587ce13e40a1833f0671034e1a9847e8163133c265814280a70be4174404f82d2057a020c44703ed00b613e8a128017002c230853b00a60c5c0168579009e0104050c4490e49010618b84610e4a1c141ea8905151900b600580530a760104277845b0b42140452580a10059010618b84610a7624a450a8105009e02c43c981f7008102c618b8461061606bc2d385b10aba160c39e8839151a1be4370831f1079013e32d87b90c9101063c9846d07aa1ca2016c937047a133c265847f0a220d5c20e802d009e0102029c0b10616070c29d89290b42014c01a81230142003c0f881fa80830f7c3b1400b84021aec020846508b624a42d089490142080c005405788521cb2005c50903aa074c06b80d30016016402b84ef0a02292c26784cb047e11fc52485110a4612ca101c4650646075c0ea816f0ab508061ec80b10a7624a42d08053024602840fdc79d00fa0f8a0fcc44708921aca0fbc4490e5107ce1f38451122101f600789b90a3601f2029c0b10b4202844948123001e05a411e851f0a32069c029841c82bf057c00741f1879e180c03581ef86aa0e5a03ec00f00d624b2020c30b08aa010403e832c802b0a5c476888308ee0052005c00b000605220f3c66508521cc20efc10904bd071e17d8834837f111c2248726837b116c098850105be292c520877e82570fac095419f85f60f642248093098e06f44a78431075e16742c18571033d06f617d85a90b6215ac2c1819f833e0b94275419f8126131c11741998b62160c4804195899e132c23f40198646086418580b10032038c2ad888713aa075a00cc15b024600620c8c3010375063e2d289bc82ff013c0bf40b1861602c20c4c3150ded061e2b6880702f505de1678992805b24a401685a0821304240bb40a39252048c2d0894901c6028c4434183862a20da0bbc05b02f504ae095891482bb26244a7413d88c211ac2d485570279056613f895882871444286847e827b06e4088878e8267133c2954103862a26fa03ec1bd027a040c016897d00b201f208dc75703a10456232850903b102ce05180b3001d043e19d83db086e0f12078c1c3125e0bb417580a5013603c206cc927015a116450d812301b1041e09887d9124614d40b480670341008e0118941025e048c077410388ca0f9c22a81af03a60e9443a85088047059449f894100460bc417580cb065a043c29a410188ca03bc0e983a50136142207bc3e709fe0a240a640f38222071a078c9a901de221c0e840d9838a0bac07781d1074a058406c888681df032c29740ed9286037c29740e78266070c50d892f05da028c4d48887001e0bac4dd81d081c70c8c2ad81d081c3037c190845503a2075c0b6843d0a6a017406e40df819624f206ec8190aa1036621e805c806b0c3c22d829f0efe00d41fe83470922220a031c2db00c5031640b800f0682100205bc85b08321444157409980e6059442d851b034d025e13b89c6810709ac0f940818b062a1a03fc073034901f6232890a80f3156c0ec407793ce142c4cf406589fe21f4441406384ee29da030c5a50f65017e22884ff086e0ffc1e183e9099211fa02ec535113a022a028c1230a69013623086bc809706bc083844480930c3c4274047800e) (ReplayFast.packedGroup 6 0x1f7c0a8846b0b62160c19e820584ee0b6c1a4416b88b20c1c29d85790b0a07141378937149613241de83c10f3e05ac13884ef06aa081219fca870cdd0cf654386c0850313b414043338b5208fa15ac4250842198a04bc0970e090a6e13b833e84e309c421284290de509c631f84210c81025e04b86f0841b10ac14d416d88be197a080c16d0f41025e04b810112121f7c136820d0d221f7c18a82fd065616042bb8725067a1cba136c3150332012c32d86650c4211241e9845f149d040608089310d220bf4225820d106609b413886d30db60f4c22f818284e3173c0f887290e56085610a858084db0b7c2808309062a004c36b84c5042e07c43dd857d022215ac1ae423785f626ca080c101046e0664025865b0c6e188433282fb0af2131c2d08663011a10841384237820224ac3484101862a1b5c33081f10f7604042c081110aee11a43c7872e825b14141f5812d10e508361bb813506ee059403681a083c724e44de419d94ba0d9441a82fb0bb5025e0f185f7012e06740f185f9037a1f7c52e820d05fa178a106c23b08be080c0c141e3833a08ec04b820d0dba117c0de82b514b2078c33d420d8476117c382831503c606f4348419d812e08342f985fb05be24c42f18a5d0a020c2418a82fd0f760cac088857d0556155c2b581db147a17c40ce82170c1609b44f7420d812e08dc36e89310cee112c361820d065d08de382823712621a4211bc31508960cbc36b42158aee08fa0fbc31303c7112c17e8aa081ef0c1416f81b1064209dc53d81e3043a144a04bc661012e17cc04b85fb062a066422b87df1496131407b872f08be10941b285f10bc60bec4ad8835011a111c44c861281ef066422b87df04de0c240d8846501ee07dc3cf409783320f641bd809704760c34268854d0fbe25b40a684f10b521b7c2ab89dd046e19d40888560812f0dec36e83d90332115c0d883090a02292c26280970e5e10944b68a470b5216c4164856b0b061b0c19982fb0429025e0cc8457061206c4232809701ee29641bf85810aee2a4c21486ec86ff13ac3fb86c086f706641bd87df0e090dee382831507b20dec397896d0b62160c27586d686f7066422b83090362119404b80f7066616042bb805715250d962258990818b1144062416782ce0dc42da42c790b20d92037c2ed058d01a60378069001d0de621d897885470a8c0f5806d03510dde4a087d901dd0dd60368886816316dc058437380da17021b8c27d024e2432136c4c5002503ee13680fa82370c8408d436f87b626021b4c46501ed0d9e22b82ba86cb07b448f83ca86bf09b439a435d936a27ba1acc11107610d5e26680b086a7085c0f8857f13dd0aee13b82ba86a310cc0ec434785f60d1a05bc0b712810d3e2198884869b0bd413d8590869715cc2be8086825f04bc0e043498a4e273a12cc49f064603340ad816104b104960928135001d07860f0800e868f246c2bf8086868b14d40e2410b862a0b2c13a810b010d077e0ef8a12863f09ac405402d84320c7c0164343873e12941cb40938686024c04886168687171c04a85ca83330664392433f88a6142c4f640e187b217a206ec21f001d029606f80e1018e25f406e881905da029429a875712190cf622f894e866f0f4c53040e981d2168219ac31515190b862f0844f0bdd057e0af82e086671fdc174432d843e0a22185c2d3148d0bc6522896c846708cc54642e98d9e07c437242e785f60be436342cd819a221406f849f086610f40b6805d126d0b16066849f01c205b450a42c185a60b820ccc04b08921cbc22f8425033211aa15fc5a90aae0ae215ac277064206c4509821b060a087415a42bb8a020b6c4f642b988e20444031428b85ce0a2a0a4c853140a0522031c50100c50ade1348a631039093e1ef87be84570bfc16a81dd131a08ac04682e7049d0ad616d850103c627ac289875711b50ace4a4885312510abe22f872e85430c7453f429f86261c3214ec429148d0a6e1eb842e852f111c390418d862e1ada0bbc31702ed012e0258724830b0bf42258461062e063423587fd030a08c2142c6310ba224ec30e425984d62a3c04e830d10220eca12bc2850b99067e049875c8327131c12b404b809609640cf86108097064c2328885009509462ab825084af0bec40482e504ad064e14b81930c510a5e0c98449052e0f4c230846d0b62160c0058299950e18ca14bc4610326112402583d3129e28ac2d880c10b062a1c31b8083052b25c432642918b62160c54385f085130c7c423419383261aea127ca0b0efd064e2308199129d02ae18f81af061608640558826831b0bf40c9824f12a215540c682b8832711c417e824f03262542142c31309d509fe263827187a609742b7891a84bb11242bb85531239096600586d684af113c04a84f284ab18b421586ae82d705ac21584290dcd0946341844f0d9d06763b285e3012a17c20c2c185113d030e0618610821f11440874047833a011a03bc30900ed093e225898a846f117c11b424d87b21db2124c3d9040508fe2108494847b0b7c49a4213862e084a11dc00b0e5d0566287815884730c7c15f4237888e110a11ac3170e89071e22381c684670c5418b86a280971c941e980a10096198435d8461033211b208cc449088e195a025c04b023107c618a84ea82331c9408c86f10d22173c36b41198892)))) (q (q (q (ReplayFast.packedGroup 6 0x220c4f682a506a101d610c816e8067117c236802f8b62160c14a40278042066402582a70e5e009c1f18074804f0084025802f05b60a0c079832301260f7c09080d1114e288c01381e90eaa05cc291803283d3147c017412193ea2252049c021009600bc14180f30646024c06883df0242012c0cc82a707be096c4a288e90ea504860b985230739024e01782db0042012c14180f307be024c0b7804b0e5e117c0cc82a70432087c05d87391476172c482825681270c8c00381d0805f00840cc82a7009600bc1f1872f00eb0b3c3f2402f80420664153804b050603cc01780cf01a20f7c0b68075114e268c09089f10172241c14280930ec10486529894480eb0a0c079802f01a20484010828301e600bc1ef80d10096140403a894482e7158c436407591d228da017c28301e60c8c017817313ca01d20b9c003024314041b5402f80420664153804b050603cc191802f07be04840b9825f102608041ef8199054e0e64474873282e7086405f89ab11d20e64409874e8243140c27b8a530242097c40983968243086411081e902d21cca017c02103320a9c025828301e60c8c0d8800307be1404090802f04ca1cfc39c84d5100e174430785d50b96131c21084e482df0c8c3a581d0822b033419187c702e605bc08a81558b6a055205fc2f505de02fa090c2f505de27aa05fca390a8d00860d8828301e60084403836680f709dc4f9402b86d601d2010c28301e600ac24f88850042071c5458007086602fc03d851f0a460c245258921055a09e408489cd058501ee2808a4b12420aaa015c02b0fbe09ca015c28301e60c8c0fd851f0a46146c2a68457149608940e881d501a210f423281210e5e07fc39d88a700f6009c0158363078a0e24206833c83ff09ec0ff878a844b115c52584cd09920c24008854d05060d2411288a700f622fc01583630f461e64274876a844b0a0c079834901a20c8c13d83770b7a259c13082f5044a001c40f892105590896277822508fd0dde40d878a86930a0c079832303ae11944fa820504f7269c0b5c3e102d507ee14180f306460c2422b87df14960d2426484cd05ea09ec23f81fb094e128c13041fb850603cc280832308ae292c3ef8309069213341a680d104f2156c1b582f5099209ec23f856303f50dae51189ca83f71404017837707c209341b5875103f61ea21bbc457134e292a152c9eb05490cf619e877286ab140418483490a4a0bd413d84a90a2e12bc134433f896e23ec2538268867b1f843f884e90fe50c1e189864c859f10842118650855302f414280930eb9037606e873e84c7274420342059026081413142a787a60f642e842a1864606c443284fb0551081612f8811101e12ac45141c7819a0c8c0d8826b04320c1447e80af132a0eca0aac21f1115054e1f3881482a30f6430840f38cc203cc3ef819881e7030c22f8151012e0c24079850102aa0c740a981c704ee0b6c03182a70222076c10284210cc6279c3dd84c506a6185a102c3650c41071e18e862105fa0cac2bd855d032f118c3264153863a14041848199084a054c00982310896081422f8179803e1a0a0aac62d08be109418a83650cd903ce079845b057503ce0a880f3063a030c0aa81790af2198a0bcc44708420c1a0aac15101e60c74061845f054225bc2bc84470aba15ec00f84eb0d9903ce22d85011496131418480c302a2025c2bc80f304ee0b6c15381db06a61a6a079c09702a2065c0cc817904de03cc0aa419788be071a0aac42502aa1ab416781970fed05e60a8809708be05e40e3c1c7084218aa0bcc097081605e4212877d02ab0554356430788be11ac11885b102ae160c543862e838f188c3158315038d09c60cc86588187030c3974215822215ec2ae898308dd05fe2bd80730aba29c40d240c3812e05fc35d80c30d2207ce540810787a61c92070c46d129e038206ac3d30d61030e0258107037a09bc06a83df0492030c3b4417f8d7609c416f81f309de0c2428087df00261cb426684c9088e050c23f817f042909c635d87df0cc209c439681850af21a42138c4470852085640082fb0dad05ae126879c82a31b7409cc151012e04e40b589750fbe1a8c33b86eb033b0f4c540416b82a220cc04b815102d61a7c0ce86f70cee085436181930dd508562808309002613342648306833b09c410a819d0de90afe08887ba833b0c5c11f82bf03390c1e18b82df09de050c292847f094a10740a7846f0aba15ec542833e833b108411f82310b62055c0ce417f884e00fe01f852482d724c40a8413982a20b7c04b816b060a002c18381390a0a23cc3a18279034605fc3ff430782d6025c183833d0476117c18b83550bea17741aec42106c90d563d38676867b08ec2f386a10cd21f7c21082fd0d3a2a541b0430782d606f40a8416b82a220cc0b540378a0a0b7c428827b13be237c463897f006e279c45a8a63118227120b5c0970d460c1c137827108c214043d1816b07b20cf43378317149d05ae2ee831702d61eec1fb85f4867b1184236831b810216c2183c0970d46054436181310a0208f43bf80631106076c04684c5045a15ac2be833d063613aa138c44b088e19e210ac33f042a19e20cec583067905ae18b846106ca067454b833e82a31b7431e809702a21a8c0c2867682a3066404b816b060e29e422c8a4b0d461bb4223842908c2) (ReplayFast.packedGroup 6 0x279c0ed84c506a501e614180750026030c22f8079027101d603182830026025c34d4063802224c4031844b088e027a031c0750506004c0618139002201ec21080630126141c349409f802220cc34940638506004c09c80750126018c08883030aae15f40f8409380ea0a0c00980c3027201ec2108011106607c42bd855d08c61c3a03dc45f00f311ac2d8858303e101d603c82830022004c0618833081601d203cc6710506004c0618139063a08c40ab801105be01e403d86ce80f30a0c00980c308be11ac2d4855702720c74118815705720674364403f83e215fc11b4013802220cc00889310025007e17d8800802700fc03c803f0ce2007c01f801300eb1b6421086da8027007c230803f00ea004416f86d9084e004c4a786d280eb0c5c00884610b4e16a42ae8557039611c40a78358803f00fc3398461003e0044225846b0b62160c04982fd00e900fe01f801f0d7500fe348801105be00fa049c2df0612016c031403f862e13ac10a87ba804305a4292401389de140418480210026132423f8143007d01e600f869680eb084c195405b84ee275c022812480ab015424b404788c21aea022c1b50659007e008801f05be127c0b0888508662a64191893f019a140452589ed05ea0d5419f81fd02e500ce24f816102b6221421e8a99019a0c8c0368887008a0372014c2730e7d007e1918011003e0f344918131100610cc0eb85bb1461007e0088309003e09dc0b182d913ae261442a821f03ea0494150401f80221404019802904921cbc0088833003e1084127401f88be1a2c23685a90aae007c023402986121404009802100220b7c19189f304e609e41a680cf01a2156c09282ab005206a2023c2e10c11007e22f868b08da16a42d885570b0625c400f403385be11940b287d900f204d44fd82aa803f1c2c4de86808023007c14180f300ea09ac4ed801f050603cc03a826b0432091403b8011006615e40498663013e08fa019c05b012618b4023803302ae0f4c2af40938096199203ac01f050603cc03a88070472110421c8159032901d603b8075054e004400f823b08be024c2bc811908da027e2d3855d032e18b2049c2a708be016c049846d008e169c2ae84630065024e2e4862703ee185203bc19900eb1f7c00f4065856a079a00fc011003e012c52a81990c5a0664023894f0b62160c14c40478332196a019c19d0c31007e33084570576011c2bc8033003e1c3c23087930b62160c54386ca803f118400f40478066115c15d8461030a05e2019c0110d7500c60ae8636805f087c06483a3013e022a015c3db10750086239847506ad004614180f306460084282802f0362011c0258199006209ac153803301a2094c1ef802b04761efc0c3851b0eee1044008402b8056081a019c02f050603cc01082190066141419181b103ae10ec2198292806700bc14180f30042011c018826b03320a9c02581b1100e0c8c0e883df13ea201408482068063012c01880cd11fa06c44038219024100c602581b1100e0c1410c85050646019406780d100661d64120803112f604a2018c0b90282001c01881d5087629f2019c0d1019e00cc4bd89f080670c1410c899912aa00ca032c1b1100e01d2023c7df005d00ce1828219064606c403a80cf01a228b2017c047033200842bc805b005e019416d875b006501960108579008e066402d875b0536051202dc44b08921872023c0930a460a0c079832300421414032807700b6024c16d812d019a04044f3895d017e1e1424f87cb008e08443a440bf817e10ac2118664817f1c6c212864e816327dc2d44093850603cc010850500ca024c03b80cd0646045405f833f025a23ec2e180b0825b114419d8339086e0de208ac35513cd024e228809306820504203843b1109040622883410282001c4f184068127033413b810102e20554007407782a60452032c2730042279c14180f30126226409f806514c6207447f807680cb04fc032409380b6012c0cc82a707be05b4049405b8042114c4f383090a0a0a0c079832303620aec01e816f025a0bdc10f89f30a460734071800f1242016c41f416f86120edc22989e7064609e41a680d10ab605ec1a0814104c500f622981b106d100be0cc804b004f09c430f81930c690086013828301e600bc13580cd007a0084025832303620c24280828905ee05bc0e8888302120ada0b9c81d04d105be01e828301e606c41848289004206643ad868b028b066402580330cc900be0a2823b050603cc0d8880700420664025816d0cba1084017837c828b00840cc804b02da00f43978309130a1974210837d0b62160c31b830709d5024e0cc82a8807b00840cc804b02da009c14180f3043200f43ad850101260b240a280350b4203d43d7865c828b1a2c522846c807b0a0c0798027043209ca019c1990065009e14180f3004e008401e8323036208641828995019a23f41d980a7100e012c12f84ad09ae08742b6810901c50486191825f095a06c418482f70212076426b8433097a292a01ec28301e6009c01e80cd061226140b7403d804e024c010850100960a0c0798323019a081416d8221007a07444418035125225a426984890736099a01ec2db019a0c8c0908473101e00f40fe882b000605140ec87550866248452541218442134c1a78a4a8127140414180f3019a0c8c17782f5139e)) (q (ReplayFast.packedGroup 6 0x401f80288003006c001800100460b4449485a10222023401a82dd0f2d00d610982fb03ba0b44193857d0ad615cc1458228803700a401f80011252168402880670036026c48c8029006e000c0098949009e24a4088803508920bec0d382c905ba084c02f83290afa16042b985770d5201641e88061009a11b202cc0590d5501861e88331084e0f743fa405f9252048c4a4807c8053006c000817d0026000401b801b0052017c17d8297062e1184124883680bf0bec49489490b42026c028804f00ce069c16482dd12a215f42b986ff0e1a24a408882fb00b309d4492403f88920bec19b4029806e00a200dc01b1232000200dc01b05f600dc01f81bf066e1c8a01fc2fb007e112419b403f863608fc394401b80061afc0098001006e000c52a801b03f2295435e894f07a600fa00dc1f905f6063400d86b2807f16a42b589290b420234088803f0d6a1a9c263898c807f16c42c185ab0a7216a42cf856b05f60f9421083fb09e2220c262822f09ce08b4172820f064900de01b88b5000100de0018059006e00fc34b846107b21ed436a403f80b2000c2d88583007e1a6a024c317065500de02c8049000617942f7844708c20a4401b846c80b300940008059116a1cb4230831705f6111c5504059800222d4024860d0092009422382fb02a22982024c92b00030004012846101820c5c0d6855d0af600fe54386d6800b0f54002400180021a4401287a70c21000600086d68077253c344403988921a22014c0030d610006012869100f60bf4225831708c22a1c2bd857d15021eec2ae8557079e0474089846f035a06ec04680fb01b6092c000402580061aea011c00300261aa2007c14b036621e2001c0230006003c39783e702ca1194012801308a613fc3c783df04920ffc09b812703da04143c1809704de1fa411382870fb9009601180030e5e11440d8846502ca0f9c20c885d02060e84209400580c211b2001c0231232000c007824907be02f400280250eba02443924025801e1842002c003001e09241ef85df017a19cc0cf868c8007008c0738005004a117c00780030bfe00ec3654005804a19fc001c32102c6003c01182dd0006001413784ff007d009601184ff0046003c014826f02d6255c088833b086e1a4404b83010072112c228845f004a00fc188804910ae0f141e78939037101260e9843b057e21ca01fc40b135e07540e8843b10ae0ce4507833b077209341ad877b0fca103c3f14025801e1a44014826f012e008c01c82b10026221c01f83a308761e3401282eb05e60c440e7814d01160f0415f8404804b0e8c0d881d70276009201fc03f067207b419d83e1049a1fa450187dc807f066c43940258112107c507400581c6049c0d14003800a000c09b834114be28941f08025112100a601182b1081600e4014803f01c6049c1f58872807f0c8c0ad89690ab621cc21d81d68053008c01c802901c6049c0d04029804600e4191800f056205840ad88870ab6087c0144039826e0d04202402f953200fa007c0390046003c078802f049600fc38686830b9e1b3a019c3e7013200ca01cc6d7004600bc01c824b012e06ac125835f021500e60788690805f01ec01780390dca00fe16e803e80732a64389402f801e008c158802f0dd61b0c22489190cf62964165809510f500be00786d700f21a440c98724801f008c009802f08a2136c4a180df02c610f4063816706e20b1c007881700da00e2017c02309fe0124017872f00670f9c05b402f81b200bc389831908be00cc211871c80670d94348402f804600bc3718023005e0364019844b0cf500ce011802f012e036401986c2809313fc039836f06760f6c1a184cd00bd00ce52c82cb0066108c33b887b011a043c374403394b20bfc22f87fc805f221424f802f087605840ad80c480471cb402c80230066024c39780491281024e02c80230066024c210845f088e01244a18a59013d024e0098323036224a44a485a114320c3c05d821f002a0bda02cc02300661164049894102ca24fc5378a1105d607140598a2100b2245a04fc01305ce20d2049c01305ce1cbc21082af088e028c3c386f0804700cc01186d500f21bd403c8093012e24a42d08111011a021c38740238dae00cc04f80b900f2024c04b802312521684088808d010e1c4205cc07900461bba04fc421013e01e404b82f90126036449485a102220234043827f0e11021e10b82f905960d2c043828d0afa13c42b589c31105027e03c86f0812701e426d80df06420b7421982bd05da09f41a24079910a127c0668433087a05840ad853500ba04bc00740338e5a1a44019801300f201ec2ab857d153901ee009870480f311342fd89770d8d018e2d88583153900fe190803e80671cb40198691012e11342ab857d00c6251c04b805305d101d603680ee80c7025c22685570b5208fc2be83010312244a019c691093e056c0b08a6f055e2a64066803300ea01e403d8063089a155c2be80530e2101ee11f835d0b520c4c1284079853e0d743954075855e111c00985b501f20f3c23685a9149e155c189844d0df1018e0098702807f058c0d382bd00da09f4076403787b217b2009c075088e112c03182830026025c09c8011006e19b4098877f047a02340ed803e806f199c01b869880eb0a0c00980c300f21084008807500c6025c09c86bd118e) (ReplayFast.packedGroup 6 0x261c01480310e5e1c4c01580ad08b21454434881b00de0712018c02300320b4c17c89510b0215dc2308235029e05dc4c3823b0e5e0544217818b0e260f9c00c81810052116443482730e82088c45040238032118416982f912a216042bb87930afa15cc2b58317145203040bb8987005200fc38a8023015a02ac36c822b0efe131408880311105008e00c802908b2012411d82730066008c36c405f8ae601764f08a171381015e01484591171013e3d580d102ea116428a894d10d211ec17183ed01661dfc2d189b7078a133426480d307c1012e1e0833880331984025803f0002006435d404b8096013c05083170086117c02b405b862e117c3db405792621edc382404f8012174c000804f037a17e2027c03f0002006405a804d8bd6080c30582f908922982021c001001e08ea01fc03f0de100f6212803c8083015c217403f809a010c06d8041005200fc04b804f0e5e08ec13781510f3a13fc4e083e0807b1cbc187803c809f1094185404d8086010401f80970e5a10a41ec842f0b62160c19a4043808200fc04b80430d22252c2ab857d0669010e020802912561842020c041007e025c026804f0c42112c0218315141218dc19785d90f76003408880558f1e1992021c041009a013c310803f012e198c08f8042809f00fc04b8001001e282418a823b08be08243db8036809b010401f80970506001c01c8005000208ec22f83150f6e001c11d845f0072013201bc6130bc6002e01b844c800b00e4003800b0c42196c2ec816d000900e622580388083010448c8660808301040258660808300fc04b800700161cbc22f83150082001c14187b7009900fe35d803f009e003c0c28660807f1a44027800f007e015402d80590e0a013c00382330b0215dc397802b041a1c72015c0ad07b600aa02dc04f001e00fc02c870508c208cc2c085770f261cb202cc00f0cc10156382800f130e1982027c04f0d7501463d9866c809f1bc4308853d07b2112c072808d0b421a42026c5fb04060162022c30505b201140268277114a275c0f0404b8a76000201bc557066500ae01583a3006d002e025800b000100de4f0833b025601a40f788188067216447a81c0806313c417f81dd05aa0a3a017c92b0051009e007800d012e191c00381c70025009605784d1061a0c7a006c00712560a0c003800f08ae18840128423056a0034329402580c625ca006c4ff0019005615f8956801b043c19d8957015223ac1ff40099256001e00780290caa003c00880290c8e112400382f9066d001e00780290c52009c012800f0022012c01480cd110a10cc21e800911f2127c19181af061e24a400682b3002a001c01b4025801e00a40128027006601440274027801e00a4314800f002200a402a8649001e012c014802f004e003c017805b0052195422f800f005200c202dc0290c4100be548826b0646033410c825f095a06c4007804b00520c34041802f03b22074219814d0a5613c40a3405985f2060a02ac00f005209b4321400784d6029424f80070eb60794323863703ba1e0c07a85a080a3003c17c8029023200fc02585a1129203a404d811b02da1d6c31e805100ca119a028c5b10b06070c422404f801e00a4012800f007e28542d0892912922424046811100b200a402a80d70eb6014402784c5110614743f54059861e0c8410580851106147c28c8148809f00a4028804e80ab18ec32580870c6101460258064809f09742b78637126618f201bc81910ca015440784d3029900ce2d0808d061e003c51380a5007e00a40a684c50c8618dc0e18346805f086404181de804b00fc04b8624801f003c019802500020c5c02782fd0a9a147c3dd832b022205fa012c00f004a00cc01783cf062e013c17e800109a215341e3851f111a136403681a5029e1fec1954033820e00be540804e804b003c000830d029a13440128461129e1c92012c001061a053426884ff009e169c2d485b10aba155c2c1846f08e2210c0a78111059210140d2807f06e5003e35d8033001e00040128283015e09ac027830d09a2115c2a6802f14b204cc28f82a30f76091c088821b03460dd40d440338002003c1358037006601cc0178001009e09ac2258a590f76044402882af020e293a019c3dd0e2e0004135804f005e00cc52c89410f7603ac0888050801f003c00082590d7500de027805908be295401b869f0d4a0c543dd8111023e1e3c35c4059809e0bf4225869f01aa060a007c6bb0002003c0128283015e134422b854d048604cc28f82a2801f00040078283004a1aea007c6bb001e00bc039804f000200941808a5900b6016415782bf00a1016e02785a90b62155c2c18471065204441648a74801f013c0db8001001e0f7438b8032801f02dc4a0800f07de01d2019c71d0e5e108c3df400f816e24fc4a084650066014421a843f07de0bac17980cb001e027450e4059809e112c000846d079e03f407f80c7011a029c4438a2f10f501460b281a0809f00044848690809b0b6402d400d859a0b12004c009001900b60d9802c802f06c400b4049830201da01fc28301e500de14180c2806b0434140402983020662006c00d00b9009612c809680370c0400d40238f020774383401b888e047c001c461016211aa000c001004a11844a785b10b06000c17c80490049000600080370da5000e00986c50003))) (q (q (ReplayFast.packedGroup 5 0xbe4212842b0afa1a5402f86868017002c225836d00b10016003800f084a009c21182b50c5a194c27f831700290006001801b003a00044a585570afa00c2000c003003600742258001008608ec2ec81c3002d0006001801b003a112c00680010bb20ad40e18005002f023c31b40018006108422f801b003a0c04225803f0002006400b8035003e114c27f8403022206e40a88938803f117c0048037003e0c4c3db400d889607240068001004228243d3804c8043002402d8036803b002434185e304ea0be40298313059615f42b9801d146a1884014842508561a5402e8686803b0024000804308be10843498a0900721eda00dc0030016006c0c080290f3610a43978947030a095400e86bc8037006c01080430cca251c31640218036000c22f842108461984001800b089600fc00082dd061a086400c816302a211b42d485570322296c0468111034a008422b8a0909a204cc38f824700e207aa010c2dd02c6112c52d8111034a0644046803f000200b410c83010c220d84394871909fe01c40358a4d0ab6022a00cc0090bd61af450480e10b4a006200dc003001607240068001008610843d3861314120132006c7a70bb1002e004800b146a1884014842508561a5400e8686801700240008043061a108421186930d0e0b7427f814d099e132c289884d0041000e011803f0056112c001894b0aae16a4235845d110a011a001c0230006003c01f862d001a2a2c33240038016008c230800f0056112c180801b000611ac08881170b4e1934331855d08c60152005c02b0602112c011803f0016252c08b8557000616a423582af15121aea005c025004600ac005803f0602112c0078665151204f43164025804600ac003803f004a003c3cd89730c6e009c2d880810c59002e01f844b001e002c017894b0aae16a423582af1512011a017c00f0cc6199400d8a890c590016004823b0f362824002402380461842015c0090d21002e3cd800a80470b44523400b8016198a00fc0090d06002c38a401980a21ada004c019005e0064014801f001200f4011400980120064024802b0047008c00c82d7148d007e01180190052007c0048049061e16841ec86a511ba13fc397814d07ce012a00fc019005214ec004801900921c0435284470852007c362402b88521c02011c009003201242fc4009803200a4495830f0032002401183e700ad008e397801905a605441784009801200ac00c82d3004600cc01f8029009206040278151006216042bb804080671af414e85ea8057006416981810e5e019422f802b148a1e4a018c04902bd00ae52386128047008c00c82d305f2118411a814f02ee) (ReplayFast.packedGroup 2 0x10c22f800f000a1adc2f5818f01c100160f9800380020044021845f0026002401f866d00061a0c231855d0b4e1f7c01d4003805a0112000c7050006000400780070016003400280151296155c2be82c0802b0034225864d0cca014c2be855714b61134088878f0cc500360048683146a188413a80530596)) (q (ReplayFast.packedGroup 1 0xac17e844b0086117c0078203106d000e015844b0002004c008800f000603dc021845f0c021f7c1ec81e30e19000e00080130fbe000c22580010022) (ReplayFast.packedGroup 0 0xc189802b05fa112c00080110086117c5508001002600443ef80030626)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15717 : (runProg 6 (evenMask 217) (s15717,get4 s15717 0) p15717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h16 h24 h39 h56 h63 h80 h84 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have u17 := (R (R (R (R Z4645 u39 39) u63 63) u103 103) u127 127)
  have u81 := (R (R (R (R Z4646 u39 39) u63 63) u103 103) u127 127)
  have u33 := (R (R (R (R Z4647 u39 39) u63 63) u103 103) u127 127)
  have u97 := (R (R (R (R Z4648 u39 39) u63 63) u103 103) u127 127)
  have u20 := (R (R (R (R (R Z5396 u39 39) u63 63) u84 84) u103 103) u127 127)
  have u32 := (R (R (R (R (R Z5731 u39 39) u63 63) u96 96) u103 103) u127 127)
  have u48 := (R (R (R (R (R Z5831 u39 39) u63 63) u103 103) u112 112) u127 127)
  have good : Claims4 f s15717 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u20 Z991 20),(R Z2184 u108 108),(R (R Z4848 u63 63) u127 127)⟩,⟨(R u1 Z195 1),(R Z1304 u81 81),(R u49 Z2525 49),Z5131⟩,⟨(R u1 Z408 1),(R u29 Z1506 29),(R u126 (R u124 Z2985 124) 126),(R (R Z5625 u39 39) u103 103)⟩,⟨Z565,Z1845,Z3618,(R (R (R Z7399 u16 16) u24 24) u80 80)⟩⟩,⟨⟨(R u1 Z44 1),(R u93 Z1083 93),(R u48 Z2243 48),(R (R Z4920 u63 63) u127 127)⟩,⟨Z281,Z1352,(R u49 Z2591 49),Z5228⟩,⟨Z483,(R u93 Z1591 93),(R u124 Z3093 124),(R (R Z5789 u39 39) u103 103)⟩,⟨(R (R Z613 u80 80) u108 108),(R u109 Z1905 109),Z3726,(R (R (R Z7428 u16 16) u24 24) u80 80)⟩⟩,⟨⟨(R u1 Z91 1),Z1142,(R u109 Z2324 109),Z4973⟩,⟨Z300,Z1409,(R u113 Z2714 113),Z5419⟩,⟨Z505,Z1756,Z3352,(R (R (R Z6781 u16 16) u24 24) u80 80)⟩,⟨(R Z719 u80 80),Z1969,Z3868,(R (R Z7462 u16 16) u80 80)⟩⟩,⟨⟨Z139,Z1196,(R u48 (R u45 Z2386 45) 48),(R (R (R (R Z5035 u39 39) u63 63) u103 103) u127 127)⟩,⟨Z360,(R u29 Z1468 29),(R u56 Z2846 56),(R (R Z5520 u63 63) u127 127)⟩,⟨Z543,(R (R Z1817 u97 97) u103 103),Z3464,(R Z6974 u24 24)⟩,⟨Z926,(R (R (R Z2081 u103 103) u112 112) u120 120),Z4761,(R (R Z7645 u24 24) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u20 Z998 20),(R Z2188 u108 108),Z4869⟩,⟨(R u65 Z232 65),Z1327,(R u113 Z2549 113),(R (R Z5157 u39 39) u103 103)⟩,⟨(R u65 Z446 65),(R u126 (R u93 Z1533 93) 126),(R u126 Z2990 126),(R (R Z5672 u39 39) u103 103)⟩,⟨Z573,Z1851,Z3633,(R (R Z7409 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1116 u24 24),(R u48 Z2255 48),(R (R Z4929 u39 39) u103 103)⟩,⟨Z286,Z1356,(R u113 Z2612 113),(R (R Z5246 u63 63) u127 127)⟩,⟨Z491,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R u128 (R u126 Z3199 126) 128),(R (R Z5801 u63 63) u127 127)⟩,⟨(R (R Z617 u80 80) u108 108),Z1937,Z3759,(R (R Z7436 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z103 1),Z1147,(R u48 (R u45 Z2331 45) 48),(R (R Z4990 u63 63) u127 127)⟩,⟨Z329,Z1413,(R u126 Z2768 126),Z5445⟩,⟨Z509,Z1765,Z3375,(R (R (R Z6786 u16 16) u80 80) u108 108)⟩,⟨Z724,Z1974,Z4734,(R (R Z7466 u16 16) u80 80)⟩⟩,⟨⟨Z174,Z1200,(R u48 (R Z2457 u16 16) 48),Z5059⟩,⟨Z382,(R u29 Z1483 29),(R u49 Z2895 49),(R (R Z5550 u63 63) u127 127)⟩,⟨Z547,Z1823,Z3506,(R Z7110 u24 24)⟩,⟨(R (R Z932 u81 81) u84 84),(R u109 Z2115 109),Z4775,(R Z7664 u24 24)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u20 Z1005 20),Z2199,(R (R (R (R Z4882 u39 39) u63 63) u103 103) u127 127)⟩,⟨Z262,Z1335,(R u113 Z2554 113),(R (R (R (R Z5171 u39 39) u63 63) u103 103) u127 127)⟩,⟨Z459,Z1553,(R u124 Z3033 124),(R (R Z5681 u39 39) u103 103)⟩,⟨Z580,Z1860,Z3642,(R (R Z7415 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1121 u24 24),(R u45 Z2303 45),Z4957⟩,⟨Z290,Z1360,(R u113 Z2617 113),(R (R Z5277 u39 39) u103 103)⟩,⟨Z497,Z1723,Z3321,(R (R Z5842 u63 63) u127 127)⟩,⟨(R u109 (R u93 Z660 93) 109),Z1951,Z3764,(R (R Z7451 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z117 65),Z1179,(R u109 Z2360 109),Z5014⟩,⟨Z343,(R u32 (R u20 Z1424 20) 32),(R u126 Z2780 126),Z5467⟩,⟨Z518,(R (R Z1791 u33 33) u39 39),Z3422,(R Z6818 u24 24)⟩,⟨(R Z771 u80 80),(R u48 Z2041 48),Z4742,(R (R Z7481 u16 16) u80 80)⟩⟩,⟨⟨Z182,(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R u48 (R Z2461 u16 16) 48) u64 64),(R (R Z5094 u39 39) u103 103)⟩,⟨Z391,(R u93 Z1489 93),Z2946,(R (R (R (R Z5565 u39 39) u63 63) u103 103) u127 127)⟩,⟨Z555,Z1827,Z3534,(R (R Z7200 u16 16) u80 80)⟩,⟨(R Z962 u17 17),Z2136,(R (R Z4812 u63 63) u127 127),(R (R Z7670 u24 24) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u93 Z1070 93),(R Z2237 u108 108),Z4909⟩,⟨Z270,Z1344,(R u113 Z2558 113),Z5215⟩,⟨Z472,(R u29 Z1564 29),(R u128 (R u124 Z3079 124) 128),(R (R Z5760 u63 63) u127 127)⟩,⟨Z593,Z1867,Z3651,(R (R (R Z7424 u16 16) u24 24) u80 80)⟩⟩,⟨⟨Z87,Z1133,(R u109 Z2317 109),Z4969⟩,⟨Z295,Z1394,(R u124 Z2668 124),(R (R Z5285 u39 39) u103 103)⟩,⟨Z501,(R Z1737 u33 33),Z3335,(R Z6719 u24 24)⟩,⟨(R Z694 u16 16),Z1962,Z3848,(R (R Z7456 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z127 65),Z1184,(R u109 Z2364 109),Z5023⟩,⟨(R Z352 u103 103),Z1442,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z5493 u63 63) u127 127)⟩,⟨Z536,(R (R Z1812 u97 97) u103 103),Z3454,(R (R (R Z6934 u16 16) u24 24) u80 80)⟩,⟨Z776,(R u56 (R u48 Z2050 48) 56),(R (R Z4750 u63 63) u127 127),(R Z7570 u24 24)⟩⟩,⟨⟨(R Z191 u84 84),(R u93 Z1286 93),(R u113 Z2511 113),Z5108⟩,⟨(R Z401 u80 80),(R u32 (R u29 Z1501 29) 32),(R u126 Z2978 126),(R (R Z5597 u63 63) u127 127)⟩,⟨Z561,Z1835,Z3613,(R (R Z7305 u16 16) u80 80)⟩,⟨(R (R Z984 u81 81) u84 84),Z2156,(R (R Z4830 u39 39) u103 103),(R (R Z984 u81 81) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u20 Z992 20),(R Z2185 u108 108),Z4859⟩,⟨(R u65 Z221 65),Z1307,(R u49 Z2528 49),(R (R Z5137 u63 63) u127 127)⟩,⟨(R u65 Z434 65),(R u29 Z1508 29),(R u124 Z2987 124),(R (R Z5626 u39 39) u103 103)⟩,⟨Z567,Z1847,Z3619,(R (R Z7403 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z45 1),(R Z1091 u81 81),(R u48 Z2247 48),Z4922⟩,⟨Z282,Z1353,(R u113 Z2602 113),(R (R Z5234 u63 63) u127 127)⟩,⟨Z486,(R u93 Z1593 93),(R u128 (R u124 Z3096 124) 128),(R (R Z5790 u39 39) u103 103)⟩,⟨(R (R Z614 u80 80) u108 108),(R u109 Z1906 109),Z3729,(R (R (R Z7431 u16 16) u24 24) u80 80)⟩⟩,⟨⟨(R u1 Z92 1),Z1144,(R u109 Z2326 109),(R (R Z4978 u63 63) u127 127)⟩,⟨Z308,Z1410,(R Z2731 u125 125),(R (R Z5430 u63 63) u127 127)⟩,⟨Z506,(R Z1761 u97 97),Z3355,(R (R Z6782 u16 16) u80 80)⟩,⟨(R Z720 u80 80),Z1971,Z3875,(R (R Z7463 u16 16) u80 80)⟩⟩,⟨⟨Z141,Z1197,(R u45 Z2395 45),(R (R Z5041 u63 63) u127 127)⟩,⟨Z366,(R u29 Z1470 29),(R u56 Z2852 56),(R (R Z5524 u39 39) u103 103)⟩,⟨Z544,Z1818,Z3467,(R (R (R Z7070 u16 16) u24 24) u80 80)⟩,⟨Z927,(R (R Z2082 u112 112) u120 120),(R (R Z4767 u63 63) u127 127),(R Z7652 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u20 Z999 20),Z2189,(R (R Z4875 u63 63) u127 127)⟩,⟨Z244,Z1328,(R u113 Z2550 113),Z5158⟩,⟨(R u65 Z447 65),(R u93 Z1534 93),(R u126 Z2991 126),Z5673⟩,⟨Z574,Z1854,Z3635,(R (R (R Z7411 u16 16) u24 24) u80 80)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1117 u24 24),(R u48 Z2260 48),Z4930⟩,⟨Z287,Z1357,(R u113 Z2613 113),Z5248⟩,⟨Z492,(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),(R u126 (R Z3209 u125 125) 126),(R (R Z5806 u63 63) u127 127)⟩,⟨(R u45 (R u29 Z628 29) 45),Z1940,Z3761,(R (R Z7438 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z104 1),Z1148,(R u48 (R u45 Z2333 45) 48),Z4993⟩,⟨Z331,(R u32 Z1414 32),(R u126 Z2769 126),(R (R Z5446 u39 39) u103 103)⟩,⟨Z510,(R (R Z1787 u33 33) u39 39),Z3385,(R (R Z6787 u16 16) u80 80)⟩,⟨(R Z747 u16 16),Z1975,Z4736,(R (R (R Z7468 u16 16) u80 80) u108 108)⟩⟩,⟨⟨Z176,Z1230,(R (R u48 (R Z2458 u16 16) 48) u64 64),(R (R Z5065 u39 39) u103 103)⟩,⟨Z385,(R u93 Z1484 93),(R u113 Z2928 113),(R (R Z5558 u63 63) u127 127)⟩,⟨Z548,Z1824,Z3528,(R (R (R Z7190 u16 16) u24 24) u80 80)⟩,⟨(R (R Z933 u81 81) u84 84),(R u109 Z2116 109),(R (R Z4783 u63 63) u127 127),(R (R Z7667 u24 24) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u20 Z1009 20),Z2229,(R (R Z4888 u63 63) u127 127)⟩,⟨Z263,Z1336,(R u113 Z2555 113),(R (R Z5177 u63 63) u127 127)⟩,⟨Z465,(R u32 (R u29 Z1554 29) 32),(R u124 Z3034 124),(R (R (R (R Z5686 u39 39) u63 63) u103 103) u127 127)⟩,⟨Z581,Z1863,Z3644,(R (R Z7417 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z69 65),Z1122,(R u109 Z2313 109),(R (R Z4958 u39 39) u103 103)⟩,⟨Z291,Z1368,Z2626,Z5278⟩,⟨Z498,(R Z1734 u33 33),Z3324,(R (R (R Z6302 u16 16) u24 24) u80 80)⟩,⟨(R u109 (R u93 Z663 93) 109),Z1956,Z3823,(R (R Z7453 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z118 65),Z1180,(R u126 (R u109 Z2361 109) 126),(R (R Z5020 u63 63) u127 127)⟩,⟨(R Z349 u103 103),(R u32 Z1425 32),(R Z2783 u120 120),(R (R Z5480 u63 63) u127 127)⟩,⟨Z519,Z1799,Z3437,(R Z6821 u24 24)⟩,⟨(R Z772 u80 80),(R u56 (R u48 Z2044 48) 56),(R (R Z4743 u39 39) u103 103),(R (R Z7484 u16 16) u80 80)⟩⟩,⟨⟨Z185,(R (R (R Z1253 u84 84) u96 96) u120 120),(R u113 Z2506 113),(R (R Z5101 u63 63) u127 127)⟩,⟨Z392,(R u93 Z1490 93),(R Z2970 u60 60),Z5566⟩,⟨Z556,Z1831,Z3564,(R (R Z7231 u24 24) u108 108)⟩,⟨Z979,Z2150,(R (R Z4818 u39 39) u103 103),(R (R Z7671 u24 24) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u93 Z1076 93),(R Z2238 u108 108),Z4911⟩,⟨Z275,Z1345,(R u49 Z2578 49),(R (R Z5221 u63 63) u127 127)⟩,⟨Z475,(R u29 Z1565 29),(R u128 (R u124 Z3085 124) 128),(R (R Z5762 u39 39) u103 103)⟩,⟨Z594,(R Z1868 u108 108),Z3677,(R (R (R Z7425 u16 16) u24 24) u80 80)⟩⟩,⟨⟨Z88,Z1134,(R u109 Z2318 109),Z4970⟩,⟨Z296,Z1400,(R (R Z2677 u84 84) u120 120),(R (R (R (R Z5291 u39 39) u63 63) u103 103) u127 127)⟩,⟨Z502,Z1749,Z3337,(R Z6736 u24 24)⟩,⟨(R Z695 u16 16),Z1963,Z3854,(R (R Z7457 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z128 65),Z1186,(R u126 (R u109 Z2365 109) 126),(R (R Z5028 u63 63) u127 127)⟩,⟨Z353,(R u124 Z1443 124),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z5498 u63 63) u127 127)⟩,⟨Z539,(R (R Z1813 u97 97) u103 103),Z3455,(R (R Z6937 u16 16) u80 80)⟩,⟨Z883,Z2069,Z4753,(R Z7572 u24 24)⟩⟩,⟨⟨(R Z192 u84 84),(R u93 Z1287 93),(R u113 Z2512 113),(R (R Z5114 u63 63) u127 127)⟩,⟨(R Z403 u80 80),(R u32 (R u29 Z1502 29) 32),(R u126 Z2979 126),Z5610⟩,⟨Z562,Z1836,Z3614,(R Z7335 u24 24)⟩,⟨(R (R Z985 u81 81) u84 84),Z2159,(R (R Z4837 u63 63) u127 127),(R (R Z985 u81 81) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u20 Z993 20),(R Z2186 u108 108),(R (R Z4860 u39 39) u103 103)⟩,⟨(R u65 Z226 65),Z1321,(R u49 Z2530 49),Z5150⟩,⟨(R u65 Z440 65),(R u93 Z1531 93),(R u124 Z2988 124),(R (R (R (R Z5631 u39 39) u63 63) u103 103) u127 127)⟩,⟨Z568,Z1848,Z3620,(R (R (R Z7404 u16 16) u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z62 65),Z1095,(R u48 Z2249 48),Z4924⟩,⟨Z284,Z1354,(R u113 Z2604 113),(R (R Z5239 u39 39) u103 103)⟩,⟨Z488,(R u32 (R (R Z1627 u16 16) u24 24) 32),(R u124 (R Z3102 u108 108) 124),(R (R (R (R Z5795 u39 39) u63 63) u103 103) u127 127)⟩,⟨(R Z615 u108 108),(R (R Z1920 u97 97) u103 103),Z3756,(R (R (R Z7432 u16 16) u24 24) u80 80)⟩⟩,⟨⟨(R u1 Z99 1),Z1145,(R (R u109 Z2328 109) u125 125),Z4981⟩,⟨(R Z323 u39 39),Z1411,Z2734,(R (R Z5435 u39 39) u103 103)⟩,⟨Z507,(R Z1762 u97 97),Z3359,(R (R Z6784 u16 16) u80 80)⟩,⟨(R Z721 u80 80),Z1972,Z3881,(R (R Z7464 u16 16) u80 80)⟩⟩,⟨⟨Z163,Z1198,(R u109 Z2421 109),(R (R Z5046 u63 63) u127 127)⟩,⟨(R (R Z377 u16 16) u24 24),(R u29 Z1474 29),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z5531 u63 63) u127 127)⟩,⟨Z545,Z1819,Z3495,(R (R Z7073 u16 16) u80 80)⟩,⟨(R (R Z930 u81 81) u84 84),(R u45 Z2084 45),Z4769,(R (R Z7660 u24 24) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u20 Z1003 20),Z2197,(R (R Z4876 u39 39) u103 103)⟩,⟨Z247,Z1330,(R u113 Z2551 113),(R (R Z5164 u63 63) u127 127)⟩,⟨(R u65 Z452 65),(R u126 (R u93 Z1535 93) 126),(R u124 Z3028 124),(R (R Z5679 u63 63) u127 127)⟩,⟨Z575,Z1856,Z3637,(R (R Z7412 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1118 u24 24),(R Z2266 u60 60),(R (R Z4936 u63 63) u127 127)⟩,⟨Z288,Z1358,(R u113 Z2614 113),(R (R Z5257 u63 63) u127 127)⟩,⟨Z495,(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),Z3319,(R (R (R (R Z5822 u39 39) u63 63) u103 103) u127 127)⟩,⟨(R u45 (R u29 Z634 29) 45),Z1943,Z3762,(R (R Z7442 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z115 65),Z1167,(R u45 Z2336 45),(R (R Z5001 u63 63) u127 127)⟩,⟨Z334,(R u32 (R u20 Z1418 20) 32),(R u126 Z2777 126),Z5447⟩,⟨Z511,(R (R Z1788 u33 33) u39 39),Z3395,(R (R Z6791 u16 16) u80 80)⟩,⟨(R Z748 u16 16),Z1976,Z4739,(R (R (R Z7472 u16 16) u80 80) u108 108)⟩⟩,⟨⟨Z178,(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R u48 (R Z2459 u16 16) 48) u64 64),(R (R Z5072 u63 63) u127 127)⟩,⟨Z386,(R u93 Z1485 93),(R u113 Z2939 113),(R (R Z5559 u39 39) u103 103)⟩,⟨Z550,Z1825,Z3531,(R (R Z7193 u16 16) u80 80)⟩,⟨(R Z934 u81 81),(R u109 Z2121 109),(R (R Z4805 u39 39) u103 103),(R (R Z7668 u24 24) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1042,Z2232,Z4904⟩,⟨Z267,Z1341,(R u113 Z2556 113),(R (R Z5182 u63 63) u127 127)⟩,⟨Z466,(R u32 (R u29 Z1555 29) 32),(R u124 Z3035 124),(R (R Z5692 u63 63) u127 127)⟩,⟨Z585,(R Z1865 u108 108),Z3645,(R (R Z7421 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z70 65),Z1131,(R u109 Z2314 109),Z4960⟩,⟨Z293,Z1388,Z2628,Z5279⟩,⟨Z499,(R Z1735 u33 33),Z3326,(R (R (R Z6303 u16 16) u24 24) u80 80)⟩,⟨(R u109 (R u93 Z664 93) 109),Z1957,Z3829,(R (R (R Z7454 u16 16) u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z125 65),Z1181,(R u109 Z2362 109),(R (R Z5021 u39 39) u103 103)⟩,⟨(R Z350 u103 103),(R u20 Z1427 20),Z2787,(R (R Z5481 u39 39) u103 103)⟩,⟨Z522,Z1800,Z3451,(R Z6823 u24 24)⟩,⟨(R Z773 u80 80),(R u48 Z2045 48),Z4744,(R (R Z7486 u16 16) u80 80)⟩⟩,⟨⟨(R Z188 u84 84),(R u29 Z1255 29),(R u113 Z2507 113),Z5102⟩,⟨Z395,(R u93 Z1493 93),(R u126 (R u124 Z2973 124) 126),(R (R Z5571 u63 63) u127 127)⟩,⟨Z557,Z1832,Z3566,(R (R Z7298 u16 16) u80 80)⟩,⟨Z980,Z2151,Z4819,(R Z7741 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u93 Z1077 93),(R Z2239 u108 108),Z4912⟩,⟨Z276,Z1347,(R u49 Z2587 49),Z5226⟩,⟨Z476,(R u29 Z1567 29),(R u128 (R u124 Z3089 124) 128),(R (R (R (R Z5767 u39 39) u63 63) u103 103) u127 127)⟩,⟨Z599,(R Z1869 u108 108),Z3679,(R (R (R Z7426 u16 16) u24 24) u80 80)⟩⟩,⟨⟨(R u1 Z89 1),Z1137,(R u109 Z2319 109),(R (R Z4971 u39 39) u103 103)⟩,⟨Z297,Z1407,(R u113 Z2708 113),(R (R Z5297 u63 63) u127 127)⟩,⟨Z503,Z1750,Z3339,(R (R Z6779 u16 16) u80 80)⟩,⟨Z714,Z1966,Z3861,(R (R Z7459 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z129 65),Z1193,Z2382,(R (R Z5029 u39 39) u103 103)⟩,⟨Z354,(R u124 Z1449 124),(R u56 Z2841 56),(R (R Z5513 u39 39) u103 103)⟩,⟨Z541,(R (R Z1814 u97 97) u103 103),Z3456,(R (R Z6938 u16 16) u80 80)⟩,⟨(R u20 Z894 20),(R (R (R Z2077 u103 103) u112 112) u120 120),Z4754,(R Z7635 u24 24)⟩⟩,⟨⟨(R Z193 u84 84),(R u93 Z1292 93),(R u113 Z2515 113),Z5117⟩,⟨(R Z404 u80 80),(R u32 (R u29 Z1503 29) 32),(R u126 (R u124 Z2983 124) 126),Z5611⟩,⟨Z563,Z1837,Z3615,(R (R Z7336 u24 24) u108 108)⟩,⟨(R (R Z986 u81 81) u84 84),Z2182,Z4839,(R (R Z986 u81 81) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u20 Z997 20),Z2187,(R (R Z4868 u39 39) u103 103)⟩,⟨(R u65 Z227 65),Z1322,(R u49 Z2532 49),(R (R Z5156 u63 63) u127 127)⟩,⟨(R u65 Z441 65),(R u93 Z1532 93),(R u126 Z2989 126),(R (R Z5637 u63 63) u127 127)⟩,⟨Z569,Z1850,Z3632,(R (R Z7405 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z63 65),Z1114,(R u48 Z2253 48),Z4925⟩,⟨Z285,Z1355,(R u113 Z2605 113),Z5241⟩,⟨Z489,(R (R u32 (R Z1628 u24 24) 32) u64 64),(R u128 (R u126 Z3195 126) 128),Z5796⟩,⟨(R (R Z616 u80 80) u108 108),Z1936,Z3758,(R (R Z7435 u16 16) u80 80)⟩⟩,⟨⟨(R u1 Z101 1),Z1146,(R u48 (R u45 Z2330 45) 48),(R (R Z4983 u39 39) u103 103)⟩,⟨Z328,Z1412,(R u56 Z2750 56),(R (R Z5442 u63 63) u127 127)⟩,⟨Z508,(R Z1763 u97 97),Z3373,(R (R Z6785 u16 16) u80 80)⟩,⟨Z722,Z1973,Z4733,(R (R Z7465 u16 16) u80 80)⟩⟩,⟨⟨Z172,Z1199,(R (R u48 Z2456 48) u64 64),Z5058⟩,⟨Z380,(R u29 Z1477 29),(R (R u56 (R Z2866 u24 24) 56) u64 64),Z5544⟩,⟨Z546,Z1820,Z3501,(R (R Z7080 u16 16) u80 80)⟩,⟨(R (R Z931 u81 81) u84 84),(R u109 Z2110 109),Z4770,(R Z7661 u24 24)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u20 Z1004 20),Z2198,(R (R Z4877 u39 39) u103 103)⟩,⟨Z261,Z1333,(R u113 Z2552 113),(R (R Z5165 u39 39) u103 103)⟩,⟨Z455,(R u126 (R u93 Z1536 93) 126),(R u124 Z3029 124),(R (R Z5680 u39 39) u103 103)⟩,⟨Z579,Z1857,Z3639,(R (R Z7414 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1119 u24 24),(R u45 Z2297 45),Z4954⟩,⟨Z289,Z1359,(R u113 Z2616 113),(R (R Z5276 u63 63) u127 127)⟩,⟨Z496,(R (R u32 (R (R Z1632 u16 16) u24 24) 32) u64 64),Z3320,(R (R (R (R Z5827 u39 39) u63 63) u103 103) u127 127)⟩,⟨(R u109 (R u93 Z654 93) 109),Z1948,Z3763,(R (R Z7445 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z116 65),Z1175,(R u45 Z2338 45),(R (R Z5013 u39 39) u103 103)⟩,⟨Z340,(R u32 Z1419 32),(R u126 Z2778 126),(R (R Z5453 u63 63) u127 127)⟩,⟨Z512,(R Z1789 u33 33),Z3417,(R Z6806 u24 24)⟩,⟨Z767,Z2030,Z4741,(R (R Z7477 u16 16) u80 80)⟩⟩,⟨⟨Z180,(R (R Z1251 u96 96) u120 120),(R (R u48 (R Z2460 u16 16) 48) u64 64),Z5088⟩,⟨Z389,(R u93 Z1486 93),(R Z2942 u125 125),(R (R Z5560 u39 39) u103 103)⟩,⟨Z551,Z1826,Z3533,(R (R Z7194 u16 16) u80 80)⟩,⟨Z936,(R u109 Z2122 109),Z4806,(R (R Z7669 u24 24) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u29 Z1044 29),(R Z2236 u108 108),Z4906⟩,⟨Z269,Z1343,(R u113 Z2557 113),(R (R Z5214 u39 39) u103 103)⟩,⟨Z471,(R u32 (R u29 Z1556 29) 32),(R Z3051 u127 127),(R (R Z5753 u39 39) u103 103)⟩,⟨(R Z588 u16 16),(R Z1866 u108 108),Z3647,(R (R (R Z7423 u16 16) u24 24) u80 80)⟩⟩,⟨⟨(R u65 Z71 65),Z1132,(R u109 Z2315 109),(R (R Z4965 u63 63) u127 127)⟩,⟨Z294,Z1391,(R u124 Z2662 124),(R (R Z5284 u63 63) u127 127)⟩,⟨Z500,(R Z1736 u33 33),Z3327,(R (R Z6342 u16 16) u80 80)⟩,⟨Z671,Z1960,Z3830,(R (R Z7455 u16 16) u80 80)⟩⟩,⟨⟨(R u65 Z126 65),Z1182,(R u126 (R u109 Z2363 109) 126),Z5022⟩,⟨(R Z351 u103 103),(R u32 (R u20 Z1430 20) 32),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R (R Z5487 u39 39) u63 63) u103 103) u127 127)⟩,⟨Z531,Z1811,Z3452,(R Z6889 u24 24)⟩,⟨(R Z774 u80 80),(R u56 (R u48 Z2047 48) 56),Z4745,(R Z7567 u24 24)⟩⟩,⟨⟨(R Z190 u84 84),(R u93 Z1281 93),(R u113 Z2508 113),(R (R Z5107 u39 39) u103 103)⟩,⟨Z398,(R (R u93 Z1499 93) u125 125),(R u124 Z2976 124),(R (R Z5576 u63 63) u127 127)⟩,⟨Z560,Z1833,Z3591,(R (R Z7299 u16 16) u80 80)⟩,⟨(R (R Z983 u81 81) u84 84),Z2152,(R (R Z4825 u63 63) u127 127),(R (R Z983 u81 81) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u93 Z1082 93),(R Z2240 u108 108),Z4915⟩,⟨Z277,Z1348,(R u49 Z2588 49),(R (R Z5227 u39 39) u103 103)⟩,⟨Z478,(R u93 Z1590 93),(R u128 (R u124 Z3091 124) 128),(R (R Z5773 u63 63) u127 127)⟩,⟨Z605,(R Z1870 u108 108),Z3708,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z90 1),Z1140,(R u109 Z2322 109),Z4972⟩,⟨Z299,Z1408,(R u113 Z2713 113),(R (R Z5302 u63 63) u127 127)⟩,⟨Z504,Z1755,Z3351,(R (R Z6780 u16 16) u80 80)⟩,⟨(R Z718 u80 80),Z1967,Z3866,(R (R (R Z7461 u16 16) u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z130 65),Z1195,(R u48 (R u45 Z2383 45) 48),(R (R Z5030 u39 39) u103 103)⟩,⟨Z357,(R u124 Z1455 124),(R u56 Z2843 56),Z5514⟩,⟨Z542,(R Z1815 u97 97),Z3460,(R (R Z6944 u16 16) u80 80)⟩,⟨(R Z908 u17 17),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R Z4760 u39 39) u103 103),(R Z7637 u24 24)⟩⟩,⟨⟨Z194,(R u93 Z1293 93),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5130 u39 39) u103 103)⟩,⟨(R Z405 u80 80),(R u29 Z1505 29),(R u126 (R u124 Z2984 124) 126),(R (R Z5624 u63 63) u127 127)⟩,⟨Z564,Z1838,Z3617,(R (R Z7398 u16 16) u80 80)⟩,⟨(R Z988 u81 81),(R Z2183 u108 108),(R (R Z4841 u39 39) u103 103),(R Z988 u81 81)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15717 ok15717)
