import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s27721 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244399) (lf 57349) (lf 57349)) (node (lf 90673421238059478307651620) (lf 100066027552796) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012103) (lf 9298122900026426048596) (lf 15638012103) (lf 15638012103)) (node (lf 68726792233005) (lf 9003074034455920082956) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110511187370117) (lf 1144003926019784732) (lf 110511187370117) (lf 110511187370117)) (node (lf 91882494649641645491191848) (lf 1135007169977434152) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 14295916741) (lf 1130533258372415502) (lf 14295916741) (lf 14295916741)) (node (lf 16577896691) (lf 8707691956389057855526) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295474309) (lf 1008918477656555596) (lf 14295474309) (lf 14295474309)) (node (lf 35737953542169) (lf 117659287601196) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 1130531062973005892) (lf 2056413) (lf 2056413)) (node (lf 115457138711704186634747966) (lf 9076843038133824847960) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6510092313) (lf 98966247473176) (lf 6510092313) (lf 6510092313)) (node (lf 17114325167) (lf 8265006136212335362102) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 8707655911099364409352) (lf 7315693605) (lf 7315693605)) (lf 3178801))) (node (node (node (lf 1597579) (lf 3342711) (lf 1597579) (lf 1597579)) (node (lf 8707655931444491223180) (lf 112160655638556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679563) (lf 9298240000213807661152) (lf 1679563) (lf 1679563)) (node (lf 9298226494919463764140) (lf 7969885230639977381902) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5167751181) (lf 327715) (lf 5167751181) (lf 5167751181)) (node (lf 1482805) (lf 1144024264971190312) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 1130538756467507222) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980628) (lf 9076626843361478115376) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 100615582834823) (lf 1080987066810892384) (lf 100615582834823) (lf 100615582834823)) (node (lf 516139) (lf 7822284274044454305838) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 1130537661385048152) (lf 15101305037) (lf 15101305037)) (lf 70926889525345)) (node (node (lf 99517413499013) (lf 116558433779736) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933595545776) (lf 109964048269376) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7986815079) (lf 9445615746041636225032) (lf 7986815079) (lf 7986815079)) (lf 3522875))) (node (node (node (lf 11074117765) (lf 3539327) (lf 11074117765) (lf 11074117765)) (node (lf 97318524510351) (lf 138548935098396) (lf 97318524510351) (lf 97318524510351)) (node (lf 1958091) (lf 1130504670667014152) (lf 1958091) (lf 1958091)) (node (lf 9372026984762366017710) (lf 9076861016248450646038) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11745222795) (lf 1135014320024813612) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 16912449576) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603545) (lf 1130504672680280102) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310192311) (lf 9076861030542101807152) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5972893705) (lf 1144052856904466556) (lf 5972893705) (lf 5972893705)) (node (lf 8389140541) (lf 9298167915131978907694) (lf 8389140541) (lf 8389140541)) (node (lf 15101305049) (lf 1130538762775740532) (lf 15101305049) (lf 15101305049)) (lf 1157564759124213952)) (node (node (lf 31338833174565) (lf 900805692213231644) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 138551351017536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 9076897037348888281096) (lf 16577781959) (lf 16577781959)) (lf 3391821))) (node (node (node (lf 10134560903) (lf 878296495806578716) (lf 10134560903) (lf 10134560903)) (node (lf 26941189365801) (lf 1008901980485435432) (lf 26941189365801) (lf 26941189365801)) (node (lf 16174915785) (lf 1130522263121756172) (lf 16174915785) (lf 16174915785)) (node (lf 16175194349) (lf 8560262117887677497380) (lf 16175194349) (lf 16175194349))) (node (node (lf 1728659) (lf 13087719478) (lf 1728659) (lf 1728659)) (node (lf 135802102669463) (lf 8265006130714777223212) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622493385) (lf 1130534360165761072) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727329366109) (lf 8560181070686570725444) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164998020038606860) (lf 7084324427007554584600) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091037) (lf 8265042163909842763828) (lf 16980091037) (lf 16980091037)) (node (lf 1990887) (lf 8560027915313891016712) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 57728186064937) (lf 7084333436405832597532) (lf 57728186064937) (lf 57728186064937)) (node (lf 14430036103) (lf 9372026963314640552008) (lf 14430036103) (lf 14430036103)) (node (lf 1080992019110461640) (lf 9002803818478277361676) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3195235)))) (node (node (node (node (lf 286739) (lf 3408241) (lf 286739) (lf 286739)) (node (lf 130304007577771) (lf 7527136358968959959068) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 9371954912317672259668) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127639757) (lf 9445840928222028414988) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 900803497552822404) (lf 100066497314856) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 132504104607917) (lf 1008911876090232872) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564368581) (lf 1153059502846640142) (lf 14564368581) (lf 14564368581)) (node (lf 16577880243) (lf 9445777892120896274470) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087519273106) (lf 13691805772) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 106115288719541) (lf 9371954890327439704108) (lf 106115288719541) (lf 106115288719541)) (node (lf 137453719142602) (lf 1130538759554515012) (lf 137453719142602) (lf 137453719142602)) (node (lf 141304358953199) (lf 9076897090125446414440) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 319523) (lf 7527136356769936703512) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 109963377180726) (lf 4362543153) (lf 4362543153)) (node (lf 15906709733) (lf 9445525674049088651272) (lf 15906709733) (lf 15906709733)) (lf 3424565))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 9298113862040845713436) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 9372081019704308629600) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574767) (lf 9076770939857856561166) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 95118293049477) (lf 138546786926627) (lf 95118293049477) (lf 95118293049477)) (node (lf 11363716799950966136882) (lf 1008922871206674472) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119311441649815) (lf 1130500274499485732) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298262528114529304756) (lf 9076680886557006659632) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429642899) (lf 1135030264486920288) (lf 14429642899) (lf 14429642899)) (node (lf 1548467) (lf 9371810776238875213870) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 1130534363923857512) (lf 16980353237) (lf 16980353237)) (lf 141304359002353)) (node (node (lf 1026915284114751620) (lf 8855446045267516456984) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1153027620096901296) (lf 9371864829330008408128) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7449927751) (lf 9445624753240890982408) (lf 7449927751) (lf 7449927751)) (lf 3522881))) (node (node (node (lf 13221798021) (lf 89620398538776) (lf 13221798021) (lf 13221798021)) (node (lf 105015240155279) (lf 810742494416699432) (lf 105015240155279) (lf 105015240155279)) (node (lf 1958031) (lf 1130531058946473992) (lf 1958031) (lf 1958031)) (node (lf 62129856946225) (lf 8560036937906308562980) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1006739465) (lf 864786796906020910) (lf 1006739465) (lf 1006739465)) (node (lf 65424633258023) (lf 7379481350381815316524) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332425) (lf 1130531060959739942) (lf 53332287332425) (lf 53332287332425)) (node (lf 1112522164304265398) (lf 9445831940813982957616) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12416393367) (lf 6715317487938654404632) (lf 12416393367) (lf 12416393367)) (node (lf 4094009373) (lf 139649654702126) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 8707493781512778776584) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 26940786663433) (lf 10469310492) (lf 26940786663433) (lf 26940786663433)) (node (lf 7822338331541218279556) (lf 112163608428616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 7969669056758351577100) (lf 1908841) (lf 1908841)) (lf 3408215))) (node (node (node (lf 11208351879) (lf 864780749122306076) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 819754091852234792) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167571) (lf 1130537656284774412) (lf 5839167571) (lf 5839167571)) (node (lf 16175194289) (lf 9445795905419894161444) (lf 16175194289) (lf 16175194289))) (node (node (lf 12147957907) (lf 1080969474624847936) (lf 12147957907) (lf 12147957907)) (node (lf 9076653869361651925158) (lf 8265042159511796252716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905638552) (lf 1153059505128341552) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 114852675792889672121417788) (lf 9445705851019532632132) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12751913102) (lf 9297933715856727310360) (lf 12751913102) (lf 12751913102)) (node (lf 8523358271) (lf 9298077846437966217268) (lf 8523358271) (lf 8523358271)) (node (lf 1925315) (lf 6789149491433807593480) (lf 1925315) (lf 1925315)) (lf 3260709)) (node (node (lf 3154485291) (lf 8855220867485170778140) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 116561923440716) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957033582792) (lf 9002839847275296391180) (lf 131957033582792) (lf 131957033582792)) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3195253) (lf 1335429) (lf 1335429)) (node (lf 97318390243469) (lf 9298023790048298139676) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906181) (lf 9372081013107238862932) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091565) (lf 7969786151448175050766) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476770955) (lf 109964249595944) (lf 11476770955) (lf 11476770955)) (node (lf 131954281685166) (lf 1144019866924613672) (lf 131954281685166) (lf 131954281685166)) (node (lf 16443416773) (lf 1130504671606538262) (lf 16443416773) (lf 16443416773)) (node (lf 68727329169461) (lf 9445840942515679576102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 963886874261880867) (lf 1237015) (lf 1237015)) (node (lf 864792845495992472) (lf 8264952088618760306734) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321693) (lf 1130533262130511942) (lf 6510321693) (lf 6510321693)) (node (lf 1148555360443678910) (lf 9076897092324469669996) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1368227) (lf 105563317338136) (lf 1368227) (lf 1368227)) (node (lf 106115691389105) (lf 123157516910646) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443613413) (lf 8560117987306438590472) (lf 16443613413) (lf 16443613413)) (lf 3473719))) (node (node (node (lf 2483134469) (lf 3473789) (lf 2483134469) (lf 2483134469)) (node (lf 25841409253391) (lf 9298122869240100470812) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980237) (lf 137997836312584) (lf 13758980237) (lf 13758980237)) (node (lf 132507192090799) (lf 6789194535126662774806) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 774704907278172292) (lf 864785697394393132) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103916265447589) (lf 14362001448) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 1130522264732368932) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260727) (lf 8560262124484747264048) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782145159) (lf 16107724912) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564843) (lf 8265060175009817395246) (lf 1564843) (lf 1564843)) (node (lf 16980353181) (lf 1130534364192292972) (lf 16980353181) (lf 16980353181)) (lf 141304358904001)) (node (node (lf 88859811084653856798556166) (lf 131951596797976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 8855401031261475225664) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 9076770936559321677832) (lf 6912794663) (lf 6912794663)) (lf 3260741))) (node (node (node (lf 2617319431) (lf 900827138058944536) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 954857684640038952) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855441318030) (lf 1130538755527983112) (lf 130855441318030) (lf 130855441318030)) (node (lf 70926084186217) (lf 6789194542823244169252) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3288457225) (lf 1080959579020197934) (lf 3288457225) (lf 3288457225)) (node (lf 93696104730989123407855638) (lf 95669054717996) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691760790363645214744) (lf 1130538757541249062) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1024123) (lf 9002983986652628320312) (lf 1024123) (lf 1024123))) (node (node (lf 119309428007063) (lf 8264843990133075312664) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559213) (lf 7527136372163099492404) (lf 12953559213) (lf 12953559213)) (node (lf 942147) (lf 6789077433839769534472) (lf 942147) (lf 942147)) (lf 3547567)) (node (node (lf 57727112241161) (lf 7527046286976412385308) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 9298113886230101524552) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 9076536751577721241612) (lf 62129453998121) (lf 62129453998121)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 963859940924637212) (lf 13356032135) (lf 13356032135)) (node (lf 7583703087) (lf 12080021544) (lf 7583703087) (lf 7583703087)) (node (lf 14430134419) (lf 1153059502712422412) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347121) (lf 7305703377987562766374) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14295670931) (lf 918844288233209928) (lf 14295670931) (lf 14295670931)) (node (lf 1515577) (lf 7896125292435443646508) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 1130531062167699512) (lf 778333) (lf 778333)) (node (lf 9445872513900345000124) (lf 9445831951809099235396) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12751913102) (lf 7379481339386699038744) (lf 12751913102) (lf 12751913102)) (node (lf 12953575607) (lf 9371954894725486215220) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 8707610875103090622472) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309863)) (node (node (lf 11745452171) (lf 7822230220953321111580) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 8855446073854818779212) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 8560172032700990390284) (lf 15906726059) (lf 15906726059)) (lf 3309929)))) (node (node (node (node (lf 1335431) (lf 3228023) (lf 1335431) (lf 1335431)) (node (lf 103915460010125) (lf 7822338307344378200092) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270217) (lf 9372026971011221946454) (lf 14564270217) (lf 14564270217)) (node (lf 9298240007368016167116) (lf 7969822180245194080270) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 909820592747806859) (lf 131948911853603) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 12282405043) (lf 1008916274136809512) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1130531059885998102) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101521842143284) (lf 8560118009296671146032) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 118207768879251) (lf 14228676692) (lf 118207768879251) (lf 118207768879251)) (node (lf 105565532881048) (lf 8264961095818015064110) (lf 105565532881048) (lf 105565532881048)) (node (lf 8389369933) (lf 1153059506604736582) (lf 8389369933) (lf 8389369933)) (node (lf 70927023841345) (lf 9445840982098098176110) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88255274414894044227608610) (lf 7822338305145354944536) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197728441) (lf 138550679928886) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 7305793433487435923464) (lf 16443547813) (lf 16443547813)) (lf 3277113))) (node (node (node (lf 1122437) (lf 3408255) (lf 1122437) (lf 1122437)) (node (lf 91277957880799342247591950) (lf 9298167905236374257692) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15906480269) (lf 1130485978969063432) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735727) (lf 7305739397988488773654) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 918828892453707908) (lf 1080971124496269356) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16443187381) (lf 1144037459110920232) (lf 16443187381) (lf 16443187381)) (node (lf 1108004270018969750) (lf 1130537657895387172) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140204310421719) (lf 9076770958549554233392) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 5972893719) (lf 16912769148) (lf 5972893719) (lf 5972893719)) (node (lf 2056363) (lf 9371900848231422787630) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 1153059509154873452) (lf 8523604055) (lf 8523604055)) (lf 141304224555201)) (node (node (lf 1035923583015338118) (lf 139648178307096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 9445777875628221857800) (lf 15638257831) (lf 15638257831)) (lf 3227975))) (node (node (node (lf 2617434119) (lf 1134996726496591896) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715651726) (lf 1135001672419213352) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1843401) (lf 1130494775330652172) (lf 1843401) (lf 1843401)) (node (lf 13577380161132323242032) (lf 9002803831672416895012) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 401421) (lf 1144009973803499566) (lf 401421) (lf 401421)) (node (lf 101717107957911) (lf 8855247897879028072492) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441764505) (lf 1130512369932877872) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056435) (lf 9076897063737167347768) (lf 2056435) (lf 2056435))) (node (node (lf 119309428007049) (lf 9371648634557661675544) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685058205) (lf 8855301945472603127860) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 6125057697579801018376) (lf 1990885) (lf 1990885)) (lf 3326217)) (node (node (lf 31338833158153) (lf 8855211860285916020764) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504384708614) (lf 123158724870216) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282128667113555558440) (lf 9076545758776975998988) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473761))) (node (node (node (lf 4899282953) (lf 1080971123422527516) (lf 4899282953) (lf 4899282953)) (node (lf 7583703085) (lf 963870381587218472) (lf 7583703085) (lf 7583703085)) (node (lf 12544308438262711230546) (lf 1130511268139532302) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16175145137) (lf 9002803832771928522790) (lf 16175145137) (lf 16175145137))) (node (node (lf 12147957893) (lf 13423108168) (lf 12147957893) (lf 12147957893)) (node (lf 35737953558569) (lf 8855392013067104190508) (lf 35737953558569) (lf 35737953558569)) (node (lf 778267) (lf 1130538758749208632) (lf 778267) (lf 778267)) (node (lf 70927023792239) (lf 9076843028238220197958) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 794653) (lf 95667712540696) (lf 794653) (lf 794653)) (node (lf 12819292335) (lf 139650057355316) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 7231916385199915925512) (lf 7047258181) (lf 7047258181)) (lf 3440941)) (node (node (lf 26941055082509) (lf 7084369465202851627036) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745161) (lf 131955086458956) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792478765) (lf 8560262104693537964044) (lf 68726792478765) (lf 68726792478765)) (lf 3260781))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 90673421238059478307651596) (lf 9297978754052024352796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512009) (lf 9371909876321398472788) (lf 13490512009) (lf 13490512009)) (node (lf 110016382146554406048989228) (lf 9076861010750892507148) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 83572078723204) (lf 94568939094056) (lf 83572078723204) (lf 83572078723204)) (node (lf 106114751783085) (lf 1144014369366392872) (lf 106114751783085) (lf 106114751783085)) (node (lf 134705007239381) (lf 1130534357884059662) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662547) (lf 9445561719338782097446) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295670941) (lf 1080976071694614604) (lf 14295670941) (lf 14295670941)) (node (lf 31339638497305) (lf 8855446056262632734764) (lf 31339638497305) (lf 31339638497305)) (node (lf 1728715) (lf 1130533261996294212) (lf 1728715) (lf 1728715)) (node (lf 115457138711704186634616894) (lf 9003074076237361938520) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 794689) (lf 7084369463003828371480) (lf 794689) (lf 794689)) (node (lf 2089151) (lf 105565330604086) (lf 2089151) (lf 2089151)) (node (lf 7852564549) (lf 8781442887394336833544) (lf 7852564549) (lf 7852564549)) (lf 3244337))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486540) (lf 7896161312436369653788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 9372026976508780085344) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007367613317292) (lf 8560181040999756775438) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95118293049483) (lf 1335336) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864357) (lf 1008918473160097832) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415315) (lf 1153059503383511062) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980596) (lf 9445561724836340236336) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118207768879239) (lf 1080987068958376032) (lf 118207768879239) (lf 118207768879239)) (node (lf 417835) (lf 8265006131814288850990) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 1130538760896692312) (lf 16980386013) (lf 16980386013)) (lf 70926889525313)) (node (node (lf 125906229502117) (lf 9298113859841822457880) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231151800) (lf 7822338327135587500096) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274567) (lf 7969885227341442498568) (lf 7047274567) (lf 7047274567)) (lf 3350935))) (node (node (node (lf 13221601413) (lf 131954482479139) (lf 13221601413) (lf 13221601413)) (node (lf 105015240155303) (lf 139648446742556) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663119) (lf 1130511267736879112) (lf 1663119) (lf 1663119)) (node (lf 1974385) (lf 6494001601647080685604) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 1144008874291871788) (lf 11745222791) (lf 11745222791)) (node (lf 31339772698647) (lf 17046683688) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 1130511269750145062) (lf 53332287348809) (lf 53332287348809)) (node (lf 1144050111280365782) (lf 9445795912016963928112) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 5973155865) (lf 702645107438092312) (lf 5973155865) (lf 5973155865)) (node (lf 4094074925) (lf 9371954891426951331886) (lf 4094074925) (lf 4094074925)) (node (lf 17248821469) (lf 1153059509691744372) (lf 17248821469) (lf 17248821469)) (lf 9482770506746634698944)) (node (node (lf 22542605918217) (lf 918820090991149084) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 139650862661696) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 9445831918823750402056) (lf 16577781927) (lf 16577781927)) (lf 3457357))) (node (node (node (lf 11208302727) (lf 783715955829489692) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 11677319208) (lf 35737416622125) (lf 35737416622125)) (node (lf 16175079629) (lf 1130531059214909452) (lf 16175079629) (lf 16175079629)) (node (lf 16175194345) (lf 9002983975657512042532) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013723795) (lf 918839888039215168) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 8855301941074556616748) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622493337) (lf 1130537658700693552) (lf 123709622493337) (lf 123709622493337)) (node (lf 68727329366077) (lf 9076689904751377694788) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12684861581) (lf 8264916047727113371672) (lf 12684861581) (lf 12684861581)) (node (lf 1564735) (lf 109963242962996) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 9002749773083725561864) (lf 1892547) (lf 1892547)) (lf 3293473)) (node (node (lf 57727649128457) (lf 7527055294175667142684) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486466154191170060422) (lf 138551887888456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957033582820) (lf 9076590794773249785868) (lf 131957033582820) (lf 131957033582820)) (lf 3228003)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 7822284264148849655836) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270277) (lf 131955623329876) (lf 14564270277) (lf 14564270277)) (node (lf 139104396091621) (lf 7305586271203111387150) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 109961364447366) (lf 107215269134376) (lf 109961364447366) (lf 109961364447366)) (node (lf 105564995961004) (lf 1080969471201902632) (lf 105564995961004) (lf 105564995961004)) (node (lf 16443449557) (lf 1130493676490096662) (lf 16443449557) (lf 16443449557)) (node (lf 16309182643) (lf 9076861025044543668262) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087250788484) (lf 1135019267223158860) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 101717107974297) (lf 131952938975276) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321749) (lf 1153059506470518852) (lf 6510321749) (lf 6510321749)) (node (lf 1153061709118619886) (lf 9445831971600308535400) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 352291) (lf 7896071238244798824472) (lf 352291) (lf 352291)) (node (lf 70922862534705) (lf 8265060179407863906358) (lf 70922862534705) (lf 70922862534705)) (node (lf 16443580645) (lf 7231952413996934955016) (lf 16443580645) (lf 16443580645)) (lf 3359031))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 26941189316623) (lf 9371900838335818137628) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124496039062568972) (lf 138554572243056) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110621361578709332567834670) (lf 9076861011850404134926) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 112710479093893) (lf 138551552344104) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973740197) (lf 1080980466318344232) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 1130504672546062372) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041811574325428) (lf 7969885249331675054128) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12282159239) (lf 1144037463741677664) (lf 12282159239) (lf 12282159239)) (node (lf 1548459) (lf 7822320302841473335342) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 1130537662458789992) (lf 14832803997) (lf 14832803997)) (lf 141304359002337)) (node (node (lf 1026919682161262724) (lf 123155503644696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1597507) (lf 7896161332227578953792) (lf 1597507) (lf 1597507)) (node (lf 7449927719) (lf 8560262102494514708488) (lf 7449927719) (lf 7449927719)) (lf 3547567))) (node (node (node (lf 1105927) (lf 107212584583192) (lf 1105927) (lf 1105927)) (node (lf 131403519221903) (lf 864785690750451752) (lf 131403519221903) (lf 131403519221903)) (node (lf 13624729743) (lf 1130533257969762312) (lf 13624729743) (lf 13624729743)) (node (lf 70926084202601) (lf 9002758795676143108132) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 122893) (lf 900827139535339566) (lf 122893) (lf 122893)) (node (lf 65424633159703) (lf 7822203208151649861676) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287332377) (lf 1130533259983028262) (lf 53332287332377) (lf 53332287332377)) (node (lf 1144050110474928310) (lf 9445840948013237714992) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14563877015) (lf 7379400274593406222360) (lf 14563877015) (lf 14563877015)) (node (lf 8389107757) (lf 7084369478396991160372) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 6789041405042750504968) (lf 942181) (lf 942181)) (lf 3449251)) (node (node (lf 57727649128487) (lf 1134992876326158364) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412634141899923931268) (lf 9371864833728054919240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273269289) (lf 9076473701182937939980) (lf 57731273269289) (lf 57731273269289)) (lf 3424599))) (node (node (node (lf 13355835527) (lf 900827138327379996) (lf 13355835527) (lf 13355835527)) (node (lf 3288719401) (lf 900818886352863272) (lf 3288719401) (lf 3288719401)) (node (lf 14430150867) (lf 1107962482066153484) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 9076897052742051069988) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295441555) (lf 12886237248) (lf 14295441555) (lf 14295441555)) (node (lf 9076653869361651925142) (lf 109962706092076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 977398781112287384) (lf 1130511270958104632) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 114852565098911132447113276) (lf 9076843027138708570180) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1228942) (lf 9371720692151699734552) (lf 1228942) (lf 1228942)) (node (lf 4228309039) (lf 117659824472116) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 7305658325498614562824) (lf 1925283) (lf 1925283)) (lf 3309861)) (node (node (lf 11745468587) (lf 95667980976156) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 9298113888429124780108) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033566408) (lf 9445561705045130936332) (lf 131957033566408) (lf 131957033566408)) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3277173) (lf 1597573) (lf 1597573)) (node (lf 130304007577765) (lf 9371810766343270563868) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502109321) (lf 8855446079352376918102) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057627309) (lf 8707655914397899292686) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13624254603) (lf 112161125400616) (lf 13624254603) (lf 13624254603)) (node (lf 131954281685164) (lf 918844280247222312) (lf 131954281685164) (lf 131954281685164)) (node (lf 9003002018649834406084) (lf 1130511268676403222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936101522781798484) (lf 7231952435987167510576) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 47832447000599) (lf 963886881576763476) (lf 47832447000599) (lf 47832447000599)) (node (lf 105565532897460) (lf 98967723868206) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820749) (lf 1130534361642156102) (lf 6241820749) (lf 6241820749)) (node (lf 2105473) (lf 9445831973799331790956) (lf 2105473) (lf 2105473))) (node (node (lf 1400995) (lf 9298023787849274884120) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 9298167919530025418806) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 8707691939896383438856) (lf 15906676933) (lf 15906676933)) (lf 3506487))) (node (node (node (lf 4630618117) (lf 3506557) (lf 4630618117) (lf 4630618117)) (node (lf 61026049777679) (lf 9371909845535072895004) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 138004279394331) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194343) (lf 7305703369191469744150) (lf 16175194343) (lf 16175194343))) (node (node (lf 918820095354028164) (lf 900827139401121836) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12685090997) (lf 1080987063388209192) (lf 12685090997) (lf 12685090997)) (node (lf 1108004270019068102) (lf 1130531060825522212) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69826975162423) (lf 8707836077074692112432) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 7896026202252887867526) (lf 1135039058432458864) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056383) (lf 8265096203806836424750) (lf 2056383) (lf 2056383)) (node (lf 9298167940976408625308) (lf 1099008059235991579) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304358772929)) (node (node (lf 88859811120682653817520134) (lf 9298239960631389061144) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 117660629778496) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 9445705818034183798792) (lf 16040927463) (lf 16040927463)) (lf 3293509))) (node (node (node (lf 4764803079) (lf 1008913529116033048) (lf 4764803079) (lf 4764803079)) (node (lf 7010555477762724118670) (lf 1008900880973791272) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679561) (lf 1153059502443986952) (lf 1679561) (lf 1679561)) (node (lf 62129722695729) (lf 7305703376888051138596) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 401423) (lf 11678277678) (lf 401423) (lf 401423)) (node (lf 93696104703966975552176150) (lf 7084360466799689891884) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691792317210304249880) (lf 1153059504457252902) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1040507) (lf 9076770962947600744504) (lf 1040507) (lf 1040507))) (node (node (lf 12416393353) (lf 8855139800492854706200) (lf 12416393353) (lf 12416393353)) (node (lf 12953559197) (lf 7822284277342989189172) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 7231799291609604079624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761)) (node (node (lf 31339370061861) (lf 7822194192156302082076) (lf 31339370061861) (lf 31339370061861)) (node (lf 12027736550504451858498) (lf 8855401035659521736776) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13282160193960349040712) (lf 9445471633052583362572) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375457))) (node (node (node (lf 1122313) (lf 1008895937198424092) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 1135006070465789992) (lf 35737416605737) (lf 35737416605737)) (node (lf 8929188018558074372242) (lf 1130485979371716622) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175177905) (lf 7969786164642314584102) (lf 16175177905) (lf 16175177905))) (node (node (lf 10537345157) (lf 954873085252239432) (lf 10537345157) (lf 10537345157)) (node (lf 35737953558581) (lf 8265060173910305767468) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 1130533261190987832) (lf 761931) (lf 761931)) (node (lf 9445872513899808129212) (lf 8560262136579375169606) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 237593) (lf 7822203197156533583896) (lf 237593) (lf 237593)) (node (lf 12953575599) (lf 131953475846196) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 9002758780282980319240) (lf 1876069) (lf 1876069)) (lf 3326247)) (node (node (lf 8633859947400709554314) (lf 8264952078723155656732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745221) (lf 123158993305676) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 7969885229540465754124) (lf 16040943787) (lf 16040943787)) (lf 3342697)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 130303739076749) (lf 7896125283639350624284) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012041) (lf 138552827412566) (lf 15638012041) (lf 15638012041)) (node (lf 9298240007368016167084) (lf 7305793436785970806798) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155085) (lf 131952334995496) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 1080973869248479272) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 1130533258909286422) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 8707691961886615994416) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10268893319) (lf 1080981571400237142) (lf 10268893319) (lf 10268893319)) (node (lf 516157) (lf 100067235512366) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 1130531064315183192) (lf 6241755165) (lf 6241755165)) (node (lf 70927023743073) (lf 9445840985396633059444) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 88255274378863047984037892) (lf 8265060162915189489688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197728433) (lf 139650191573046) (lf 141300197728433) (lf 141300197728433)) (node (lf 15369543845) (lf 7969876220142187741192) (lf 15369543845) (lf 15369543845)) (lf 3359035))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122169870) (lf 9371954881531346681884) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 1130493675550572552) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 7969822184643240591382) (lf 16175194287) (lf 16175194287))) (node (node (lf 1171471) (lf 11544059948) (lf 1171471) (lf 1171471)) (node (lf 16443154597) (lf 16107044904) (lf 16443154597) (lf 16443154597)) (node (lf 1108003719927611542) (lf 1130538757407031332) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310421687) (lf 8707908134668730171440) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 31337759301641) (lf 16913031292) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004373065187498) (lf 117659421818926) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843297) (lf 1130537662861443182) (lf 1843297) (lf 1843297)) (lf 141303419248833)) (node (node (lf 1035927981061849222) (lf 9372080980121890029592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 9298167925027583557696) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577847527) (lf 9003074032256896827400) (lf 16577847527) (lf 16577847527)) (lf 3260743))) (node (node (node (lf 4764917767) (lf 1144003925751349272) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 819750793317302312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1974473) (lf 1130500272888872972) (lf 1974473) (lf 1974473)) (node (lf 13577380161132188991536) (lf 9076590807967389319204) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 401417) (lf 12080930868) (lf 401417) (lf 401417)) (node (lf 105015777091751) (lf 98967589650476) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509769) (lf 1130522265537675312) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056427) (lf 9445831945212029468728) (lf 2056427) (lf 2056427))) (node (node (lf 972878684850667656) (lf 900803493189976088) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980091061) (lf 105565196386356) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 6493992579054663139336) (lf 1876163) (lf 1876163)) (lf 3326231)) (node (node (lf 57728185999397) (lf 94568469331996) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430052551) (lf 9298167929425630068808) (lf 14430052551) (lf 14430052551)) (node (lf 13282160193960348811304) (lf 6789194529629104635916) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3490145))) (node (node (node (lf 40134926082057) (lf 10940022812) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362477609) (lf 1008906378532012072) (lf 4362477609) (lf 4362477609)) (node (lf 134704738771155) (lf 1130512367651176462) (lf 134704738771155) (lf 134704738771155)) (node (lf 17248952497) (lf 9076590809066900946982) (lf 17248952497) (lf 17248952497))) (node (node (lf 14295441541) (lf 13423370312) (lf 14295441541) (lf 14295441541)) (node (lf 35737953558553) (lf 116559775957036) (lf 35737953558553) (lf 35737953558553)) (node (lf 679963) (lf 1153059505665212472) (lf 679963) (lf 679963)) (node (lf 69826975227999) (lf 9445777909713082318918) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 6510092317) (lf 9297942723055982067736) (lf 6510092317) (lf 6510092317)) (node (lf 1564855) (lf 7379562420672666271798) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 7305703361494888349704) (lf 7047258149) (lf 7047258149)) (lf 3457325)) (node (node (lf 59926672416805) (lf 7527091322972686172188) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490512069) (lf 138552156323916) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930637) (lf 9002983962463372509196) (lf 68727060930637) (lf 68727060930637)) (lf 3309933))))) (node (node (node (node (node (lf 286727) (lf 3342703) (lf 286727) (lf 286727)) (node (lf 90673421238059478307602444) (lf 9371765730346996776988) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906183) (lf 8855446078252865290324) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104396091627) (lf 9445795892225754628108) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 900803497552822404) (lf 95668450738216) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 132503030849709) (lf 900825483422728232) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832836821) (lf 1130537656418992142) (lf 14832836821) (lf 14832836821)) (node (lf 16443662515) (lf 8560262118987189125158) (lf 16443662515) (lf 16443662515))) (node (node (lf 810733705035399300) (lf 1080976073842098252) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 35737953443865) (lf 123156845821996) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056403) (lf 1130534361507938372) (lf 2056403) (lf 2056403)) (node (lf 115457138711704186097745982) (lf 9076861052532334362712) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1297089473536032792) (lf 100065759117336) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1581121) (lf 7896107283534492270646) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 9002803816279254106120) (lf 7852564517) (lf 7852564517)) (lf 3375413))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 8707709974640019669132) (lf 8855392004271011168284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 138553498501216) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 9076689875064563744782) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093899) (lf 548904) (lf 112710479093899) (lf 112710479093899)) (node (lf 11363464596172608782372) (lf 1135019264605519912) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 119311441748119) (lf 747687700647411739) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513849524) (lf 7969876242132420296752) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118209782161559) (lf 15033720928) (lf 118209782161559) (lf 118209782161559)) (node (lf 94905178124558540946620442) (lf 8855301942174068244526) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 1153059507812696152) (lf 15101304989) (lf 15101304989)) (lf 70926889394241)) (node (node (lf 810742502000967812) (lf 117657945423896) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1153027620231151792) (lf 8265060184905422045248) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047274535) (lf 8560181037701221892104) (lf 7047274535) (lf 7047274535)) (lf 3375425))) (node (node (node (lf 1351813) (lf 734172511369134104) (lf 1351813) (lf 1351813)) (node (lf 97318524477583) (lf 9372080982320913285148) (lf 97318524477583) (lf 97318524477583)) (node (lf 1958087) (lf 1130512367248523272) (lf 1958087) (lf 1958087)) (node (lf 62129856946281) (lf 6789149506826970382372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171591) (lf 810743601377476654) (lf 1171591) (lf 1171591)) (node (lf 65424767508519) (lf 1144052852273938472) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348761) (lf 1130512369261789222) (lf 53332287348761) (lf 53332287348761)) (node (lf 1144050111280365750) (lf 9445804919216218685488) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 48932092846089) (lf 6346382606463792283672) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074909) (lf 131953073193006) (lf 4094074909) (lf 4094074909)) (node (lf 17248821465) (lf 1153059509825962102) (lf 17248821465) (lf 17248821465)) (lf 1157564758318907584)) (node (node (lf 57727112241189) (lf 1008892084880736284) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747289221) (lf 9372081002112122585152) (lf 117111747289221) (lf 117111747289221)) (node (lf 15503777959) (lf 8707502790911056789516) (lf 15503777959) (lf 15503777959)) (lf 3391829))) (node (node (node (lf 13355786375) (lf 810737553593761820) (lf 13355786375) (lf 13355786375)) (node (lf 3288719405) (lf 1135002771930857512) (lf 3288719405) (lf 3288719405)) (node (lf 16175079625) (lf 1130533258238197772) (lf 16175079625) (lf 16175079625)) (node (lf 17248952559) (lf 9445777891021384646692) (lf 17248952559) (lf 17248952559))) (node (node (lf 14161207443) (lf 1008911880586788928) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 9371810775139363586092) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622395033) (lf 1107982273275625499) (lf 123709622395033) (lf 123709622395033)) (node (lf 114852675792889672658419772) (lf 9445624786226239815748) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 120958896808076) (lf 8855211858086892765208) (lf 120958896808076) (lf 120958896808076)) (node (lf 4362592311) (lf 8855355988668131672116) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 9445471630853560107016) (lf 1892515) (lf 1892515)) (lf 3178789)) (node (node (lf 57728185999369) (lf 7822203199355556839452) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 139651399532616) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 7305739392490930634764) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 130303739125901) (lf 8265006121918684200988) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012101) (lf 138552693194836) (lf 15638012101) (lf 15638012101)) (node (lf 132507057823917) (lf 7969669057857863204878) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 109961364447364) (lf 109955994943523) (lf 109961364447364) (lf 109961364447364)) (node (lf 131953275027628) (lf 12885426216) (lf 131953275027628) (lf 131953275027628)) (node (lf 134705007206597) (lf 1130494776001740822) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 9445795906519405789222) (lf 2007157) (lf 2007157))) (node (node (lf 954862087519223940) (lf 1135019269370642508) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 106115288719513) (lf 138550008840236) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 1130522267014070342) (lf 6510321741) (lf 6510321741)) (node (lf 1153061709118619838) (lf 9076870070726705397868) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 417827) (lf 8265006119719660945432) (lf 417827) (lf 417827)) (node (lf 8657575993) (lf 9371909859828724056118) (lf 8657575993) (lf 8657575993)) (node (lf 15638241477) (lf 7305739390291907379208) (lf 15638241477) (lf 15638241477)) (lf 3408183))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 61026184060967) (lf 8855401011470265925660) (lf 61026184060967) (lf 61026184060967)) (node (lf 12249124504285601153036) (lf 139654083887216) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13503521126143666995246) (lf 6494001593950499291158) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112711552835717) (lf 139646432772131) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416622771) (lf 14227767336) (lf 12416622771) (lf 12416622771)) (node (lf 118211661586583) (lf 1130511269615927332) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 8560181059691454447664) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 16107044899) (lf 14429642887) (lf 14429642887)) (node (lf 2056381) (lf 109962840309806) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 1130538761970434152) (lf 16980353229) (lf 16980353229)) (lf 141304359002305)) (node (node (lf 30239724216359) (lf 9298167903037351002136) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 8265096213702441074752) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 8781623031379431981064) (lf 7986798663) (lf 7986798663)) (lf 3178821))) (node (node (node (lf 1006706695) (lf 783715955561054232) (lf 1006706695) (lf 1006706695)) (node (lf 96218744414351) (lf 900814488306286632) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681615) (lf 1130534357481406472) (lf 16040681615) (lf 16040681615)) (node (lf 62129856913457) (lf 9076545771971115532324) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288457229) (lf 918829992434565166) (lf 3288457229) (lf 3288457229)) (node (lf 93694038668630720082395158) (lf 8264925065921484406828) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48933972287513) (lf 1130534359494672422) (lf 48933972287513) (lf 48933972287513)) (node (lf 9372058511608756486326) (lf 7969885253729721565240) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101715094462601) (lf 7526974227183351070744) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107741) (lf 8264961099116549947444) (lf 8389107741) (lf 8389107741)) (node (lf 827459) (lf 7969633025762309292040) (lf 827459) (lf 827459)) (lf 3482023)) (node (node (lf 31338833174537) (lf 1144000075715117084) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670170696942895236) (lf 8855392028460266979400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454227529) (lf 6493992581253686394892) (lf 62129454227529) (lf 62129454227529)) (lf 3178841))) (node (node (node (lf 11208417415) (lf 918823944650850332) (lf 11208417415) (lf 11208417415)) (node (lf 4362477615) (lf 918833285130780712) (lf 4362477615) (lf 4362477615)) (node (lf 16309199059) (lf 1107962482402443276) (lf 16309199059) (lf 16309199059)) (node (lf 16175177961) (lf 9445840941416167948324) (lf 16175177961) (lf 16175177961))) (node (node (lf 12147990675) (lf 13087801408) (lf 12147990675) (lf 12147990675)) (node (lf 9076626847213796245654) (lf 9371846803936382615596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905540248) (lf 1130512370469748792) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304224719085) (lf 9445777908613570691140) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1556630) (lf 6715398552731947221016) (lf 1556630) (lf 1556630)) (node (lf 8523341879) (lf 8855446060660679245876) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 7969741112153366380552) (lf 1990851) (lf 1990851)) (lf 3162407)) (node (node (lf 11611234443) (lf 9297942725255005323292) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745223) (lf 9371900864724097204300) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 7305793435686459179020) (lf 7449976939) (lf 7449976939)) (lf 3228009)))) (node (node (node (node (lf 1138823) (lf 3162487) (lf 1138823) (lf 1138823)) (node (lf 103915728511117) (lf 7527172387765978988572) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595131529) (lf 123159664394326) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590605) (lf 9076590795872761413646) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 112163272884264) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 954873077803057192) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1130512368188047382) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781667380) (lf 7305739412282139934768) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 84023517546404981246148614) (lf 1008922875703066708) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717040857240) (lf 7084369475098456277038) (lf 101717040857240) (lf 101717040857240)) (node (lf 8389369941) (lf 1130537660177088582) (lf 8389369941) (lf 8389369941)) (node (lf 70927023841393) (lf 9445840980998586548332) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1466531) (lf 9371810764144247308312) (lf 1466531) (lf 1466531)) (node (lf 141300197744817) (lf 9371954895824997842998) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676901) (lf 9002839845076273135624) (lf 15906676901) (lf 15906676901)) (lf 3178809))) (node (node (node (lf 4630814725) (lf 3359103) (lf 4630814725) (lf 4630814725)) (node (lf 91276186993368266130636814) (lf 8855446047466539712540) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906480325) (lf 1130480481410842632) (lf 15906480325) (lf 15906480325)) (node (lf 132507192058031) (lf 7969786155846221561878) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828891447050372) (lf 918828892922937388) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416622757) (lf 15033172008) (lf 12416622757) (lf 12416622757)) (node (lf 972895731106496662) (lf 1130533259848810532) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 69826975031351) (lf 8781623053369664536624) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1253401) (lf 1135039060579942512) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 116559910174766) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1130537662727225452) (lf 6510338135) (lf 6510338135)) (lf 141304224686305)) (node (node (lf 819750800901554310) (lf 9372026936926361485336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663171) (lf 9371909865326282195008) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 8707908112678497615880) (lf 16577798375) (lf 16577798375)) (lf 3162439))) (node (node (node (lf 2617368583) (lf 10939990040) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715651750) (lf 1080958476085461032) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1843405) (lf 1130485979237498892) (lf 1843405) (lf 1843405)) (node (lf 70926084186161) (lf 8560081973902582349860) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 106505) (lf 13087653934) (lf 106505) (lf 106505)) (node (lf 93696104730989123407757334) (lf 7527082324569524437036) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622509781) (lf 1130504673351368752) (lf 123709622509781) (lf 123709622509781)) (node (lf 2072827) (lf 8707908139066776682552) (lf 2072827) (lf 2072827))) (node (node (lf 14563877001) (lf 85772107743256) (lf 14563877001) (lf 14563877001)) (node (lf 16980123837) (lf 7896071253637961613364) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 7305586267904576503816) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 26940786647049) (lf 7895981168451274506268) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027736542807803314182) (lf 117661166649416) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282160193960349040680) (lf 6494001588452941152268) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408225))) (node (node (node (lf 2751668233) (lf 1008913529384468508) (lf 2751668233) (lf 2751668233)) (node (lf 3288703017) (lf 864791188308672552) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 1130494775464869902) (lf 1744981) (lf 1744981)) (node (lf 17248952553) (lf 8560081975002093977638) (lf 17248952553) (lf 17248952553))) (node (node (lf 12147990681) (lf 963880284506996808) (lf 12147990681) (lf 12147990681)) (node (lf 31339772813353) (lf 112161729380396) (lf 31339772813353) (lf 31339772813353)) (node (lf 761883) (lf 1130534360702631992) (lf 761883) (lf 761883)) (node (lf 9335178535360133824700) (lf 9076770970644182138950) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509797401) (lf 8264925054926368129048) (lf 6509797401) (lf 6509797401)) (node (lf 1581247) (lf 9298239976024551850036) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 9445480638052814864392) (lf 7315726437) (lf 7315726437)) (lf 3375405)) (node (node (lf 1417261) (lf 98966515908636) (lf 1417261) (lf 1417261)) (node (lf 48933166948361) (lf 9298167931624653324364) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 8560181039900245147660) (lf 1941613) (lf 1941613)) (lf 3195245)))) (node (node (node (node (lf 1204363) (lf 3277175) (lf 1204363) (lf 1204363)) (node (lf 6936768500368374268044) (lf 8265060165114212745244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128107668906121) (lf 139652339056726) (lf 128107668906121) (lf 128107668906121)) (node (lf 8855504637150434525356) (lf 7969876223440722624526) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3020136461) (lf 131948912074792) (lf 3020136461) (lf 3020136461)) (node (lf 16308936883) (lf 13422362664) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 1130534358420930582) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664461493) (lf 8781478938181588418608) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282175639) (lf 14362001443) (lf 12282175639) (lf 12282175639)) (node (lf 499755) (lf 7379562416274619760686) (lf 499755) (lf 499755)) (node (lf 8389369885) (lf 1130533263338471512) (lf 8389369885) (lf 8389369885)) (lf 70927023743041)) (node (node (lf 88255274414891845003001860) (lf 112160387203096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 141300197695665) (lf 8265042170506912530496) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 8560172030501967134728) (lf 1892455) (lf 1892455)) (lf 3391803))) (node (node (node (lf 13221568645) (lf 3473791) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122137102) (lf 131951865233436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 1130494775062216712) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 9076626829067826954262) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 13087637548) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 1135039055815114792) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1153059504323035172) (lf 1777753) (lf 1777753)) (node (lf 140204310323415) (lf 8781695110963702595632) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 48932092846103) (lf 17046986878) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575925) (lf 8855446057362144362542) (lf 4362575925) (lf 4362575925)) (node (lf 8657838169) (lf 1130538762373087342) (lf 8657838169) (lf 8657838169)) (lf 1157564759124345056)) (node (node (lf 8486322024707295297670) (lf 774704900767809564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 9371954901322555981888) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911047) (lf 9076861008551869251592) (lf 16040911047) (lf 16040911047)) (lf 3293511))) (node (node (node (lf 4765048839) (lf 89620666974236) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 864786790262095912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974497) (lf 1130504670935449612) (lf 1974497) (lf 1974497)) (node (lf 132507192107241) (lf 9445525689442251440164) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237139) (lf 13087703092) (lf 1237139) (lf 1237139)) (node (lf 101717107859607) (lf 9297969755648862617644) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 1130531061630828592) (lf 123709622509721) (lf 123709622509721)) (node (lf 2072701) (lf 9445840952411284226104) (lf 2072701) (lf 2072701))) (node (node (lf 237595) (lf 10200875032) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 9298023803242437673012) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 6789140484234552836104) (lf 1876131) (lf 1876131)) (lf 3375389)) (node (node (lf 57727112224777) (lf 9371720694350722990108) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 131954818023496) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960214593576) (lf 8707655913298387664908) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3514795))) (node (node (node (lf 79791760605869319544422404) (lf 13087506460) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7583703081) (lf 1080963973643681832) (lf 7583703081) (lf 7583703081)) (node (lf 14564368595) (lf 1130522263255973902) (lf 14564368595) (lf 14564368595)) (node (lf 7986913395) (lf 9445525690541763067942) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295670937) (lf 1135017070347386952) (lf 14295670937) (lf 14295670937)) (node (lf 31339772715033) (lf 9371900847131911159852) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810643) (lf 1130512371275055172) (lf 1810643) (lf 1810643)) (node (lf 69826975227967) (lf 9076861042636729712710) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 532505) (lf 9371729699350954491928) (lf 532505) (lf 532505)) (node (lf 17114325175) (lf 7527136373262611120182) (lf 17114325175) (lf 17114325175)) (node (lf 7852630117) (lf 7969786148149640167432) (lf 7852630117) (lf 7852630117)) (lf 3359023)) (node (node (lf 59926672416781) (lf 7822239228152575868956) (lf 59926672416781) (lf 59926672416781)) (node (lf 119310502125765) (lf 139651667968076) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930605) (lf 9076770938758344933388) (lf 68727060930605) (lf 68727060930605)) (lf 3162479))))) (node (node (node (node (node (lf 548871) (lf 3375473) (lf 548871) (lf 548871)) (node (lf 97318390292645) (lf 7379562406379015110684) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502125705) (lf 123159530176596) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057873069) (lf 9445831921022773657612) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 109960357789828) (lf 107214061027368) (lf 109960357789828) (lf 109960357789828)) (node (lf 132504104607919) (lf 954868679756480552) (lf 132504104607919) (lf 132504104607919)) (node (lf 134704738771141) (lf 1130538755930636302) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 8707908129171172032550) (lf 16577880275) (lf 16577880275))) (node (node (lf 954848893111255172) (lf 13691543628) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 11511025036863824265240) (lf 9298167914032467279916) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056395) (lf 1130537660042870852) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 9076861061328427384936) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 303139) (lf 7379562404179991855128) (lf 303139) (lf 303139)) (node (lf 4362575921) (lf 8265042165009354391606) (lf 4362575921) (lf 4362575921)) (node (lf 6778560549) (lf 9076590792574226530312) (lf 6778560549) (lf 6778560549)) (lf 3391797))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488437388) (lf 116558702215196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 139653010145376) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 8560262105793049591822) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552835723) (lf 1597480) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 963886874261880872) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 1130494776941264932) (lf 135804250415303) (lf 135804250415303)) (node (lf 1103514964915290292) (lf 8560172052492199690288) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12282159251) (lf 15033983072) (lf 12282159251) (lf 12282159251)) (node (lf 1564861) (lf 105564793733166) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1130533264412213352) (lf 14832804045) (lf 14832804045)) (lf 70926084087873)) (node (node (lf 1026919682631049378) (lf 9298122867041077215256) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1153027620231119024) (lf 112163071557696) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7986864231) (lf 9076689871766028861448) (lf 7986864231) (lf 7986864231)) (lf 3408193))) (node (node (node (lf 1613957) (lf 878287699444989976) (lf 1613957) (lf 1613957)) (node (lf 131403519221927) (lf 783720896249823272) (lf 131403519221927) (lf 131403519221927)) (node (lf 1630351) (lf 1130522262853320712) (lf 1630351) (lf 1630351)) (node (lf 70926084202605) (lf 7969741127546529169444) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1433743) (lf 819750800632234030) (lf 1433743) (lf 1433743)) (node (lf 65424767508503) (lf 7084333445201925619756) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106505241) (lf 1130522264866586662) (lf 48934106505241) (lf 48934106505241)) (node (lf 1144050111280234678) (lf 9076897059339120836656) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10268893321) (lf 6420169582758764707864) (lf 10268893321) (lf 10268893321)) (node (lf 8389107765) (lf 138550143057966) (lf 8389107765) (lf 8389107765)) (node (lf 140752589652184) (lf 6789032397843495747592) (lf 140752589652184) (lf 140752589652184)) (lf 1157563658807279808)) (node (node (lf 31339370061863) (lf 1080949679992406044) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172896167502018) (lf 7822338331533634011208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870068535266164902) (lf 7305586270103599759372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359063))) (node (node (node (lf 10134610055) (lf 819744752848519196) (lf 10134610055) (lf 10134610055)) (node (lf 62125695688749) (lf 1144009971319816232) (lf 62125695688749) (lf 62125695688749)) (node (lf 131956429390024) (lf 1130534357749841932) (lf 131956429390024) (lf 131956429390024)) (node (lf 141303419363505) (lf 9076861023945032040484) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10537345171) (lf 1008913531800387648) (lf 10537345171) (lf 10537345171)) (node (lf 7010591510958326464662) (lf 7822320301741961707564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008925627905638600) (lf 1130538758212337712) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 114852675792889672658288700) (lf 8560262135479863541828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12819030159) (lf 94568200896536) (lf 12819030159) (lf 12819030159)) (node (lf 4362592303) (lf 112162266251316) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 6494001586253917896712) (lf 1990891) (lf 1990891)) (lf 3195173)) (node (node (lf 1400875) (lf 8264925057125391384604) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 8855392030659290234956) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108541542600) (lf 7969822179145682452492) (lf 128108541542600) (lf 128108541542600)) (lf 3342691)))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 1204357) (lf 1204357)) (node (lf 103915728511141) (lf 105563585773596) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490495625) (lf 139652204838996) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091597) (lf 9076473702282449567758) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9597722763) (lf 109955995164712) (lf 9597722763) (lf 9597722763)) (node (lf 1080969475564880044) (lf 1135012667535654952) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832804037) (lf 1130500273559961622) (lf 14832804037) (lf 14832804037)) (node (lf 68727329415253) (lf 9076897053841562697766) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954862087519273092) (lf 1144026466477916236) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 106115288703129) (lf 139649520484396) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389402717) (lf 1130531063107223622) (lf 8389402717) (lf 8389402717)) (node (lf 1153061709118554302) (lf 9445804952201567518828) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1351843) (lf 8855301930079440338968) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268288241712) (lf 8855446061760190873654) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15638241445) (lf 7969822176946659196936) (lf 15638241445) (lf 15638241445)) (lf 3424567))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060943) (lf 117658213859356) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124504285601103884) (lf 139654889193596) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194347) (lf 7305658333195195957270) (lf 16175194347) (lf 16175194347))) (node (node (lf 112711552966797) (lf 139648916504616) (lf 112711552966797) (lf 112711552966797)) (node (lf 16443154611) (lf 1135023662652096552) (lf 16443154611) (lf 16443154611)) (node (lf 135804116164759) (lf 1130512369127571492) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975260759) (lf 9076689893756261417008) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429905047) (lf 16107462768) (lf 14429905047) (lf 14429905047)) (node (lf 1564851) (lf 7822338317239982850094) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 1153059508886437992) (lf 14832738461) (lf 14832738461)) (lf 141304358904033)) (node (node (lf 88859811120685952419553314) (lf 9371954879332323426328) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 581699) (lf 116561118134336) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 9002983960264349253640) (lf 7986798631) (lf 7986798631)) (lf 3195205))) (node (node (node (lf 1543577607) (lf 878307490654584856) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971407) (lf 918828887084204072) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040648847) (lf 1130537656016338952) (lf 16040648847) (lf 16040648847)) (node (lf 70926084202545) (lf 9445480653445977653284) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 122889) (lf 1008901984982138926) (lf 122889) (lf 122889)) (node (lf 93696104730989123407855654) (lf 8855220876281263800364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287234073) (lf 1130537658029604902) (lf 53332287234073) (lf 53332287234073)) (node (lf 2056315) (lf 9076689898154307928120) (lf 2056315) (lf 2056315))) (node (node (lf 119307280507017) (lf 7822122132363240767512) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559221) (lf 100067638165556) (lf 12953559221) (lf 12953559221)) (node (lf 942183) (lf 6124994647185017716744) (lf 942183) (lf 942183)) (lf 3514795)) (node (node (lf 57728185999399) (lf 6715389547731715719196) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172895966150788) (lf 116561655005256) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731139051561) (lf 6789140486433576091660) (lf 57731139051561) (lf 57731139051561)) (lf 3211609))) (node (node (node (lf 13355901063) (lf 918841536836894748) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446959) (lf 1008905279020367912) (lf 62126769446959) (lf 62126769446959)) (node (lf 16309215443) (lf 1130538755796418572) (lf 16309215443) (lf 16309215443)) (node (lf 17248952557) (lf 6789194543922755797030) (lf 17248952557) (lf 17248952557))) (node (node (lf 14295474323) (lf 1144019869408149568) (lf 14295474323) (lf 14295474323)) (node (lf 9076653869361651826838) (lf 7822338316140471222316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008925627771322520) (lf 1130522266074546232) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 9445872513900345131196) (lf 9076861041537218084932) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1556622) (lf 7084333434206809341976) (lf 1556622) (lf 1556622)) (node (lf 8523341871) (lf 123157382692916) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 8560036922513145774088) (lf 1990819) (lf 1990819)) (lf 3211559)) (node (node (lf 15772000427) (lf 7084360458003596869660) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964745) (lf 117661435084876) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 7969876222341210996748) (lf 16040960235) (lf 16040960235)) (lf 3260777)))) (node (node (node (node (lf 1204359) (lf 3211639) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 109961632350236) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638143177) (lf 131955757547606) (lf 15638143177) (lf 15638143177)) (node (lf 139104127393965) (lf 7305739393590442262542) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624270987) (lf 123151745089571) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 963880277192015912) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 1130522263792844822) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724904574675183108148) (lf 7969822198936891752496) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10268893331) (lf 14228414548) (lf 10268893331) (lf 10268893331)) (node (lf 105565532897432) (lf 7822239238048180518958) (lf 105565532897432) (lf 105565532897432)) (node (lf 6241820701) (lf 1130538759688732742) (lf 6241820701) (lf 6241820701)) (node (lf 70927023841377) (lf 9076897093423981297774) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 29140078370853) (lf 109961363914776) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557171377) (lf 131953610063926) (lf 106115557171377) (lf 106115557171377)) (node (lf 16443547845) (lf 9076626821371245559816) (lf 16443547845) (lf 16443547845)) (lf 3211577))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 91277957943850287122169894) (lf 123155772080156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13758931085) (lf 1130481580922486792) (lf 13758931085) (lf 13758931085)) (node (lf 17114734831) (lf 9076590800270807924758) (lf 17114734831) (lf 17114734831))) (node (node (lf 918828892453707914) (lf 918841537910636588) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702591025317) (lf 1135030259721961512) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270019068054) (lf 1130534359360454692) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13798700558169410289718) (lf 9002983982254581809200) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1677910025) (lf 1144046259834699888) (lf 1677910025) (lf 1677910025)) (node (lf 2056371) (lf 9298113871936450363438) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1130538762238869612) (lf 8523620447) (lf 8523620447)) (lf 141304224686273)) (node (node (lf 1035927981531652258) (lf 138548666662936) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728707) (lf 8855446067257749012544) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 9076842994153359736840) (lf 15638257863) (lf 15638257863)) (lf 3211591))) (node (node (node (lf 4764852231) (lf 13087473688) (lf 4764852231) (lf 4764852231)) (node (lf 8781442908838841073806) (lf 11543085096) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1974477) (lf 1130493675819008012) (lf 1974477) (lf 1974477)) (node (lf 70926084153393) (lf 8707655926492527198244) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 3288440841) (lf 1135002774548742190) (lf 3288440841) (lf 3288440841)) (node (lf 101717107957927) (lf 8264952087519248678956) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441764553) (lf 1130511270421233712) (lf 119311441764553) (lf 119311441764553)) (node (lf 2089211) (lf 9076861034940148318264) (lf 2089211) (lf 2089211))) (node (node (lf 14564139161) (lf 9297861658262689251352) (lf 14564139161) (lf 14564139161)) (node (lf 12685058221) (lf 8265006135112823734324) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 8559964864919107715080) (lf 1925349) (lf 1925349)) (lf 3293449)) (node (node (lf 57727649128485) (lf 8264916049926136627228) (lf 57727649128485) (lf 57727649128485)) (node (lf 98531217821732469624815622) (lf 8855446071655795523656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 8707610877302113878028) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440993))) (node (node (node (lf 4899151881) (lf 1080953531236483100) (lf 4899151881) (lf 4899151881)) (node (lf 4362477613) (lf 900819985864507432) (lf 4362477613) (lf 4362477613)) (node (lf 64327403610181) (lf 1130500273023090702) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419314353) (lf 8707655927592038826022) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295474329) (lf 1080973874818842696) (lf 14295474329) (lf 14295474329)) (node (lf 31339772813337) (lf 8265096202707324796972) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 1130537659237564472) (lf 778315) (lf 778315)) (node (lf 2089087) (lf 9445705852119044259910) (lf 2089087) (lf 2089087))) (node (node (lf 532509) (lf 8855220865286147522584) (lf 532509) (lf 532509)) (node (lf 17114341567) (lf 138550545711156) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 6789194527430081380360) (lf 7852597349) (lf 7852597349)) (lf 3391789)) (node (node (lf 59926403964965) (lf 9371756723147742019612) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 9371954907919625748556) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478797) (lf 9076689873965052117004) (lf 68726792478797) (lf 68726792478797)) (lf 3244397)))) (node (node (node (node (lf 1335435) (lf 3309943) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488486564) (lf 8855355975473992138780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262138234951729288) (lf 131956428636256) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9298240007368015970476) (lf 8560172033800502018062) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5167620109) (lf 131954482479144) (lf 5167620109) (lf 5167620109)) (node (lf 8929043885775664726162) (lf 1135017065582231592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 1130537656955863062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664330421) (lf 9002839867066505691184) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429659287) (lf 14362894422) (lf 14429659287) (lf 14429659287)) (node (lf 516147) (lf 7527136368864564609070) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 1130534362850115672) (lf 15101305045) (lf 15101305045)) (lf 70927023611969)) (node (node (lf 88255274414894044026257412) (lf 9298077831044803428376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194305118384) (lf 8855337980866691924032) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449944167) (lf 9076680864566774104072) (lf 7449944167) (lf 7449944167)) (lf 3440955))) (node (node (node (lf 1155205) (lf 3506559) (lf 1155205) (lf 1155205)) (node (lf 97318524510375) (lf 9298239962830412316700) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663175) (lf 1130500272620437512) (lf 1663175) (lf 1663175)) (node (lf 17114718383) (lf 8560262110191096102934) (lf 17114718383) (lf 17114718383))) (node (node (lf 1171595) (lf 1135001675037114412) (lf 1171595) (lf 1171595)) (node (lf 1499191) (lf 1144046255204073512) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1130500274633703462) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323383) (lf 9445777897618454413360) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3825410057) (lf 17047249022) (lf 3825410057) (lf 3825410057)) (node (lf 4362575917) (lf 123156980039726) (lf 4362575917) (lf 4362575917)) (node (lf 12987084341976450695256) (lf 1153059509289091182) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 1157564759124345024)) (node (node (lf 26940786663461) (lf 864776894657396764) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681079912863791333380) (lf 131954281152576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 9445795890026731372552) (lf 16040911015) (lf 16040911015)) (lf 3342663))) (node (node (node (lf 9597689991) (lf 774708756574732316) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 900815587817930792) (lf 1450033) (lf 1450033)) (node (lf 15101173961) (lf 1130512367516958732) (lf 15101173961) (lf 15101173961)) (node (lf 141303419363565) (lf 8560118002699601379364) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1466515) (lf 900819991971561526) (lf 1466515) (lf 1466515)) (node (lf 135802102669479) (lf 8264961094718503436332) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441666201) (lf 1130533260654116912) (lf 119311441666201) (lf 119311441666201)) (node (lf 70926889558125) (lf 7969885260326791331908) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1286173) (lf 6420241640352802766872) (lf 1286173) (lf 1286173)) (node (lf 16980091053) (lf 9371810779537410097204) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 7969732104954111623176) (lf 1925351) (lf 1925351)) (lf 3391773)) (node (node (lf 31339370061833) (lf 6715398554930970476572) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503909063) (lf 9298239987019668127816) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404873) (lf 8781442889593360089100) (lf 132506789404873) (lf 132506789404873)) (lf 3162467))) (node (node (node (lf 110511187370119) (lf 1134996726765027356) (lf 110511187370119) (lf 110511187370119)) (node (lf 7583834161) (lf 12214255656) (lf 7583834161) (lf 7583834161)) (node (lf 134704470319301) (lf 1130531059349127182) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896979) (lf 8560118003799113007142) (lf 7986896979) (lf 7986896979))) (node (node (lf 12147990661) (lf 1144024269602144328) (lf 12147990661) (lf 12147990661)) (node (lf 35737953542185) (lf 8265105209906579554348) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 1130522266879852612) (lf 1810635) (lf 1810635)) (node (lf 115457138711704186634747998) (lf 9076897071433748742214) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 794649) (lf 8264952076524132401176) (lf 794649) (lf 794649)) (node (lf 1564847) (lf 7822284278442500816950) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 8560081958509419560968) (lf 7315693637) (lf 7315693637)) (lf 3457327)) (node (node (lf 59926403915789) (lf 8264961085922410414108) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270279) (lf 117661971955796) (lf 14564270279) (lf 14564270279)) (node (lf 62129722466349) (lf 8781713105571002810380) (lf 62129722466349) (lf 62129722466349)) (lf 3211631))))))
set_option maxRecDepth 524288 in
private def p27721 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ea40ac8251029418e36f8c2e9fbf062402885af8b5e3f7a830c2df0375417e1d6802f078141760a48f98a0b71be45615059805e40ca82bc1890b6206ca82ac22b0361414e3de9041036141463ac904f8f461efc7ec504d875e16b424b83d6a09705640455049870605b23f9c7f30ee5411e005801b0b2e121c1e650298b4a0b0c8148fcd2079411624582b90215410e36386c90b763ec2820c7d10ee140e63de90390ba540fe2b38640a07b15d42ec44a5894a142281dd0370bb140e63e887f0a06f3efc3f45035845a06c2819c3ad0b0611dc1e04fc78b2e121c7e34f3587623cd23f9c7a30fe61752818c5ad093a0f5a7dcd01b00a61fc43abc07d065f1f443ab42ef829e3ee2176c2ed065e0bba817c58b0bcd40a60c49028a05b04cc0078084a05712a41f14fd3831207340d88fd300f940a62d280590365409e20e808aa04b0f6c2594f6d80e23db231fc3810c7d408e1a0833d067e2b72562d0230e4a1c7c5625023956e1c6455c5021831e01040d246ab93020c145ad46a58d5615643524623803a029479d461f8c46155c30f501f8832151a80ec6d10a320284279860104061dee418880d0ef5406e2d185d8a03307a411d50178902142280ac5ef0c81404e04780b0a0230c9c0b7500f817e009a806c5550aae1902798c23b0da63cc2800c7a30fe51dde8008776a01717643a4c7490fd1066e0c3803103fe066a804c0dd0215401e04780b4a00b060c801c17f13211b2e36b86d50e811b1e36385610d95400641688389e933d2428447ab8f563ffe0bf817d17711eae4c8818313551e8642083250f561e827fec2d11ff720ec3c7c8230f1d3fe60bf8ff782f225527fac21f044e07b40594f7986fe3de27f9c6c50d860b9425a4ff185c212d27f7cfeb1fdb05cc0be8a0e9fd725540bb899092a325447f4c18302f2283a7f3ca3702e626aa7f2c08f01653f8e3db8811904e20427f0c19303da009a7efc2c503653f761b9839e8e931d243da83d49fb700642b84fd98b620f561d783d49faf0ebc02e83d68ed31da4409c80310253f560c885bf0ae13f4e79987528f07206c3c14fd18bae3f3e0d88fcd9e661fa23c0c8250f013f2e3da88250ea53f260f582529f8f0ec4209803d07993f162b886d90d0e14227e1c5b30bc53f061b3838e877f0eb41df4fbf904a1ed27dec2c514ed3eee0c3819a8dcb1b443724fb980c202127dbc6d1068e1b927dac6d90d0614227d9c57907e617623cac3070eda20943ca4f3781ba041a05cc3830e1d02de05b800d01711bce1bd8f368d831b5c360870c89e70d2c30086e8885f1b5c1bb87330e1a16ec1aa85230de617bc087442b885613cc2174f2b8a3217ec7954fb18dae1ccc611c3770e1d283660f8715184d26364c68bbd176e1c545dd498d931a308c38c8c20931b1c743918c2892a328344a88177131928360b9817d14190ea629686f2821f1b5437886f30d0216442b841098212003c08743a7831e00ec2cc82b7035502361d48327074d022e046800b01153ebe030808a9f5b011c1e44fab88e2111c25a4431812610c405a4f839e4e1f4a7abc2831ead001e00380011f053ea6326859f0bb53e9e2bd819a9f4b06447d242438766090a092c125132d3e9616e81ba880319e420085e8891b129c1f1447f88fe12342844fa3832216e40dc4fa18d020b843644f85800e00047c24f9f808e042a3cbc7670f2d3e7637c864b18593e6e41287e89e433c8451080a113b53e6606e81328e231b5c388479990061e627c9c3b11f253e5e1d8818f0092009a7cac46b0a113e4e1e7845307993e4629385088ffb20943fe4f8f887e12b42844f8d8ece1faa7c5c59b00920f2a3d9c7d10f653e2633c82908ecf209c3b34f878d021b22121c4a907fe0f8a11fc243047e0cea7c2c5790bb23d841e04f8389a23d8c1e04f81813e02844ec4f7f888e111412c4f7d8b8606ea0dec19103793dee292876081f7031c12c40ef820203bc01340eb81d603ec0134f79818e05ba31fc6d70c7e1c3a7bbc1910b8a06f27bac35307493dce1aa83a48fef206c3fb4f718daa1bca7b7c8270f5d3db62e281ba8f8f20dc3e347cb905a1dda3a5c74b0f953dae2978f6986a605927b3c7b30fa21daa7b2c52d08793d8e3d788270f9d02be29780ae9ebf14c47af4f618f5e209c3f54f5f86c205927aec5ef0c35202e40586589eb71e24411882e9eb307ac12a4f438b6a17822f5c5550d8917a62f485550bd51d3e3a78832906b16ec362480b906a20dc403474d8e9a202a1a4c3491e853d5e1a8839e9eab0c3c7924f53815605927a8c193032a0cea7a7c1eb04453d3636a835f0c2e1bd279cc3651e711d7e416875e9e973cfc1c74f4981ca05b23c3c82d0f0d3d1e1da83b70a113ca614b82a888d311a424f465b9e52196a7a2c5fd04053d0e28e85fd0dd13d0614c81eb06ae0cea79fc82b0f4d3cf60be817712953cee0b2835902153ce614b82d09e6f04740b64f358b2e0f32799c8250ed91ea6420838f0ea31d443d447df8e921f7c2a94f318e0a20f43bfc80d0efd3cbe11d88070efb20dc3be4f2d81ba009a795c6590dd23ca6404882b905a20aa793c83710693c961a7839e9e47154c3f488250fbd02be057876186ba05923a7c74f0ec13c8604e809f15e93c7e2b3855706c214c407b86f501ea1a9a78ec5670abe05b408f811d0d91) (q (ReplayFast.packedGroup 6 0x116c14850f3883643c602f90ef8072021a876c1db03823c1c7d18e8aa1d700f420a8086a1cf3bbc01e840f010d42ee02f8039010e0f9485d840f1ddd42ee02f90bb1e0e106c04350bba1ce42ec0aa8f04a17742ec77e805f21d3100c04350bba1ce168c85d8fbf1eda051c72050e780be020a872c4031df9438e2238efca17715e485d50e1889e3c3286fc0350782067423a9052a1bb16940e881b0a1b71e3416850458e8e1cf41c98710890b16c402e822d21250946128904488fb121423e4f6d80b63db286cc30d073d433619d820d841a17c486650d78d6e1f8c3f750d59ec21522869c7eb0ba5434681c83d4845f08bc31650cf89220f3a866c09103e5432e7b085d2a193071c3f250c786ea0e92862c37502dd19762d985890cba178a861c229051943062bb85d285b30b6409950bf80b21ed281dc5a307aa15e481d50bd8af2176285dc7e9203542e624483cc845708ac0d850b78b6a179a85ac37502d142ce1bd8168a11f018c04350898b6a423a2eed0891cbe39140e58e508bb7018c82a45498bba15242ed50b18fd2174a79ac4911e6942be33b85e88847108c04c50ad995e1422855c055045616940d850a98af2175a820d04120ad424e8498fd8a14f15dc2ee50a58b260f2a851c0dd2061428639d808ca13f0afc36650938f7e1dcc0d85089a11239540e38e48a113073c0f08e42a0ab091c822c5bf037140d61c1816ea06304cc1bd816ea05b17141f140e59e8e03927f9c5c31fe540a6036909ea03b019c8164fd380a23f4a7dcc3f11f713cae3688f2a9f3716947cd47e18aea1f827e7c5a51f9d3f362d28fcc9f4f16a481a479580a21e522a6c05b0a993d4e0e790289e8b0d2c80e4f1f8db63c7a79cc34b1e8920de1d890a0905b00dc041482382ae411240cc3ed103120763249092901b014482a4803875e40c23f2c05d21111f760c38fa689e71b44279442f885e3ec23edc52f1ea51bae36886ea8333061c0cc419f830e067a0cec187033905860ae8160877b0eb41de47d185e63ce21ebc3af07ad06c60c481b0835f06240d747018da61c02383c6d30e0d1c0e36987028dff1b4c37f43498da20d22373c6d10dcd0f661d783d88dd31b4437447058da61c123d1c7dd0fb51d663d187588f7b1f443de47638fa21d8a3e1c80d0f851e2641187888f3b20b43ce47c1905a1f023c5c8370f151f8e401881c8aa71f942a9479f8fc6154a192c79f06491e763ce8324a0e3015c838502782b2409a82bc05d20ad41b61f7906c833716040cd4fd980ba3f621d4c6d507513eb61d88fac9eaf0dcc7ab4c238dae308a7d2c06d1f49090e037824283e7064c0f9470b8dae1c2a386c6d70e191c3e36b870e837306440dc41b7832206da0d5c18f0355069e0c781a68353063c0d441b5832206d21e4c3b107910f3e1d883ce8de31b5437846ef8daa1bba1f1c3b307c50a7e0ca829e88e70edc23941a5831e069237ac6d50de90f2e1d883ca878f0ec41e342e580da0b92258c5c1096109060c982409f4701a47d146c186fa1b0205cc6d701713dde0388f769f170ec47c54f4d8a5a3d32850c4370795427e0c8812f0369419e013856303710f4e2d183af20760f4a7bec117004d3d8e0a68fae836716940c48f7d0365089e0318191048a06e2110c2210656089a269d0331ec6134a7e8c6450ba53e6e0e58fd08edb168c3b68f9b20353d062c9906686f30de47a050538542042a40bc063102d1dce3d187728fc307843f047b5839e414a3b6c189075e1db43da81b307ae0afc24a81329f9f072c0c48fa9045a3f3a384c5bb0e113f460c4822d0c9a3f4284ec03d08260bba84dc5a30e913f360e785af1efb3f342ec42e583220b947be50998a0612ea84bc19105be170c0db41bb832206ec0dc82d7047d188e2978622902f064440b47c5905a1f1280bc49717a93db61d78f6c81cb3ed428480e508e5123e247901687830eb41e050758aee1762830c1890365414e0c485a520e909062f88240a06b0624838823320a51c2638486c2a003168c1ea40c18182009a7b6c49907ad209e0c49034904b064416f8f6c9043024c284481b8af2167c32685d6903315dc80d48178b864182400c6df18551f9e80087588fc3194c2eb475b82a620922d3c7730aa61e8c3f3440580de101223ec47d0a1112c61d9806f09620f8a08ac5ed0c5a200440d88190d6d00262d385ed0d6e205c41088270f461f843ad8553001204523fac8270fe91e560e682c50f2a16ba84ac81b1001424e0fe857f085241e23cdc8370f360c92848c3770e620e9282ac18903924152847c6810d8542362c485ef0cba1872845c6df17c542261619056a10f0554412c03901091f363da88250f9a1342827c05d209e415a842c1911ed9420e0a38088a10300e4041504fa09e1dca83fc35104390f361d883cc8f031e043b65075858606ca833c3b1008641d22a6c54d0a96152424e9031058e1ef483386b6a0fb08a431642b386320c5c1bd82ad85660ab419d5051a0a201f22d7c1890b5d41ee1168a66a0f317b4301502b8d120cea202c5b7076610148154fa3848a3e8a83bc2d90675410682087bca0eb10ec1e55073827e01f2246c3b30b6a101424650718b520f523d7c8270f5e40ca120c241041202540f9506f82920c52836c053209941ae342833aa0d3209c3f08552a0cf1f4440f50658322) (ReplayFast.packedGroup 6 0x104602284109ddf161c86f4ed7801606aa342c685053d3b060228599057606aa021c04307910ff61fe90b89d17166c02483ce9ccf07cc19d4e2b8be607ca473c8e71c553906017807c8aaf159c2ab86a6806315ec2cf864d222200c2701c59f0bb136f606e82b50215128615b81aa85b701241e6422b9ec20efa0ddc1bb05b6380a10cc43f094214220ddc2191e0e08ac6de81bb07ca0fe41fb8f051dde010c21b8489079106ee4738e2b0376438a473c22b019e36f23acc23321b909361fd8826837700fc1158dbd049a3c341158dbd00a60864783859f03760f52248c4891f5906ee047822b1b7a014c78682191e0e167c0dd87bf0f7a1d643f8849100fa036c09f813702fa05fc0a08ec11dae3904782806701ba208c78885770bae192c78a8545073a239447380268923086478381bb045636f4016802f1cce3bbc2cd8437104e0f3c20584911e0a20647884219845636f410c80db1d8134de2c6840d104d20de0238f34904f010c41b444b889614223dac5ab104d10462c78405856a06aa11fc2a3047d10062c585e087b3161c1df423f8b0a067210cc22b1b7a086406a8e02843308ac6de8219005200b411f8e668433101433c841103763c341158dbd08023a2c2d587b50ea601f41f283d91dfa16dc22385e51c56163c1198e67043206c23dacf0d0b5610440dd8f331f7e06c41198e2b088e3bf41ec83d48803101433c841103763c341158dbd1f4638ac3da807d0ea63efc83884008f6b0f942f447978f2e0c1a208c22b1b7a01440268e8b1f4638aa203c0dd02d9101633c822b1b7a0de40a08f04843308ac6de802d0ee20cbc03e83d904323bf21ecc22b1b7a0f641f580431ddd08661158dbd088e093210ac58d0822179a107c2c314ed06ee1158dbd1a6e083c00582191e0e0b6c70180411cce070c0ea81d91d163b0476b85b903760e5c10a867905250e462c785e686f3105c2f442db845603546de4219845636f40ee80451ccd083e10c820f1c050b5e33c85e8849317140dc420f845636f469b80c91c56083c78381d103ca078c0ee8e8b1dae3b047338069048a06d40dc82d705b615540d581a90562081c19d420f845636f469b83791d823e8c74581c3039a399c76b858f035606a4107820705560cec12483911f110de61158dbd1a6e07240ea8e8b1cce01a41bc43d9845636f41f283eb218108661158dbd0432399c0e18e8b03aa3b040ee8f07045636f47d1824d819e38aa10cc22b1b7a0f6476b82191d1607440e4824c87b308ac6de81df03ca09367608f07047f08448894219845636f469b82191d82078c783858f0b72178c22d85e68433086410881a9204215542ab82ab037608fc00a81b703e60b6c19d421985620862115c24d04563b5c177c15905db1064045422ba2323a2c11585b10b5643ec77e422b85da08aa018c03103f23eea176c24d05da399c2c285871f8d0bb62038f0721763b0488c8e8b038e0bc412682ef05d908ae85d8ec122323a2c0e382f104560bb672082ed058629fa115c4071e0e42ec76091191d16071c126814f080a3bf402e83d91c5608ac3b787670f6a3bbc1778e67006a067401c80dd05420a8c085848b1e210bbe20e803b05dd1ed684e824c87b3101c783824d080a3bf420e90bb1d82446474581c700ba0184126814f21763b040428029007600dc7338e0303f23eec3b28f331f7e415c15f901d092a0f62209c05905864182203d0bb1d82446474581c7049a16942098efd080e432480585d50fd23ccc85587b51c5601642278e411e1a053c254822d035e0afc80e500b849a15e42bb8fc79dde3f1c78847b58b4a42ac0d88e2b045a4382209d1191d16169485d8ec1038e093402e900b1dde3f1c2098f110aee421c3da805f1e6638ac3f485d50c86195c78a854508ce10dc0668e02a0174464745805d0b4a42ec76081c70af20fa4805511d87d2016c81d511b8b3206aa88cc0632231439e01a83e921ce067287ad0f50fd5446612690870832093288bc419010d445620c82ee8113053404451138b1e06a2888c7670fd6175a873c7670fd6406a126c03921ee0932872c03b21ed432632690fa843308640d24415806e021a126c24d08294306777858d106d10568888e2a849b444c70180371c823c1485d8ec100be021c04183e5049a3a2c02c84031dfa12642d883d70f7e1dcc86481531dad093602f91131c0600dc04390e500be094478691131c0600dc04383e5011e390478290bb1a6e016c24c85a907ae1edc3de8f6f0fe24304783841506f216e47778e670372161c01a83bf049a109c05a8fe506ba087a860cf0d00be42ec760864d218242a487350c180be42ec76081e10396075c76b8e8b1cce09441d38f0d1e2219348605113a17603647605111a176034c76043798b72163c83281b903560de40d4510f8b3606aa886c351073e442e1988222a2131e84380440188023bf2883c6790bc944162cd81a8a1d300dc8745103842206a2880cf6d09321f3287fc061029a020a87ec03b03491ed684387b500c2390287dc4451e1943e60318082a17700e485d8e4121ef01840a38082a1eb1d9c0ce50bb822242ec0b5440980ca102404350f3848a06d285dc05f21763b5c01c90ed82a6020a85dd0f12176017c69b90ed1cce00ec8798f07039e3a2c11382450aaa06d40d481ab0532083c103833b06e2))) (q (q (ReplayFast.packedGroup 6 0x444168521b812a07ca90cc27f04ee2c0a155c2ab0675485e3918c1ea42b0e0c38846bb8d7615c2901c52b2405080e3008202a4270dec19d51038082440a32dc5fb0cb645662fd9158a4231a3c83442038142080a317c62f0c6615c2907c357050a068c31ac1eb043d18c631886350ae10a961b782a4a417482490542d587d20b528f8c3f923e1473e33891cea37b16948de51a580a246928d1c3ef2345439e2c390e6a0770fa481d4623801a188a89fc36f227d11a629a84689fa3167c7e8520d8aee46b28e0c053238144be1af912e8063075c018475980a21d6216cc0e305b1438e1b690e2a1d3019487443d9806a0f6279ac05d1e6913de28a84f6a2bf0d548af514d87ea4162855c34b22990ff602383fc9007072c85542af80b6200a06fc2af01bd433e2cb90cea20b0124882477586aa1dd28b8c53122e140b6038902c8c2b1b541b086f50c2a1824284846f0ae1482e05c91fb0de616ec364520986ea45e2903c4e30a8d48160b291890169480e0b2808f01dd438e29c90e2a4030df438651ff86fe031c0b850b38e62308a382cc610a1113e609790b285933c9c382870109f20b243cd51fd8e6e3dca234c4bf08d147ee1c1870ca3f304741bd82e6a3ef18dc05c512b84aa0964047912a9c1b125c70651f58c2e0ea218fc37717410b5601785791f72168c2bc901b005e1fac3f48f6f1f7e0f0426091b085a70b5418f82d28c5717b431551f3805a15ec7dc40df81be1a1286ec05121b947c62bc90cb20b13bbe7b787671ddd433e02390ce9fa315d47e851ef806a161c1e051ed8a4e10847ca51eb80c203740a381328ddb1bb48f4c5450e79479e3579068a3cb114c30c51e388ee2f3a8f0c2c30365477e21a86189ecf161c7b3509380ba424a7b3c0351ecd3e9e02e8fa6a3bb00d42c38fbaa3b7184c0594fdb80363f6a7b3c3bf1ece3eea3abc7570ed5424e2d89092a3b3109c8ebc579077d47561fd91d3886a3e2a8e3c041238d46de2c491b6a3a33dfc12451cf8dda47361ce873ea397114c2f451c38092470a8e4c8130d2d0976223825ca38f165410d81a8a38b106c2f451c384264572250c5990941441e2c79106a3830fac1ea51bf8cf20de28dec57503a2175a28ec51d069a1ba2124c071049146ee3cd87d2a353164c01e840f235146e623b8918a36f19ac2f151b58b72178a8d9c05d1f3546c602983d6a35f0ec41d9841ea35b16842ec51ab8b26102c8d4c4350795469e33685e2a347014c0ec91a2a34b07348d1c14500f94686441809d10b9467e38c8b78a33b0b145344fcb892e3f2a2f2c66d0bc9466e32285d4a33310a41fb83be8ff71fec3d983bea32f01443da5195894e0baa8c9c3b308a1464602e83e91f351f3624b87cd2099463e1db83b3096946360c9819104a5462e2958097011e14241968164a31300fc7af5187825204b4013518583e2096234dc69b0d3a15c28c1c37b025e05b28c0c5350a6e2ed28bfc5610aaa1a9a8bec37b023a05a28bdc11f02d545e608f816ca2ef140c25b5099a13211428bac37507061d128b9c17910d145c61b086f08947128c284514b8a62452a12dc33f04c645c212bc25b0662095a279c50d101613ca8b8c1e9040518e622e873e870318e41c0516f8d4a3b228b6c12302b50e061c0870ea2d70d847af84390751456e1bb873322c91dd6291915a846b1dd43be8234a2d3170c0db4f4583d209947a2516786aa3dc28b2c34f061e0e8a8b1c069036945863c482a6a2bf0ddc39683a2a2bb16540d44f0d8b223c3430e515b8e723dc281fc561207d456628c86e8a2af03848a3c68708e50a96133912884031e6c3ba8200840b0d0c14b82f5032e0a948a38204a2ab16540d350df8a3e437a8a9c5990b2a1bd28a8c373050e0e928a7c1e904ce080a8a6c6010a321baa8a5c3611ee1452628c84f28c17182c218912286470cfc19187a7071e0c8418f82030552451e3c4877886471f2c3c3820306460aa2303c60d0c0e15c28a2c3690e0543661b890d889ef0d1c34886e6885b1f0432c84f7085a20228a1c6291e5542461449090a2630d7c8985141835a39fa89fc6290e090f362c983cc9e973d2c373513d8a4a151a89dcf7b007e028c07380269eb70d1c7ad86e6a263148c89851398b7e06da89bd0690f6d44d631d8254a267070c73a51318e6a4492897cf5f0a62085c7b850fb86a20a0c87d42cf835a0b3a896c4dd0a8d44ae0348026a25318a43e051278efe1e42892c6111ee1202e41987a30a7d1f064058704885b1f0421647a18da61ad414b87a0a2473ed435351218d6a305a7adcf5b0551447e198821ea2330ddc39983a4a223180451f47a18f421c1a87dc373074911ee23d8508a1c71ad438150e1852e1e6a86fc4d50a8d43262cc81a6a18307bc30c50a5808e429285dc37106123c9285cc48b0d49407602281a49c5f163c0d34d6b834e06942aa800b0371355629281649a9f0dc418683a280b338bc02c805d00b6353a02cce2f1ad601646aa4e2f809e01440298e2e9f9701441f785b100fa3f2c1eb500b807606a23cbc23f05461e5a7e3c035047e3d9c8194f8980ce3cb279ac5b10361239e06f829e837706ec22488e69e2b166c205882684a301a41284f118b4a1762786c5670d4d3c1e4d889b70e2a26e2782c4371f593bf62d98efc872b0e5419d42db8b360b6a77ec6630bc1) (ReplayFast.packedGroup 6 0x3de414692e11d850c860f48320900f4c6c1d242c98c521b4c2fe81e90592201c32c531f8246017c0ad531da60e4c6e7bc828ca63344bc983531786ea05b298ac36d0e0d4c4e86491550ddd4c4619e82a8a5c702bc5f952e198264b8a2d3d189018106be0c485a7035d408e58882f316312fc69708b6c95ff0e144c686291d8a3c9c674902318263b0c9888bf10bfa2bfc56b53118da62e4c58381e905912bfe2fe84f715fe2bda987c3410dd146167af9189240a401c8c2530d9afa35fc1f68d7aa61714ac7ca4e43a01e390c0134fc58b823f12984c1e906861e72983c353218d1bae1a386eaa60b07a45825303801a00740854f5da312042a609cf5d0bde304a91acae117762edc4c68bbd16460a3c8064bf597e22fd458385ff18412fc65f885fb24692fc65f88b02a6033d4429787db08423d2491951f586be47d297fc35f06754bf6224870ea5f7112481a52f98b2a186297bc449242943861b590e0a5eb1a2c238829ea5e7184496986eea2c32ee48b08b90854f0a5c153518d86fe031c8c652f1803a003c05952ef8d2214547ad52ed8e7a43ea506ca0d18491c1e29c8706a5d70d1c8ac528fa51e180a974d23b04e22eda973c0370165304e2aa86408227044c11e470186de1c0c38085390c52304a972c35107494b8e6128b3f183e283413886291d8945861798b6e864b458419252e185e62e3a96fc5b70ae14b7639491f6a5370d9c1b78bbc9ffb4a6c58c836d168538ae8f68bb88f432b7c1798ae0849f093c715432186d618a429c87a0847b0db435a8ffd21c508e611e832104714b6e08b829ea21f012488752d9850e0dcc1d052d78b161a8a96ac00f002e020a969c223043e446e020911aa5a3007c00880b2a55b0d6c95683a2a59f2e4434ccc270d6a305234ac373050e47f22a5c6990a961a52930d2c924c202d2966c57b03394b2e22883db08cd041e0058106a593005400580b48d3f0d6c34f85290de94b1e01b908e849740d41bf83a5049602e2962c7e90ffa18b2961cc530ca2312a960cc4f0dbe312a5f8c60117e14afe0f880a5084507de0fb86e4a57b10e430f5219a4322b8413c8bb6a577159c2af86c8a57326343a18ea2a56f09d454452b58326064412a52b38b2a186a383c6b50e0d4ac60958127004d094e8ff863d00da094a14ec6d905392ace9588a5304f22aca958c27504fa2c0a31ec63d04b1485e90b8bb8a55f109491552ad857245c2715c0951c554aae9558c24a4a314c48a592510bde02e2955cc270e322ee2953c6810bd61a8292bc4710a1148ce7a392568a27144c216462382060d6407a87db0c4648ca806c629254e403476252a78bfa18a47618f5d1d89484e14c9212a45f48bc9538b22a55300e408352a58a5a4a92953c26d04ca2b82952c60f0de94a8e38991f685930dbc3be82c8a3db0ddc90e4affa41e47b457f5133a2662ee2950c73707454a7e1b7823b8c5208ea94cc375253142ae1a590ab0ef6080a792c3751e494a762e086c4a5370dac1b78b94a53302ec0b7529786ee493a94ac5c30d894a4e1ba8f54a507076c73a526d823a0a64941926d05d54a466b48d5903b635ba90ec731249d44ce92a8c26858316cc1604e55a43a05b2216c27106de18a42164e43823605aa6adcd5b1caa44cc6bf4d5b9ab607440ee8e42842f14c47af82170de94a3e3fb87ec8c7b18f48328252a4d70aec11052518daa47ec05c85bb24a148869108a8904d62c8a6c4cd891cfa070c72e4d5b9ab607146b34ebd86ea0e8a74ed26b172116fe2df86409b0706dc89c921f0b72360c74e81e51d794a3639b808ca51700540da528981460262943c1df03c6072473f5285a01e05aa941c29905cd4a0613581ad1acd476e8ed821ca4ff05b4033816ea4fb20a493dcf2721c549e60e18ab4a4ef49d462081e1189149d661f8cd503ca3372939ccd5197e073461f52719f86178c160c5b50e2108c61608230a4b300dc0424d75a4b235d2937ccfb1a5e0794629526d8b8601a40dc51098b6a1b1231dc6290bf63cac32c831d100e05bc3be863a84630dac1628231221149ae17e89aaa3f3047493591f8a4a705b4929816ea4d70bac2e181b900d205a2934c1ad05fa35a2933c037043949961bb83a2a4c701b482a5261801e04ca92fc06320c9483e29c913e81f707ac07d460d8c1a483a07dc37f01f51ace088816c8d631ac435990b18fbe42c284bd09722723ddc0da9163213301b484c525d801606d292dd1691eee06d403684b8a4b335940e28db8a42f485c612524da49a2e4a31dc0bb047503ee31d80faa4af403c0b752558e3a307a929c117201d49467a3810ea49f18dc38743a98c1e0ea2926cab7035a2d02925c15102d9492627e85030879491e08f91fe83df1b6c0f7833a85930b2411b4f7d82363df2922c05f010d403e062900e8183030c06052438a563d1a920c06d037148fe2608c06a47b03b407f8026a47709b413f8b3c866b06b417c8e6e86570cd419582bca3270ed48c9523982da3d2409952379242248c2b852358bfa2bca14dc29b004d1aee35f86baa46703b4013523184f609dc529522d84aa48b412c522ba4560592917c26d04ee2b32889c041222548b60349064a45700fc05a522982ca00fc803429d853a0cea913c5590aaa1b22912c7e91f7e41c2911c01d0265488613d826d14c1487e03181b4a43b)) (q (ReplayFast.packedGroup 6 0x366c6098daa946b3aac5b68eb51afa3ac475980530b520f5c3de8f79018a1fc40da91bd1ce5258e1358275159114ce802830907261cdc29d845b09de28d422b844312c614cc05b80c52472336c63080d7188d258e062896302d9397e07f83c89cab1ad45d94c019426027c5d449a7934e268c2628c00934f132c25f89a69c9305e45094e478a2214342858a189c330b1453f499ba50e266c0e581e11ad1266e9438d6f038e3642364c38302da0e0c90a91790de61b244cd4de78aba15ac3104d8f8b2a402a51aca35098a133c5ea4483a20a0aec249447b890611ea343c6870e6203f48024d83945e05dc5d94d67830605e450349c182f2270258ecd6704f609ac58e4d6794be09b45424d5fa42a0e0c258816c8d9315bc2b286c8929f13244a74c218a1e14442858a2891f323e42648916909f164c1e34687a06a14ec427872908ae14cc31b84430dae0e0c90a816d0a123d2434384af08e5304e2bc9190980b01945f5c03b010d0ac601d924485570ac415549f982f227e25ddcbbb17e22fac0e281dd25212fc65dd81e5039e4a425f5cd5d03a239125ddcbbb17d607040ec929097d739fc0e18d909777397c72481cd1ac103a607c80e9201d2ede5db8bbb038a07746b64bbb9abe07447234bb79cc236ac0e18e84972725742678a9c971f28344d284bf134126fe0bc8183137d2ace5598e6f1cea07946b34ab3956635fc0e78d76956707440e68e9894972acc5d9456187c6158423949f393e6292a14dc3591ea20a6c19d4a4b971e09ac1328a4a971f2b1c13a8a5c9607060c5814b6d9d6235f41f88eaa967b0d642b3921b05392c0e5d784c917412b2656484cf12bd0b3e1b582ce95ff143c286850b17d52ace25f8bae94c3283451a45038a06114251cc079250128d64d284c3132d283626284cb17fd27ce13b826d04f6291a4ebc4c5176526b670c8d8f0192379a4d4c0152445213e398884f06b21b5c1c1816d0c6e48547a880ff200a266e08f92530ada158c364498d92de264c7a2898892c703b4099484f870605b481a83590dae3d443798127030603fc807817f109d248e2b6855b0d4d1dde8a78777227d248614b9308922b03dc35349018b321a8a439c0e306750b8e1c186d706c23d4492840e385c6038a403d1fb06a63af41c1816d05c241ba3d4c87302ee2392169c1ad0472449c1694791829a05b23bcc37725c91a2601d8082847708ec2d3d0350a27112405c432393e605dc5ab40e381c60b22168ca3902ee2eea164c689053d08ee61382c90daa0b443c887a90a62452c8c48f5f01ee17d4073809b047647d405183230e3a3de47a38e43119e2404289891486473d7c05180e7231224844918e4284770b243d48f5f0f22452c2fa91710b221a3407a82d1047648642d38f79051e1c7404d85f50de61de47628629159a2c4481183228ef317bc4b145a79ebe026c073868d01ea46241b086d51242248c5818779167a145c1bf85a701be05a419d81f11ef91de65b6833d04b61de43c486f3171e2fc479447a985a205dc51b470786da1ad43838ffb059d1e4611d87aa8d3314a47b84295868a0a5228bc0e70b4e45f2168c23b17710a5628b816084770b241aa87a91a9e201c87d8ffd183e1b541ba920907460e94178825f0476082419d829517221a640b6816f022202ec16887910efe2cfc3148239035a2ad211dc35506ea0e9412f83a305e2353c904916521f61b54377816d02de044408b80bb0d0a0cec0f38b6f1ffa2e4414b869905a21e443bf823b167d258e21c861c900f0b241aa8375100d1ea616487a926323f9a3d4d31d1fcd1c0614683a48c770a3498342c9984a3de4380898d0592307c17887a902ee0da41a0827f071e1e9c4159159146e18ec9718341131a0bc41b4838f0f4e20ac3d2828f0de603cc07a81a515fe39745668b11032e298231dc70112c602bc4cd42c99ef20b2438089a90c7626345a08629177609fc3798b93156e49341488d8305f23a0a3d4c70117710b267bc82c913521c043d489ad02ee09fc1a082912572275c05792e105f2450a4ebc9ff05f227124d6c701131a1ea459192e9135218a45c08b2305222a240d68d831cf91ea6379863a85933de416447a18f52438a164c701243218ec4d4898d246a0a3c0bb834125721bcc16487a11d86304c07a8ec50c52408a3d0c5fd0f422aca164c9d713fe0b244f3463b8e0218ec5dd817d135918ee38089a90c7628341388f7914692836380895112c602bc4cd898d1ef217ec28c8a351ffa18a4506463b93521c044a88963015e266c4c6837b1ef228d4974863a946b2c8c0be89748c774a6c31d499b974a05f44cd49639ef21c0490c898d246a0a3c0be8963201a25d24d4c701176e05dc0be8a35135239545c78f7901ee30146108bb7131a48ec59e8e9101ea2db2748c34105e613dc79f8fc09cab1c045db817d0de626a2380c701184928362168f2b0cb2032c18e8f2e8e03307c98d8a0d21f60d441ba83a504be4c8c38080af1ffa2cfc1ba871526411c061ba871505e23f9c18792090d8e1c045a68a6f16221a640d686291d2244e478c4701967e3ff438a8b910d320a5c380883b0f1e3952991c375061a3f9c0578b3f0e2a0dbc990c63b17e54c6e50683511d79450e38a8a6122862a8a970c7151632450c5c54ab381ea2b5a506cc1f184a2c142fe8a0d1566) (ReplayFast.packedGroup 6 0x1a8290cccc3198a4754665520780a23f32109c6db0daa084a8facd0d19fe347c2de906ea3e71b6c36a86430c8a312c109c213256547862228c4c9c830fdc72051a380a20ecc36d86d90dae063c83785710ae616648d191f323c21b3425391f4a3c3478465051f58db21b5c28286c5096d47ce8d186d90dae32646968d011a5604ec366802f00fa129c3aa8d1b1ede45328d1c6d90dae468c6968d010d9a0fd42538d1aa3471b6436b83f907ee342467f84a70d99466e1f883f719f946462ba919aa29f346c1f88c46a2570b1489551439a160fac629512b8daa1b5c5c18b990e322e6a893cc511a2e0fac684511b987a33141f58cc2a227444c6238d0d07d633fa889d11318860fbc67e511387ce0fd462251098db21b5c88450a789161a821fec59b07f9425e84b83e907da33fa84bcd0d07e633f2841c147201141be36d86d9031e0ec42cd8570835f08b42f681aea0471b6c19c83330dae408c6608ceb0b4a206c8548cf50c8616f47bf8640a0470ecc36d86d9031e408c2b8859d0b7a42f47d48d04a0cf34c440d8d02a04716542cc90230b4a332c6678653214d408e3f090751a6940362d185a51989402e8d48d1c9ffb3ff463d8c752366320a7fecfbf1e66200c666907119893f9e6878d0107d631227eec5790aee341a5f5c06317d53f5e23b85830d2d3e4624b85ad0d6d3cfe15a90209e530d4414483a49e4b10847c84f19805e15fc1e04ef7883210523e7c041042206a42aa92408a9f0adc88d44d1a20212642a784d10d2e20443e74ee980c200e48414db39b6636a477283f51ded36ce78c8db307d63ba278cc3e707de36823c0c05d045a1ed43c082809de7070473e4ee78422441276fc211222520762d88fd68ff710a401987fb10391da63b4819c9daf00d40cf4be795f218045f34ec59d7a02341a8828c9d6b491422844d388ee134a083c017020d29662ff8a589d670d543774113852e044a742c3550e720e92741c35121b139ce1bf903502da045c0604e5f86aa1cdc1d44da385e60e3a0dbc1b7036a155476b421786be085a6b6c71f24a91bb633786ec982707748f94b93805a468a58ec3531d79270628f92068edb01743b646158a621852489d2b5225523d625489c091e7244c47a84bf11e5244e26184c912252c0e0c89066947306b473d49c180de0f8a4a7c5c50ae10aee29882bb1d69252e17284b284af199412b4687a44a3f42299cfd106af40dc8e042578a66252c343853b08b6095c86289c11ce5095e299894b0d0e14ec12b894f1d89095e29990c508b614cc22b894b0d0e14ec3a0861104ae3eb41ab8451084a19ec33a80fb160603d47428a3904412c0e5c98e83163a29866d689be86af19ec299867508b6095c1ab8f791d6629821abc94b0a761a1c3a0861106ae2cf429991930a623ad493580a302d601bc91e4257929614ec34387410c2214cc1ab825708a213fc33d8eb5056e087c198816e937f366c6d18daa84af252c29d86870e82184422d853308ae464c1ab867b0cea397c7bc8eb302de0cc410f8e8b137e2c0c12b8c131b56072c6b64e5f8c220d5c59e853101ea3ad415b926b043e028c0548331062e4ac40b4494b8a66397c4a586870a763b1686287409cbf19ec72f4eb586b61bd2759cf7709f240b2742c35b09fe0aec37a4e5f9cbe3c9433a845b08ae397c299853b1ce63eb47bc89f316063a0a5c9cb93171e266c27c925a9d073ac474b8d7d1d4a07941fb8a9c9cbf14cc86285331cbd39ce277917b09cd397e802814902d5095e12b8eb51afa3a947588e111ce60fdc11981d114bd2db600e800f01692cf60c78e82959314c437a45338cca14ca47cc8f924e925261a78fdc8a672524299834f06ea181633d839e8a6714cc08180c712921a1c29d87410d960d6c34f894f0c0a19ac338921b2426458c530c99b137d28e601f80b2929314cc343853b12920c3c3a0894b8cde1a7a4a4c533018e1a1c29d845b0cf619bc34f87410612458c081817f02f2250c4a489471472252a4e0c741129f184434f48f9a4ee077c0f18cf0911749d459e4887911609b4443453388ae3a14299828908b61a1c33a844721760d5c29d80c7017e0dd41cf8f5502da13bc8b189c111f229844a78ab3876e15b42b186c50965270629d84ef156627044a14ab38a7613bc72f82b5176e05fc4ad8ac916d9253e8c380ff129d266e4cd8ab29d0b115c33d853b0d0e1d0480280f50a6618441ab845b017e3a1427391790662088c10f804101653a16063845b200a1bcc8b180f50cea111c4df8b03138136b66d68ee707d63bca741c193043d39866d68d9b1b470fa46d14dad87e20fdc76f4ba38a1a142c5d14b3d99b230fc66e8b3d19ad359e2ca8620967b014c81d45338a66116c33d929301ea359c4df80c70de6458c0c1817900f227e494089e08a6719ec299494f82fe05e44a7894a8a6714cc3438b3d0a763c943a04b3d8e6e401251ac5311ebe023c90249638b16163c15e45338a660e74063828a8a67116c3438643200a0e4c29984570cde19d422389631ff127064e08bb705b62b224a1c17f02f2250a4e0cb6d1afa3ac473981d11381258e29d84ef061236b424a834f1cbe28d45c98f79017e2cf491584fd0a0212cc362855f24360aac4b18d5a946b2b2451a4dad818e425a564c0db1591304e0e481e31d092b266b68dad1b46)))) (q (q (q (ReplayFast.packedGroup 6 0x17943fb8055222629d48a1858f1dfa42dc893832d06660de43da867907423c5263cc6d50dae418a3fcc3e507221fda2f2c48707ca172c7c580550fee163c88990b7224e1b6c36c86d50dae063c77e8a751a26346437c87f90b7215c481785e51282345436f8d108ff3121c1f285cb1f1601543fb858f222642dc8938c451dfa344c53a8d190df2446c8df8d1306720ccc36b825519b2072483d45cb8fee0f942e585e91a6e1fe22e5c7f7090e015463c85cb1dbd29d62a28a749c9319d439f45cb8fee121c02a91130b96118c1bc45cb890e1fdc02a911314ea450c199832d18f20e941f2858f1dfa42dc89385cb1c9202bc07a901c9c930ccc36b924b1e2a313461f8c410df20e2c7248bbc9e2b1b5c1f58d0519ae33ac37c838b03be2a4276fcc4501b6336263cc5070a02084c76f843c94eb1b5436b86750e791fe628385010ff24414336843c8ff30ce419686130cf2088a3fbc7f7090e01547f38c491a1e0fbc8a78f1524b51fde02a84870fea0f9416d87f7188a0fb42448c468fef0fc41fc84891a191fd68cd8c4507d2310a3f9c2b5221d180e36a86d70e79173633783a48b970cb41998501031e254405781650fb6029480e81a901da156c93f80268aa3055404544a180be01840b84487890e017c030931a890f00ec1f2808680ab0f9402a8c050aa104567608d2a80ab045497480551a020ecc0c785010db6141c2cd8fc51a5a253c664910f05420ad467880770f29045602a83e507f2121c1fe85d103c6172c0f281d1094233fc66b8ceb1986084c94387b5049242148168d031a12341c1148247057e125433e81151a0912861d983d10db6141c280818f009244142cd910f20de3e2c16d81f5129e3f1415085bd084e11d490c8cc119a233342509079199e1fe4253c67d23910ff61e8818f094e44142cd906f1f1607d44a7859d0b7a109c2e6860307fa347a301d06f0b7a16741d9818f0a021b6c283859b1f8a253c1e886d50c0617548c886430c9a192c95a91c3234a347469c8cf30a8a4112301cf8b084e44140fa87eb0fd21fd479987590fe617b432286028fe7475497045cda43233342f68645251e4642253ccff0b9a341c3fb8cc3210a40b415f8445092a129c6828d090b3e1fcc33e90d68fef16942228d050fe61fa47998759088e31e23f9c5d5232219343cfcd030b9f084c66b45cd87660f4436d85070666140419b818f0b321ed44a78fc524720ba46758e191985121e02a83b307a20f9436d8507065a0ccc28086d7066e063c2b985cf0aea253c7e29219090e33fc7ee92391a061ed4376821305d233ac68583a119ae0b141c58a74890f0ccc19b910f05b649d415b848705d233bc70c8d228aa3015497483e51892310c8828f8b0aa2173c2ba85cd1896184c55d45518f3e154402a8c4320de16f4626818f0b36253c61e83e505b611d42ce910f054244149748c4906720cb48ea88270fe6088c3fc87f523e6204c3f585d5039e1a5c62082b7189d1e7e0c780551886166c4a78c3d031241bc2de8c4d0766140436d85071f8a31442ce83e523aa1fcc62587f70bda1e7c33e88059d82313a3f9d06f0b7a31347c58427220a07d42cd92e918920ce419691d5104e088c62591f320f101560c786d90db60ecc99085710b7a167428085071f8a253c97283f70af20eb41f28c05187a31446268447186e08cc02a8805187e19340e587f3100520160c491f30426312c2f6862d0ffe201483487730cfa06c462781cf0f6a3102991c67b18a54c8697283f307ee0f9498ecc05188e155422388f526370ccc0b852e5a5d20f949728c0518914ba60c7858f24a14b9622380cf18fd4b8e223833302dd4656842919520591f9e027813b1c81152666a8c8f009e04ec2a487e71c814b862238c808f5f338c121854919b61ebc3f552df8c8a1114670494f8db61b641d9894ea567313c24991e284371b6c36a92b30c32086c2138c35257300cc8eb40038bee000c83451df89120b6a81ec39f0d953ea636d86d5207a152432192b51f52477c69852b58db61b548ef8cde8e93014c3a4529d89564a6e36c86d70b861b0a6dec0451b794a1e36c86d7250d435686a914ca5231b6436b929ca50f170425386c2a50315e41fb905ea4ef33f42228d04a4eb15d42bb8d3523aa34527ccc5a500a2335c2bc85d90af21fac3f88f6f065e417c7208475026a011415a810b01ba04dc64747b58db21b543da490180ce3e623dac2b712010936664805119ba34a43da877101ae318c3de859b049a3f64687526b9892036c66e4f979f4e31fc03380dd1f2e023c92dc0d518c5495636c86d70d861b1424a82bf2083410440e52518db61b641d992dea49b01041089006a1370fc4029909aa48304fc720523b81ba052c09952398db6141c2808d0919fa1db61d98fc4805700ac1f88fb9026a05143b680c900ce31f28fac0670ed9084e3398212a34b41bc1dc8643042646946628d1100a215d43228d130b76345c7e683e507f20b6c24491f4a34b41bc2cd83b10db6141c280818f1f8a16f48d28d3d0c8a06ea8d2d06f0b7a0ee48d28d31199a15d40288fcd07f20ff48fa51a58b360ee432292191fbe09343b88c65065e00ac8d283fd1a3946961fc91a4a46b0fc4028909aa35719a432048198b4a15dc40c85d719de19148d58cf2a33300ac2ba9198a44b10a41df5223890e) (ReplayFast.packedGroup 6 0xabc80d8ca30c96222c9318cd29117073c0e88cfb0f7f43fc629464b8db61b64009803b1faa314c0e88cd2872300a401981a9042231c2115d1c7042631c467480cd08923222002c3910456001432686450c9633a41098d38800b00142aa839104561efc1bc80550dae30b45ee8abb0df210649378405808a10123dfc6d71f3a3492115c3910d5a18941bc83d1000a171c2aa85ad00aa14143718cff096615e411587bf1a3a19142e987e91f7e0abc64b806d05ba41723dfc6db0daa1b5c30c864f88aa1cf2115c3910dc633fc2bc80050aaa16b402a86db0a0e140436a850519de193c8e382130c321c1466d84270066078411590bc8c9f1b8c1c88cff0af216b41d780551a3a19142f68fd10fd23b04690867d125a1f7a323ccf303ca312a1c8c3791a361b8c02a86d71a5e1be41c88d27238e084c6318cdd0c9e2f8420c80d718910e4637c86470f7d00161c88005031e1b6436d8571002606ac7ed837907a231bc63c8c0b056a445c62582131115302e63c82b5181531e6322893098170f441bc80731116084c6058cf303ca227a445c8f9113e19344454c6f802606a488b8c4918de349c8e3821318c6035c66e4c6f926219263248cdd0422496a002c39106f216540028c0b0c8a191c3718d2e98170de4693864b17a71b8c69c45518832154248dc1e5005e04fc7dc400586f20e442ca855b0ae616b402a832d0a02063c0028d271a06174c3f587e91ede3efc157907119363204022814b01ba019c013808f18ca00cc1e0847502ca3cda002c5ed06f20e442cc85730b5a0ebc02a80050dc61b5436b8bdd125a30ac61684d70df2302c6978d430d1e42c2371c6d50dae47a2002c5990ae60e441bc80550daa1b5c00287bf0df247a469746e18dc21b8c8dd853e8f7f1b5c61640058bda16b41d786d70ba61fa47df87fd055e41c400287df0cfa327c64280670f7e1abc5f0862b157e10641148c4f0372210e0e88cce8f7f2f4c8d88419189d00162d685d30fd23efc0029000872316b4356837907a20ebc02a85051a3633fc2598579072216542cc8d1d1a4219142f6867d0ba61fac4969068872315e402a86db0a0e1b6428086d50dae14140c78571072234748e382130c321c1466d8427006619343b9d0cb077d0e4632285ed108624dc48d86af21610de61c8841706f2163c1e886db0db20ccc36b83370a0a063c3b987bf0d5a12cc760888718de104467781df15862ac445386b50ae229fc2dc82e898df0e4420b87730f7e0de4760888707a2141435684b3092e41b43db8f6f18de31e48a6841119d531e61bc87bf07a20e4420b85050d5a12cc3b98ec1110e125c637841119ed31be0ef8ab0910f1414280849307a21ab42598cd719b6179467147bf8ee60e4420b83790b1e01542808505031e3b0424988870f7e31e467381bb238e035c6374c798db61b642da85710bc619b468e91b91a69221e1e886d90dae141466b8d090b6a3fcc63c8cc28f7f0e4420b85050a02163c76084930ee60de41e880550db60ce436c832d06661b5c0c787bf0b6a1b143618ff30ae2178c8c786630cea0b8412a83a1110e46e46678ce318f3072492a488799b6331c0e488868f7f0e4420b85050a02163c760849306f2063c6738d231a8211dc63c85b30f7e19248174c798db61b6448c85708f7f177c2dc8aab039233423b9c391082e0de42c785010a0a084c33c8fc30bc646d42da902f1d82124c831877318f21efc6848d411a4611dc6054c798afe15f468347bf8bda0f4428285b5096616741d786d50dae41e46638d21031231e433e8d2520d21efc39f5079892e305a831c5050a02124c1e884b31a6a340c68e85e503751dce1c884170b1e3b041bc86791f86178c2da902f0b3a46d41d785ed0ee6341c67f8cc31a1215f40c4906d0cfa44da3b9c6470bda163c33c85e30b6a16748da83af0daa1b5c2bf87731a42348c6928cc70cfa1cfc0c490690f7f0e743b78fdf19dd1dce2c786790bc616d42ce91b520b23504667906d08221efc67b87731fbf07347ef5059a29a1eb4822cfbf238140be02a8d051a3e34f4017906d0f6e3dbc8198ec11a753c567608d349dbf10a438243d59a16349482c8d4287230de41ea82d707211fe637c81ba87230e442f447f795422a6c3148a5e8723015454e86750cda01cc1c885b90b6a1fdc3fc8cdf24e6339c63c87b519c51fe62da85b90392077c6658cd1198231e43da8cce8fef334c0e48ce887ab0de42c78efd1a0a00bc029805501b633841098679220e34c42ce857f1ef20f5414687b704223dbc9128c6686f3163c1bc8f150cda472a1bcc3790b1e0f44283841b1dfa0ac422843798b1e0f44280850518860de47608c4f0bd2178c20b85b50926311c2598c510bcb11dc2e5c49717fd121e37c8c4c86f3163c36d86d9031e19e43318675189a0de462885b50ae23b0433a8c530daa4b0449d437998a61be42088c53187e0cb419986d718820e841c58bc280ab0cb4199833707ca015424387f70b1e172c7c59113216e449c2f28efd14ea1fe48a185b922363b7c6268f15189631e462783790f6a19e41748c41074244aa78ac6db0daa19b430c4c798df231e276fc48707ca172c7c585e50fee01548898a752286163c77e90b7224e1b6c36a83eb1a0a1be476f8d07205e186478a502f8cda3c5663c8d029dbf121c1f285cb1f16)) (q (ReplayFast.packedGroup 6 0x71c66d83bf042619a47b78d1d1a3e1fac7e8455387a21ab428284b30b5a1b5c8548aa1152e1fa435a8f3320ae29dc16e8cc6838f141c280850503a2078c6638cdb1f4a084c2aa818b9a3a440c76f4057800a190c2d6837907a201540c580571a3633bc2bc81c70ba6331c3f48fbf055e325c0368553153a07945f58c468aa7107c0a38688890f3b046904057800a116c02b43578b7e2a4202bc37906ae00140c584870dc233746788055065a0ccc02b86651a5e0e8423cc38b1509015e1ab8379000a062c24388050722312437080551a52337437e866f1a4e15fc3dc86fb0bda15143898c330d9e1b5436b845b111a015c2d683af0d5e154c3de91c080af2a7c54c850f0a7e1f543e2888d0bda15fc2d683af23621edc7b7906900ae417c33f8478900b33c435683d106660cdc2828c9909760bac3e7c49d058e29e23dcc6d71542106406d8c488dfb3374678832d06661b5c69783a107161be454846e18dae19ec3348d2f20b634a2243c64306f218ac33d8669090e34a2315c3330ee623e2243c3791a5e33c42d686f90c560e4462488f9039a121c664462b99e21ab41e883330dae0cdc2828c9909760bac24e82c71719121e1bc82131a4e15fc017805523821edc3dc8f6f212a0efc315842904521f3c63143578316001432185ad06f201542bc8357090e1b842e987eb0fd23dbc7df87fd055e32441c88c4111f200bc0e882130cd2475c6608cf319ea10a43158c5d04521f3a370c6430b5a0de402a8507065a0ccc28086d7038e07940f085d30fd23efc3fe82af0fc223e461c8c3d0f3e084c33d866918a6313431582290f9e10f40b28c3507460e3460044878dc207943f088f90cf619a42438c528dc315e432185ad00aa1b8467d86f90ba633d43f486691f7e23e4157839119211b862bc80550cf6199466a88f919ea46cc20c8beb19810d5e32185ad00aa42a43f48fbf055e0d5c6488391238231021abc0550dae0d5c22d8aa086af01542d6864321521fa47df82af0af2071c3f087eb1ede1b8437c83571236314a1abc5ad0c86015485487eb1ede1fa47df82af0af2071c37086fb0df21f841d7866f0a8a0d5c37e47e186661dce1c8816c8dfb015485487eb0af21b3c36a86d71862312c02b880486af16b4321835721511b862bc86e10dfa199464e83911236313237ecd3f1946334c334839104a233a462980d119111b8602a832d06661b5438986e1153e1c641d18a848dc31c4c19683330daa1b5c2328419158a16fc96c83a1042619a46988c9d199a31343e7919918cd16fe5448717151d062e002837900aa0cb419986d51a0233fc675818b1a1616fc37086f91a0a19a41d08cd707162a1454784650e2e2a22370cd0119d616fc36b8ac28b7f07940e78c431986063620c8bea83170de46808cff000a16b41d780550dae19bc33d86651a06335c68285750bda1f840f087eb0fd23efc1578c930722310c8d888a123ce2b0a02bc5ed0cfa41a40c5818d115a225c45486fd0dc1001602b8005066605bc30185450892347a177c2e9039a3ef2115ccc319d6071e02e8fcc80b700ec67f85790b5a01542808505074e124c2e987e91f7e0abc64b82b52105015e00283790daa08ac02b8d011a3634a402d8d27038e33741238cc905de106462485bf0caa1ed44008d2a8cab33243568333066e33c417481cd058a29f22dfc419189200bc2bf80550b7e17ec36f83bf1a561eb43da8f331fbe33c22dfc41918921b5436b8c2f0e3608ec27289b700ea2b02177cd2700aa1b541778be300aa141c28086d70e2a17f42fd8aed17961536108843c85df015419683330daa1b5c5f08bdf0e321b7c5cf8d2b0f6a0e8a0e3c3791a02016c69380550db61b6436a8655038e33241288c7f05de23dc5ef8fd50dbe166469542ef8832034462441c78caa097c1bc8055038e2a6c20c926a838f195402a86d50392071c6248cf108321ed45ef86df1a55016e02a86db0daa471c2ca82130c32318c213803305de016c1df42ef99ba015419683330b0634ac3da8cf107420e2c2a68c99072223e4546405b842633748e38c6300aa1eb47df82af01ae32641c88c4880af08ac00285ad00aa1b6c36a80571a3e34142bc805b1a62471c2ca82130c32319c67084270066195c3b9405b8af216b402a86510ba61fa47df82af193a0e448e08c4c80af16b402a844917ae1edc3de8f6f0fe2016c02b86570ba615d4496405788922f5c3db8f6f00b6015c3de87f10b5a015432585bf1e22174c7e681d10ca21e7c1778cde80b7015436d86d5238e165410986191116109c32b8c5b2572335a02bc05300b6015a5ebc055055e4004029805780ae31f461b839118e524b66408d0300ae15e4868488b80aa1b6c36a86d70b2a186422a845317c22f7c38b8bd68b7f015436d86d50c9616fc66b8c7700ae40043db87bd1ede1fc42e9865119be471c2ca861918b6109c95c45bf80aa084c1238c751996015c32890d0848f1b6c36b82470b7d0bbe1098d1d05de33ca3cfcc4b042630fa325c5790aea1e7a1c8c03b222908ae00285ad06f201546978d251a7e342c2bc822b1a720e4467486530ba61fa47df84492002015c6444391845634e42bc80550db61b5c1c885550c82112411482471912334c02b90931f9a074467d82ef18a50e462bc80550722440c638842923ae1eb47b78fbf0fd6) (ReplayFast.packedGroup 6 0x1404249803b0722172c87f8ca087230f4425e850509661404249857f17fe073c24b8cd08367001425e85050b46140424980551eda1eec3f181b308ee0e420d9cd09198619f41658f90822b00147ee85a3097a1414280849300aa04540d98f6d0f761f8c1c884771a1219f47c882bf058e497c33f8cea872312641e884bd0a0a12cc5ff41b387a2001425e85050a02124c7ee8115096600ec0d990ff1942125c113c6d518362ffc34882b516d506ce1e88005097a141428084931fba045425980550afe07841c882130bb6089c83187bd0fe23f440d9457f87a212f428284b319f217946754391910e339a113c005097a0f4428284b30a02124c01d85db21f206340d9cd3d0bca34120c6c05520e2051c199833705d631cc122921e822b168c0028055102e170c17281151eda32440f08c8f0bb6089c64e907118e5045600288170b4601543de87f10ba604540d9839108ee06321c8cceb1a0607842e741b38b461914329818d08ee34142ed8cd6822b0b9440b8c9103c2045464786450bb632720c6c1392201045664782131935016609e9100800b01540028059022a06341c88cff19de348c0d981e5039e07846238cc719b6170c10985db044e347468f868718f906ce6778d230aee168c83a87e91e663efc2bf8c470366331c172911d192d16fe44c9211155506ce02e90bf0366207464b82bf092a47aa1c8c18d022a01541c884190c0a18ac37085a30daa1b5c83a8ac315821fa47df86cf0b7d1b8636a86d718a62b0c56086cf8e2e1c5455a8465157518ae3028391083204540c6805906f21b5493788f90426191c36f865108b630aa1abcac506ad181602c8545065a0ccc36a86d70e7a18143654391831a001402a86d50dae0e442a28bd917ca2f8c38985a30a1e14dc29f87d30faa3c9c41587030dfe0c6c1b786e90c8a17b49628fd08723063408a8059000a0de402a832d06660e8c3158cf90c9205b41098a9d253a0e444cd462b80aa1b5436b8a9d17ca2f8c5d081e50e3218aa324c6d519f6422c679462b86661dcc62945bf8afe342a0c6c00506f234b468d86d906661b5c0c685550d8612ac0b645518cd2091a0c6c00506f234b402c8cf11a36340402a86db0a0e1b64280818f008a06a40c685c3253a4a6c2b88fdb1932445c0dc8c49027615443158213220641541428d27087a318c6948649085224122a8c89109be212a0c6ccf100aa33240c685511891063602e802f039a49542dd8d291f4e31fc0c6875320e506367998fbf0fca415c40e8c99057e12540a58900822b0de40c68114890f19ec371418d80b20cb419986d7031a15e42ba8fdd0c9633fc6758d0304be078437683a11a160e2e1c58a8c831b0ccc0c687e91f7e121c7608d070afe1dcc627457f8b4647021ebcfbf0db61b6444885710b863f64661418b8a0e140428282130315063624385a300b23b0402a8cf70bb207940e78c4f031a333a02cc57f0f6a00141bc805500b234b468485a31fba1f8462883d71a8a16fc2e987eb1ede417c23a81571b7a154a2dfc6510cae06ec1098ce687af1b8c33d80db19cd01662bf837900aa0f5c34485bf199210140ab80590aaa0bb433d92551892072466e45bf8b7e1a240ab805905da19ec61e80db197d1a2636c86d70b860b7c36245bf80aa016433d85bf0396495433fc555080916fe02a840502ae155417685bf187d0f5e2bf86e300b30de402a86d90dae101415a8157203a15cc2aa8595062a1b0c17082df092a0bb402c8d011892349c664802f24aa20740e487b719ba3dbc10883bf0852318a02cc5a30dae1b64361849507a201641eb87bd0fe2174c96185bf1996194466945bf83a249522bfc00507a21b6436b85051a4610142aa86c31fe21b120e3ca9f152a1a44535405b80760ad40a98057a5aa042a002c37907a200143218057038e15fc68d805b083d15fe0e38057000a190c2d68379075e01543da84190afe16fc62485790ba61fa47df82af187210140ab8dbd08ea1a222dfc00500ae071c2bf84650b5a0de402a8405056a055c80e85730b2a16fc36787eb0fd23dbc7df905f055e11d46de8c9b2332315410880db191d16fe202857302ae1ab41e880550a0a16fc25d8c99055e1edc7b7867f20bd16fe3da8d2b080a155415a901d02ae3e942df8cc90f5a0c6418a8f3305120afc66e81c920ad15fe20c87b508ca190c2d6837900aa34046218fdd0ba61fa47df82af2362324c24a81510afe19fe23a84e88aff01543da83791a023f742d686430ba61fa47df82af192610646218f330fd62044683867d0d2e0a840a884050aaa3e9418a8cc3057e074482b41c780ae001432185ad06f201540e387b50afe34047ee85d30fd23efc1578c930722310c20285551f4a330c0e88a9c8aff154c0a8857f0cfd1b3e321869380aa174a33fc67f0c86154c1c887b50b5a0ebc20286898af201542aa85951f4a000c6278d35199e417c7b091bc800715e433e85d30fd63dbc408928107820ef43498003189519fe1bc855302a20e443da85ad075e34ac62485830cfa16fc3d687b1102615fc20285550b2a3e946938cc903121f7c2f68d290cca34bc36f86928b7f160c02a905f0aff11d46de4553866605b20e3c0050c8616b41bc80551a3633fc2bc81c7192e40e415741c799fe001432183791a36015c02d8c47005e15e402a855303c6))) (q (q (ReplayFast.packedGroup 6 0x1ff42cf85ed006503362238c748067097c19c83330c5a111c7bf822d049231d2003c0290c4a15d4002805519fa1fec62f800710361fa401980db188900ce00280290aea015400480331dee3b046868ced19fa097c19683330a02141468a8493073e11dc1c48a868067017c0318ffc8013140428283a700b6054c1768492800f001401480550aea33f43fd8c5f00820eb432285ed0a021b5c28281e10396078c6768cc5188a205c1d390ff00c63bdc68b8d15192a12ec6868493105a19f424d8477026a300c00389110d620022014c005005233f468885950426336410d8d0f0456311401d81ab0066078415a8cec8067471c62f80330436343c1098cd9048e344c1158c450b2a00ec0d58055065a0ccc36a86d710361fac7b791d7019a109c63d818d00be19bc15880831a3211941ab830f0741091e1158c45238e317c019821b1a1e084c66c80550daa1b5c330818d084e475c7b787eb019a31ec1288cc5201a0ac40e590a908be195c39e8d188457471c62f821301ae336210dc21319b2471c62f866d238a035c6224029a5d200a469391c70426318c66e80d7034b068c6244029888a015436b802904be084c3258d031a620eb42cf81a3189600bc0d2821b07fe2a841158d35048e4a1c0dd42478dae2a84446859f241a19f437c87e90fbe34e4313867b153508ae10983b30db6141c280818f0b32121c7e287f91a71086e68180551a3a3c540e3d0331ec23eca0d2c2130346312c32381d1199617147d2855280530ce4199802923a2069465f81d103461e7a0d2c1cb03c630f40d1c403180900a610d81a3034a337c0e38f61005106960d28d31238e363c63380d71899069602a881b0fd61fc47b7832f005206940178033189643a463241a58052015411581a9034a15542cc8d352066347415a83ff048633cc98e87e7193508ae01d804118960354632402980aa4574115802923b1086e02a83390666063c6818d0519ae16544a78cc304aa08b47e78a5f00a2100c62141a38766015436d85070a02063c0d181c720ce206c2ca894f1f8a408c69e87b5241a34ea0e3c57900aa380c67041a38766015436d85070a021b5c0c787eb1ede068c6708cdf238e165462d8fc50066339c8eb8427031a19bc82d8ce883471fa4799818f034634c42ca894f199a200c2238c8283471fac7b7857900aa167c32681a315360ffc20181c70b2a063410d8427005e0efa0e3cd1d189647c478a41a38c9a167c3f58f6f0af20ecc02a86db0672141c36c832d0a021b540c782470b823f1430385990346088c69a90e9189647c482f8d1d08ea0ffc0e342478c9a1fb43c187e91e6607d419c83330daa1b5c1838255048e33440dd822d0cde299c53282810e323512183c33906664742123c339065a0ccc12a82470cde088c66590e9045a4374625424780aa1b5c123905b19a5091e36b822d21ba299c52f86f90806314a115c6db0daa359a113c5fb0bfa2bd20d9c5f70fbd063636d86d525f1045636d86d9153a177c08a413d8066489208ac8a70ae10016760813d0b46045400284bd06f20f4402a86d90a021b5436b8505031e124c7ee818d1a0e17643f487ef1f7e1e647b68c930366439420f8c43038e41b48d882a1056a342424a84c119d60f5c1838555213d06ce25e85050a02124c02a8a9521ca107a0c6c13d022a001416a85a300aa063423b8c4f21ca3ecc64f87e91f7e3db20c6c13d022a01542d18f85207504f608a8005097a0de41e880550a0214146808ec1092634ac23b8a95083e439425a8c9909322a9a08acec106f204f46808115000a12f41e8841f00aa1404282849323c634aa09ec5a3022a001402a813d188607440f18cc319ae15441098d051a063f443f48fbf20da3db468482e5192504f67608379000a04542d1813d031a06cc2ca84048367001425e85050a02124c1bc811507a2107c02a81b323c6313c0f18ce2836700142d18115036634d482c8c4a8367001425e85050a02124c1bc811507a2107c2d181b3044e210c627422780aa141c28086d508ee2f4436f82270bfa17ec573854d178d089e23b91f126462f320d9c005097a1414280849306f20f4420f80550daa15440d98c4d189e47cc23b8bd1179a4b0499141b3897a141428084930b4601540d985331a7506ce02a91e2831b23e4620821303a2191c6608ec119ee47c43218645048e33d209ec379000a045402a81e51d82310c25e83d1083e140428292b2822b3b0400284bd06f201542808505092604546808d2b00b604f48728c98827b33c423b8583097a0f4419683330a0a044424c8059027a12d42d885a909a2332469482ff0bb60e7c5d54115800a12f42828501092600ec02a85a3022a06cc7b68c9f21fe045400280550b4612f42828501092606cc7b68c9f007633dc0e781e1199e338c17285db21f2063469d41b380aa1ef43f8805b19ee073c0f08ccf19c6084c2ed8d351fa234ea08ac005097a1414280849307a204540d9822b0222126425a8227000a01542d18f6d0f7a1fc428283d1097a044425a86d906661b5c19b82e70d9a16ec1c881cf039633d466a8fd1042633ca1c8ccc1198611dc02c422b822a001425e85050a02124c01d805b21ee32340e78c90836704547ee8005097a1414280849300aa06cc1c884771a12324c115814d1b790e4608a81b307a2001425e85050966) (ReplayFast.packedGroup 6 0x30f46288c45188e0b1424b8b84805f16e42da802f039a014c6638cd1028a1f32026c0fd19e2346c6248145132d00ee000840b23bd00a633e904d1fc61a5a002cc3f187a31340e58484800716cc2da85b91a7a347c67a8ccd028a1e52000c005000200a400181a51a1d000e2c792e9188a106c77e80031a2500a6000800525c6343c2088028806719d42f14029800a0ccc19b8ced005216d42dc8d17198a0ba40e68e18805300140198ced0b1e00a402a86db0db21b540c78571007622ac08a889f0bf6114c44a403b8b1e00140ef81cd19b233147d1910318f6032462f403399da163c02a86db0db2063c01791070ae233640ef8890805f33b419983370b6a16e468b82ef1989002636a86d7000f19ec8e64001800a000493b8001000e00bc01480090ca6001402a85010a0a31146898cd900761f842a88cc5006633b43da849300b500ce7a990f71929002600280550a021414004802f188a344c67687e11a1a01347608d15092611dc5558033152901360f081cf01a100ce676832d06661b5436b86690cca119466c8d19074207841ab4009801200be0d191e0801300140048c44800f00042e48029000a015436a8073000e344c01780330f6a345402680cd0dc6346436f8abd03c60744068ccd90aa23312066c6d50cd2199466c8d1903c61b7c560404d9a2a140436a85051a1a107c249847717a22f3436f86651a3100ce0028d1300e6172402a832d066633b40f28033083e2a6c334866519b20e8423c8d18806733b4689832d066600cc334866519b20e841c58d188067015436a86d715362afc55e86e30d9e3462017c02f005215d400280550db61b5c32186510ca6346466c8551198a40340e88051006633b47e68d170b7619041148fd3028a1b8c6864033800a01543da86e31a2a071c6864007805e000401480550daa1b5c00387b5088a34ec01986430ca2194c69f8ce10dc60e7468f8743028214ec2694033805e0eb42ba86d50dae00cc66681890b4a074402891bd23e21fac3f48d1f1ede3ccc1ff928723ae418454f8aa11a7a17dc3584033a10a0afc16f8d3d0b4219f42e991f10fd2347c40a83ff0d6e12548164007800200a42ba8007088a0ffc2e4805506660cdc67a81e5009a090c8ca82e7193a333453b82c72345001e1d98001005215d402a86db0db21404282818f000e111467a804d0ae2166424981e500aa347c67a8145005e063c36c86db076615d402685710b3234ec269853b08ee1b5436b80330c86194469f81c7155e16942fe8ccd0e8629441418248809b17142e08ccd240e34f2019c0551d82347c86a8d3a800f0ecc000802900aa1b6c36c818f000e16742b8859901b6172403988f9005e4b7c3d78548800f172403988f9005215d402a80071ede1fac2eb865325bd001e06d83b30db61b640c78ce119b616f48a685710b32338a000c0290aea172402a85ed0c8a167c0008007006603340268cd7187e335447c83ad031a175c3f8832f0fce323c0688cdb23e23b0467140d18dae0ffc2548aa1111a12c454b90690d5e339a026c001019a00cc003859f005219142ba80550daa1b5c068818d1ede086c02684bd07fe084c0f28a9f15422a6c33d83fd005e04f48eb8601149a08441448c710e322a12026c0290aea001402a818f045607942eb87e90fe23ccc197804d1a0e16644a792391fbe330a026c57500aa00bc09e91d7009a34842cc818a809b015401791d7084e07940a28e41009a3b04634924d190908ae7608cf6843700a40008033019a19142cf800701a206347b785ed00aa086c1158ceb229a33ba115c5750daa0794560868d0a0a14042498f6f0dbe0f5433d889d0b7d086e014800100660334322859f000e03440c68f6f0bda15d402a86d5097a0ffc10981e507fa2a7c446888f24223c62109c0290aea01541998ceb005e04f48eb8c5d084e49340b7418d8b3e19142f6857500aa1fac3ff85d7237a07941158cc081a300a42ba805521a6310c01485750bea015428085051ede204409e8c350422440c810859901a20a8462784bd08ee152c24983bd25821804629867b15f1033601980070b3e00a432285ed0aea015410987eb0fd23dbc79987fd043608ac0668c43027a063461a422ba0fa0922066cf6f005215d402a80cd0eb2330c09e818d18b1033601487b50b3e091c066818903a2014483082bf0455091e2238c848457167c2f692910aea08ac33e88a520d108ae2238c868437015461f8307197e07447cc4213805215d43494033800e167c01486450aea001402a8cfd19b2311401990cb00aa04f462f818d84223cfa019c02f0b3e19142ba805519da079485487eb0fe23dbc197813d23ae317c213924d18f601349204007805219142ba800500aa140428281a319fa336400184191a1a3f443f58f6f102204f462f82111d8240842418d15054211dc2a583bd0c021b7c57c867b1a31000e01d86250a0e3ad2000c0070346001c12f859f005219142ba805506720ccc0008c4303c6175c3f48f33000647446614003845a4372000c0070b3e00a432285750bea01543fd803301b630d42a78c4f21960eb42cf8055080a034423b9033000600046288f9b104a30f2068cc4707fe4c72019c05504be172447c881b0fd21ff4003859f005219142f680330c5a08a41168249187900ce02a80290c8a206c00380d10fd2)) (q (ReplayFast.packedGroup 6 0x12160008339065a0a0c10f44838ad2158c97d8f790c8111e61a9839e88572edc8d788f288230f94208440d83061032208c4ef03150f561af83d50c221a64491440f914e23740cb88bc881b18dc85988ec880b183c8a543fd86120e8a1fdc7372296184472f853106c2008490243d7a2e219c437a43c38a620d848a583a907850f561af86110ddd0f461af91248787184490243c18ab615b435186a70a520efe39b861122cd0ef63088634876f0e0c8bc43b5a2b217ec41887c308550eb63a2823a8757396472581c91ac50e861a08f4a87231b542988f46855f0e441578846872305e40b98852855f05fc43a419f9e8e0cdc19680010722067c1578001197a055c67d82a311b90abe0ab82bc833f0e44000832d066e009400982af08ea042c15e819f075a13a436b856d0ac61b0c6a28001197a0ecc68c893f123e1ad424e88e119460b744538cd30386407c629419f892a0cb40008337055e11d401280130762342c08582bd07420e442c183b31a321b542b1801b076e0eb41f284db124e24ec42b868f076a12ec6a285ad077a067c3db881d20ca334a0cfc3b11a16000465e8035030e1b542b4855b07563dbc3b3906907b2067c2fc842703ea188469c43bd8b5a0afc16e86b719a6207c3de881c876b1b5c2b1856d0d8a0c240c088ec855f0e4448c83b11a16000465e85830dae158c2b682af05420eb41f284d700761b0c3d884a71a890abe46e8001197a0ec468585830766346436b8563004a006c2b682a319f60eb41f284d700761b0c3d68d451f7e0abc651813305ba3f6466943ad91f60ecc68c83b10036004c0429142874f077487343a1804a004c82943918762342c1db8493237234921c5c3b5076e350c28443799f0614fa15ac17710f904f647888f70ad2156c1da83b711fa18642fd813d0a120ad447f43578a460c1e36a8f4685df0bbc06a80db1bb90bbe6c080d91a910bb6292813c85bf02bc30d42b58e2a34e2018c001196a349c6988c650062337a140c715127d06360c68930849b09344828601117109362fd85fd116d092622c8246822b04547554247831623ea121c30f1291086e1b98fc8842712746e4418b8026006c1f280870315077e1a8909083170ec41d9818b034a0f942ad85630bcd06966d683ef07f20fd4770418b834a062c33a81df0425062e0c583b10766444c10d8243076a0edc49384c9123214a4284424387ca158c2ad85e70425077e1d983b103be08ae1f383ed1b39086e0c5892707660ec46d981a512761c9438b88ed252e24fa109c3b3076226fa0d9c5690ac6156c2b681b3246e24a438a892a836706cc38d8717126906ce49b8721128106962ad856307ca06941d883b31cc217846d541a58ab6158c1f283b3034a0f9c0d941a587620ecc1f285630ab636646cd83ed0bc236720d1c3b3076e12ca0c5c18b034a0f9c1f783b107da068c6ce41df9b32071e1f98da4834b11740c583b107660f942b1855b034a36640d9c3f30bc236920d2c18b07620ecc1f285630ab60fe41fa85e11dc1062e1d883b3222606940d9818b08aa0ecc00980210a8e149405980d51be506ce1d8801300420fac7a385210a4a02cc06a8dee834b0ecc1d88e611b56068e1f285630ab611742f0418d8bf624220c5c3b5076e150c28441898ac6156c2f0413d8dae3d1a08aceb9093a38d2078c41b05ad035e2aa855f0c3903462c280350ed23f5a066c0630eb5016e027805a80e715ec2eb405b805a04ec0ec807c80b30d4c8a8405580aa036c0698d4c80ab38440678d7c80a70d2c2fe850f0dd101361a9920280932ad460f85d117b100ee01a83c0805f33a406b8c708053126465140038cf61cf2000cec100021fcc00140058ca22002001c001000601242cd8f92800700ec000906f221e0a84024805508ea000c207840d07f600146208cf119de33dc676857700a600a467c85bb0b8633d466081d1246a2062015cf6d19210016000800307f61034207910f01e203f423a803b20de167402a802f0b76170c0028ee7009a00ac6278c47188a313461e857700b2073c7d38c3923ea30da015c1e50b8625740a2813b1a4234346638c61192e15dc015404d800241bc2e185bb0076167402a8d1b1892343c6948cc900b207347cb8c98800b0004837802f0b8616ec001840d081e015447c8005049a3122002c0010006103c20688f920de00bc2e185bb07f616742cd8055000a3ea43f48f33009a3314689919719b10136000906f0b3a01543a44005800a3112017c00100060fec206840f221e03f401d85050966013401788f912ba2ac409f8c51188e125c622404d8a0a12cc68d8c491a1e34b40a28497134900be12f8001221e000c1e183fb081e03f423a802f03ca04fc4ae402f80761414259800120de167488782a10daa1e7c6278c51188e31142ba867d075e125c34b8bef123a306c0d9880e80070004887832d01fa00ec2cd910500aa0ce436a86d71f16474c41382230116000c026805b153a2f8c0f292c1005e49ba02dccf70daa1b5c324802f8cf6193a001c001221e0cb407e910523a60ce42cd88270446022c23a803b20de1674150805525d216cc2da85b90cf2000c6208ced19e633bc67a8cf919820ebc2f6906d03121edc67b857d0cfa41a2001c337066616d42dc82e90dae016c001802f14ee256c3fb82fb05062a1202dc5050966) (ReplayFast.packedGroup 6 0x346465182a51a8a12ec3e742a58db21b5c94a4067854a351403382b5a5223462033c2a51a8a334c67d8001197a06cc62981d90db61b5c2d882b50ee23cd420982291946019c644880d046633a469f85bb23550ad666985b1054a351467d8001197a06cc62981d9005a1b6436b832f0f662e4c69282b51a8608fc3b28f331e6a104c65180670956322436682330b7634fa15ac6d50dae4a9c823910908ea342c9408d2e854b334c0258cfb000232f40d98c5303b200b416285af0ede1dc43b387bd047e350c152806f1a320ad482742a599f6000465e81b318a607640168cd3009616bc3b78767047e350c3b887bd065e328c02d82b5054a346215acc5320da450c8238d24854b0ccc035817084931b6436a8248849b000465e86d90daa0a8415192d71a8509262c590a6848f000465e86d505420a8c85c8d4283670ccc25090ee8357155436141a38b7649520cfc333066e1ab41748fbc819b000465e80cd19f607640e08c5319a6063601c908e819b000465e80cd19d2063462981dd05ae34ba0c6c153011503360008cbd03aa06fc62980cd19a506061bb8710827b257453883011519004e00985630ada06340c0813d04921374176852501ea248c36186f306ae0e2c7a3819f1a8104f649381830279063615a813c830303dc009c01311da05f442b413d802623b2018c37d0e1d00969258ebc8027004c09e84d7124d0086138836f2251004e09e89270a9209340c08031002606f409e8927015e03dc0d58351126224fc46a81b30a6e0dbc13886290f8217d40c6853101ea0a9200dc537227d004e01881810ac6004c1b9828303d6068c9164013804a006c0098021160506f61b982831eb106ae018813d124e158c2ad801b002615b4144840d048e0adc1c883b10d8a06f41ba92091eaa0e2c1e081ab05be0c1c0cf43b1848e00c41448e828723091c018828906a206042b1801b06e63d6486c906485bf00c4144864303ea0e140c083b31dfe3c5c7478e6b1d8e06fc3c042d986ea3ca212bc08304ad091e16c813d2306116c276824685b304f4493840d00620a241a883b3004a006c2a48375260e05b4099866f08b62acc140924309dd0ade018828900260fec3088e5f0e6e3acc1ea83511fea0adc04642af8e5a308a0e9c717229100c609e89270062135a0dccd750386077474441a985b20cea0c5c5dd0316074c0eb81bf1cfd062e15781c1250500c62b1801b00623de40dc40318de609342b1856d24121b34009855b035204f41c583910062139c1d8818b112100c601085691ef207cc1ba8031027a249c2ad845308b6187414681bb02f20b7c2a588608763249c2b1855b0036004c2f3808709ce10aa1c8c13d124e0c1e07b854885bf0d4c299833a854b248c37a424d8302004c36441b392621c6c49f40539016014a0cfc93b11ba1a4448c41898bfe0a92018c6d50dae04f401881b3033e062c493818908a622cc47e88ff11ee14dc2fe82a51ef2232a0c4c6d50dae04f401881b30ad2156c30d824d05bd00c622d8457033e062c36a88fd116606242b4855b0c420e444788601006106260c486d5027a15a42ad84a70c360c1c229824c860f1b5436b81b305bf1cf469c4189833e062c00086d50dae04f449388b30b06062433a86790cda32f469c81fb19d1067e28086d50dae04f42b182df082e29d425381b30802067a16fc2df066604f449383b300360ec4843849302da052c0bf885085bf0c1c16f86d50dae04f42b4855b08c2186c0d98bd2860f0b7c229801b210e0ec416f86d50766124c45988fd0bfa115c47b42df85be1b5409e85690ab60ecc00983b10c420c1c1c88483094e116c922849311e222cc30088fc894f0cb419986750cf20e92241c6d50dae04f449380310cea15fc69c40318762340c1d98d110daa1b5c09e89270302349c1f480310cf634e422d85828723004c01080b4860f15a436a855b0c421b5c0d9824d17a50b7e0c09192827b09242a2813c85030ce4253413d84921504183845d05be04f40c08fb10492158c2ad801b002615b4140819f0d4213842008085072221ac0b9885087230ecc1d884931e8d0b7e0c08fb10492156c2b684e30d42067c140c931050224ea09ec5690ab6117409e839105be186209ec77508ba09241d9801b0762115422c8f47027a421c98391bf09250e2e470893f0d6a247a0cfc19f071506060c0892708ba120a208c1d5037e075c6b7440f9c8a39440e48d5c855f39bc0e28e9883470c347ab4181882206041a7840e8303068c15788ed0302215a157c1a30a760abc207c4830cd2199486342af86a60aba0d1c1a3090619a433086630cca158c2ad801b00261044046830d20ca06ac2be80130ab606ac453840f0b0b397473281cb1c9d15f61a8911f1e5110460c188ec8347120c20681a311da1c7c49f41a3890619a433086630cca15f42c2845b011a459c2948eb3081a14ec2b180250036004c2b680211606021c4918309061e0adc27786c50822068c21588908b0b15f434a84828b0723f438b88fe8a9b36842a68da88afb15f4241840d127d15fe49f857d8e2e24ea2a7c72d1ee515361f48db88a9721e42ff886e849b093449a88c10bfe24322a4c17910f914ce012856d21b23d5414f44d782fe215a269c48b22e1134626e8d4f208513061a89118894f000410f418d831a24ea249c7f51fcd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54419c833300e6078c0d781f9042a1994123c2551a2608b4568421583f21b8c84b91a91616194c68841f9800232bc36a81fb03f2344462f866f257906be3568009005214141f681af03fa1b8c2a28159049107f60008cb103f6091a0d7c3ed0052002402581e304be0a948068151000207f465882150af61a340d741fd8052002402581e304be0a940a880010dc615140ac86430cca1b2c0fe83850f0232da152c32d0502049433786e3212d093628281fb048e1b8c2a282498cde13b404484bb00c24962123d00b212d07f62bd81fc842b141c2808505212e34842cb882701b21c120fec01307da00a4004804b03c61ab4806815100ba1b6c36c88bb03fa425c0d7900b0b2e194c2b88b0b0c66171a0d7c6d7161e0fb41d786ad0a0a12cc6909097160219f480586b5035e194c68f8665161507f64b380290a0214142a286cb09da2c1425d817500c2276c92c8f6883c733141f683e9198e330c2a28159091213ba0c3c00900962a740a8c00103ae072c6534073988a0ebc2d08001187615ec0c387f507da311c37182150cca19bc6278c4d189619f48c885ed1e45012e0048029028a0ccc02582dd02d9012e06d90850096097c6228a9d0fea0fb40928c470dc619bc0988a56809700040eb81e3187500260148009009632fc0398c3f028b051404540738d12339c2d0824703fa0ce419981dd04921b8c2a2864300e60fc48e88cd880e70774199816d00e605443f484ed1f7e125425491b119b1092667383390666141466d83f9235a1fa47df906d19b240b425b8f7f05ba3dda025c247009630fc0e2824919b60fe454e4249848e012c61f81c50a8a092466c8157066613b4254816c84930ccc1f88a9902da05fc0a8895a83631b5436b86390d95012e0fe8247038a169402582490bb21fa47df833302de3f642238cd88097091c0e285a503fa1b8c0ac86430cca19bc2ea8ce119be1fac3f487671e66066c62d92590096017c0d8823318ed09260e285a519b60fb41f98cd919ae019422291a919c2337c8c887eb0ece066c62d815324b100260048028848f000436a86d7000e32a20fec0010dae15ec2ba81fd1952473c65a42158db21b542cb922283fb00042bd85771971068e0008cb703ba31320a2c3330f2104ee0eb81bf199104c60008c3b03f6312a044c0010262022465a413183f607e4632412580020ce4196821d1e820a02066c4750d4902260fe8c5680cf000465f8ca9038630fa02ec029005f19d42f44029819a2a740148d2f25c634640338505005e16d4884808905c212d410a8124805f2a740148d2f25c63464033850500ba12cc25d802f024b409c8a1402fa13a314c8df8d37005d017655880291a5e1254044805d1a89022636c86d70b6a1b0a02ec0291a5e17a49718d19092a019c24b849d1a4a328c0a8845d09d900a69718d19000232f42bd80891a4a0fb40148d45092e03341e9402980ce000465e8029038a0774669881718a500a69718d19011234941f680670dae1a2466992550aaa017436382bf05c200a4820405da5c6346402e8d3f011234941f68001197a168c0338505092a12d440e8f63024a00b4629405da5c634640448d250db21b5c282805d19a63fcc9718d19011234941f685051a8a12cc80b405d87da000465e857b038a01740988d45235a40dc8264131800232f40e283ed034504960008cbd0db61b543db87bd0ece1fc43ee807303ea190c322861b1a7102269718d190112314c1f88001197a04942bd909b203504960338001197a07748258c5281a3165c4a74089a096019a038c03d0111019e67d81b318a6019c0388d2f01a20ad40008131197903466a280711a5e019c0d98c5319f6000465e80d11a32421467d8001197a314c0ec8e1919a503462bd81d9005a0fc4609901b17120bdc87a407199f6000465e81b318a60764196833700e234940a281251a8a04ec6a182bd054619f45b188db0f2a03441f78cd31a1634642c6894e8277004c0928d450366314c67d80711a4a05140008cbd03b200b436d86d90b1604ec2b892510b7234647e58cd2827704946a281b318a633ec0388d2500ce064466982c511be0fd441b8d0a824b019c884407180ce01c48848d4480e3004c67d824d00ce06cc00086db0db20cb419b8249057a2d8c5a788db058a0b1c6698ca30b7223d42b88d190b1a450a033c1b318a6019c69780710322091c68c894f000232f467d802d03b20afc09d87971a86165c68583f7205a0ccc092816c827701c41238d190b8a06cc6298cfb0276051465188f51a49019e0388191048e34644a785c500ce33ec0008cbd0366314c0ec802d06660cdc2c5858d1a86342c11f876b0f664534692848d11ea0baa123c01300e2064436d86d9048e34bc2dc82a50ae1091e0008cbd0366314c67d8131827e304a038c2bf19f6000465e81b318a6076401683330dae0cdc66982e905ce12c468c90570ede1dc43b3832f047e2e4c6a18d25048e12ac0ce90890af634ba033ccfb000232f40d98c5303b200b419986d7066e019c15f8071056e334c173813100de346482b876f0ee21d9c197823f1726350c6929089048e4b3469742b7866601a40368170854b33ec0008cbd0366314c0ec832d066e162c2c689631a86450c1518a6a80e30ccc19b82e900da0baa033ccfb000232f40d98c5303b21414033807100da) (ReplayFast.packedGroup 6 0x46240b7816d011e004a0d9c5bb1ee217bc02741b18b2e1bd2009c0131f110136009804c835f004c73940e9802603a20d1c0130535067e009923c833b004c958419b8026390a0ccc0131ef906360099284830f004c28b41598026188a0a2c0130c5d04c60099252824b004c80740c180260302087c0130d7503be009920281d7004c48940d1802644ea066c0130c290226009863080fb004c8c34073802603aa038c0130d35018e00980ee80c3004c7f0405b802610ba027c013021d012e0098570804f004c013403b8e7a08ea014d0450ea5007679e898702e6281a003c029003a121c014801d0a8a001c1968333207900ae01e83c8803b004c015804700c2064400e855300da3cb200ec02b000e01c4023803b00c2012c014833302da005436b8be5032217241998ee911f241540d1801d165a18a4044401d80260074060816e805b00b4027807c807701c454e402b80e201840c8804b000e00a4000802b196233bc67f803b129e018c3aa87eb019a12c464b805b00e503360008cb119de076c2bd91ad1a45018e0008cb1006a33bc0ed857b0daa3dbc3b383d923ba06740318130807700046588cef03b615ec36c86d51a1a439c80d82a102621fac7b7876700760f648ee84750d52018e2c88d1d03f617fc300815919b500ae03880610096001c01492e301a215ec0158ceb19fa076c2d1901b0fd21fc47df832f1eda2e4c6498ee9188500ae19980cd19da00ac0eb81dd19aa3104031808b02de1bcc879402b8b4615ec16a901b18821fac3f481251f7e00aa066c57b0db21b5c28281db1f8e051406682d51a2a061c01a857b0db21b547b7876700760f648ee819d08ea0a8435485911a2207ec2ff860119b2056633d8bde819b15ec36a8c45189e439c80d82a10fd63dbc066803a828b076c2bd86d90dae14140ac8145030f1fac8d68ff31a2d05660ed857b20361fac0a2c33302da049606e814700723bba068c0010a0e14042828cad215a15e40008cab06660344654816d02de246c1228c3b1f5e1bcc90f40d18b4615e40008cab065a0ccc12f81e120360b543f48c3b1f7e3db41cf8c8b02860e240a38986811319ec5ee407180c2012c038808907f20fcc0c68c42811333fc1fb8073831a311a038c029000e012c03080d100e200042bb819100e632c40ed8089129e164c68e818d000232c40ed8c47088a00b468f823f0b3e3e348c840898b9234342d1914f201602243b387eb0baa46443298d1f0aa2336a044cd0d0b92453c0008cb10a0e1404282819b258e1c12039c0d100e21a340008337065a0af41fc83ed00e632bc0448c4503b646a468881251a26167c8c887eb0ece066c9638c5e824b000465785510cca336409281fb0ca62b62039c3f900e611140c68c4c80e706444a7859307f201cc0c68c4a80e7167c1fc80d100e21a340008337065a0af42bb86d50c8a17b40c68c3b088e076c1518c3723221fac3f487670ffa066c0cc822f186a07d461f84370cf601ca068c18d028901c6068818d00e103460c883f907e20fdc6908d0d01a233fa038c191188e313c1f683f3188a034462140618096001c0d9815900e205140308187188e313c1f988371885061e1fc83f71a4220dc67f414599de0fe46204071987a0fe4663406180020cdc196868d057a051419980611876311c15183ed00e2311425882e718720b0c534406180020cdc196868d057a05141fc83f1196234340168131047e01843b284b11e6642fc64b41598096001c54e8145800205640a28caa82b300040ed81cf194d05160ed81c51981022609883ed011104c667782a31a41022668a82a319d9018619b833305d233bc66380611a4501ce039808915aa17ec56c40898c0217f45b2407396d22b742ff8b7480e331440008c3b18820ccc19b8c3d05d201860e0919c8097012c03090af005101860258029000e0ccc196839f0daa1b5c724405d800202246548c5b03fe337a025c0070052012c1968333073e06c2025c013000232cc0038cf100521b6c19c86d906661b5c19b81b318920764016804b19920144030805d00e234b417482c50b5e2224541876f0ece08fc69580730ae216f4694867b0caa18a412e8a5a80e71b545408001196600b42b985911f76349c2fe867b14f901c636c83330dae0cdc25885c105ce1b12030c0070366012c664800119e232cc62481d906660cdc0cf8d2d00c212c464c82e7041d01860038cf10366012c6648001196631240ec8051005a343c09f905080970ccc0b6806d0322012a02ecd0f18920fbc2438d1a8097004c624833301ba0354631803f004e0026047816e800f00a402e8009000e051462440078daa1b5c06d800719b9002600480db25c600a4004825f030e0a94025815100020ce41998073035e0fb40f1825500c231446688cbb1a4634f40ac824d045a15143268acd03061e02030c02900e6061c004804b04be0a940d783ed00ba1b5c09886c70aa612ac8a7909700c201c2098c02900e6061c004804b02a2097c15281af07da078c02e832d03f21b8c2a286430cde1b2c1c290d9011630f462681310f0107e612f8339066609541f68151229e331c0fe8d1f045a291a0f1c6d90dae141433286e31a4620d47f88708835f1b6436b85051a2e06bc33288350e121b8c7f841af83f2331412f83390666091a039c0290012097c0c382a50096)) (q (ReplayFast.packedGroup 6 0x17ec48343078aba15bc3518f1302fa0d5c07b8854858f0a8c14942c591d60a8e10b82a307363de42d383510022007c1a980b1060e15742b5861b058a0b1c11d42c588aa0b142078e04858f15ac2b286410aba186c1638f0f02f20ec2151c32106ea3d44003856b0aca3de40ca8641042e157415188af110a18a41a591e51a610d2e2fd845311250a8e7bc83751ea20c840ca80070ad6159432082170322123415184a1069617ec229890f0c522332250c56b0aba4792246c39d05490d2e1a58ccb038233ca207c5fd11750c8638a819512790a960c880111ea2334c119816d03861efa151c32119ea070466641f9854607e447241d58322063c20781d50549121e842894a890b14b437a44838ace1872236c425091d10ee2368f24885f0a147a7442b86c22b22213c5e708ca178a20dc30d0d8d104e007800b0265075612f81d485ab085c16a422b87de08aa089c2f70225006e38d801a856f00e487b41d9856e0762206c1491b790e1e2c38ed68697000465a4321800232da119c001197908c6119823086030d0c19042ab93524982101c34b0405095600082aa84370bc45f841bd95761c6c56141b386aa0ddc075c72d03660aba011c217081a22ec0c8819304be086c011832706a20d7489a84128047008c0de88d28047097c20d8b3d0bea008c46b88c902fa213437980f701ea231c462825501d5008e011830111d5008e12f841b01ee15742b780f50d460d5c1bf802281d70e1c372882f0f120f5a011c01100463d440758d4288372cf43098193031e4b4410e421b881a22ec12f82d50836086c468827d1109086e16a821a88374634209c3911191103645d826d11d6097c1a88b3d081a0dd412f85cc881b09c4135889a832b064c0ca86d706ee0cea1e9c6d525fd06f61e98485032206f416f865f00b1086e11481910022064c0c781bd07a60d4410d8485000e08747f283e5084e10ec22783ab0322063c2069093194e3d9c661440d995e3d9c67e43fb852e08f21ecc72311d50c1e38a893c845b235c468871511b1075e11688ea837f064418381bf1cfa071475f41bf837e075c74441d58322063c20781bf03aa35a2176c2ed00b90bae2fa87452295085e17588eb042e060c49243d785e60a5c98843d58f52060c8b942c386be0b0a1e9c37305d90f0629b802087670d8429883d6873306440c78dcd1baa07046ed4217803e148c1d98361042e44c439a83a92409085e10b83c1060305f442a421787820e141d982b70aca15740c8818f01ea0e641bf821706020f263798312842f085c14743c187821ce447543c187820ecc1b08523003e44bc22a920487830ecc8b885230022008c475808d1046151a1ccc55d0ade03d448a42c587320b121dec8e9119218a447743b390f605dc47582eb8daa0baa1d8c86310ee18a4440413b967a46dc09d43af8e2e438a1d5c351032206f41418373167a0bb432e813a856b0ad449e43018bc60c021ccc09d013e22d21c8c17710f50e2e31c89c086fb1cbc8fb42e98d5a409214dc29725dd08b649c8723125d07ee36b83831ea107e614d892483c707ec0fc81e31c6107e616581f91cdd07ee75081f91c6d072649c81c9124905460c8818f1cba3bcc75141058e2a44fa02ec375020a1b5419683a50dae054439e866f020a1b5445d832d074a1b5c0a8873d0e26001c008801f00ba118405a41c98e2e24f20a8c105065a0e9445d855d020a1b542b5873b0c36054422a822c82a3337c13c892e827706440c7813b19ba32a40e28cbe827706440c78151027632ca082c2e9039207ec7a88353069e0412163c179058d0416008802302a604120fdc8bb03f60e7a173c5650aba178a116c22d126617fc485422d8c0217f448141fb845a0d4c49c85fd125e428443d817912490726116837d07160d3c0e4855d032215bc0c786a305ce228a0e4c191031e22ec1c888a31b1207ec6b281c91c9d0e4636f893887170e941bec193032a0cec1cc88a30aca15740c8818f0066062a1abc93904aa236a0e5c1cb1ac10b9e1d582e71cf2070c6c2432f8836179a183c191031e1612180c18b11450bbe20782a59aee070c73742558d22245a116cf5106a6004400f80b10322063c116825505de377472b8e770196384c1528ebb038a4682152c0110836491212ac56b0aba0952116cf5106a60a94008801f016215ac2ae822d04ab186c22b8de6845b034c06c8dc50892064406c8dd7032609546ff822d119e05e443142a5854a117449742a58aba004400f80b10ad6190c30d8301054a3772180c27911750bb60c9819506a20cea175c37505d30d547a842e783aa06fc6b942df86a200440c9818f003e0a248ed8b3c85ab15ac2ae80af06ba186459e42c790fe17f442f42c590be028443642c3850a0ef215bc6d506c23d4215ac71912710a9643d809d11750a8e475829b8e4a24e2140c22b1b3103ae00083390502087432f80ea84bb005400580b283530dd493f9317218a1b541aa87750e723a141d18241035109361bf816e84930e0c81a812508423d22123c37f03f909161318fc0836706cc386422f86a608bc6aa40ef82de49fc077423f8d7a1ae4025422fa62e0784862421586ea4c02107c73306ee1c320fec16f002605b20fcc2c7058639ea0f1ce37058a38b203fc08100fe009a0f0c08f007e004a0edc16f064e05920ecc3611aaa) (ReplayFast.packedGroup 6 0x1c643918c18817b05f405e441d86ba002205ec9a5017a05cc517431d8a2a1a44375431b8c520a762fd82711e56196418e831b1e5d080e13281e90405096660b87151839030e1ac8008817b10740a68bb280bb0a140f5835d06fe183414e805d04b2030c05e813a886b01c495f4427884a4a22167c297059d107660a817f1349103e7a28b00816349fc05844098d2242aa1f2c3830daa0d54157872d2416093c81591fa84e7458c0da806d216900b629286d71f62083c399913d088209cc8ab85088013355401f837b001200b21ecc18f1ebd0f561bb854e879f028c08743bf8a620efa102c25f04090f362968f4d0842185c2848683249211fc2cb8f93001e11ca0d4c37506aa1ce40d480250491066e1ba86d5033606540b743bd814a03421d8c375065e43120b8c05b02e10b5621b82d48247048c0558f5e87571b5429884210a1211c423783db07be0f84031883701563d9407a85910d4d02ae05280ab003d0e6e2c5858908550e661f084b4872703cc068439188d614ac0b5816f03b6016c1998820870f07a417f42e985d21c0a0d1c0bf03450d5e0238837079a10aa1a5d0c506ea3d7c197c18f02d90c8607f8072863f1c3438886370e8d0c1e07982ed86ea020a173c37f00e205a216fc35306ea03ba16ac047219e0f3c2c9842a858b1d2c3eb853e856b41247af818f20690ace86282a388923ec2139c6d71f62110423e42498a461ce42a34247a06a113c6af423f80b605aa117c0070a1108b60798383010505667bd80a30152056210bc2172069043e073810e842f1cac2894215831e3dea0fec26d1f8107e62fd851c83c31ccc2a341d7a556075c392871f185d075e9558bc10e2e2f0a0eac1d51dda0fac77d41d587ee0fc477241c986c214c48c241bf8a461bd20d9cb6f180e1a44612402d824a05b2014c5b1005200b20d7c435109d068e210852f00e60674199819f802605b20cec0e10a11066e1a9821483332e8418f921c832b0d8451a401186ee0d5429680108327126c24b8e3881d738e471e84971c75004600880ea832300440d9418f8022078203fc01100fd0636008823e830f004412441598022091a0a8c01103f903be00880ee829b004411740138022004a026c0110099051600881ae81d30044074413b8022067a098c0110ed90496008819c821f00440cd40d180220662066c011031903060088186816300440ac408980220512041c011026101f6008923280e70044092407180220302033c011021d018e00880cc80bb0044044405b802201f2028c01100e5013e008807080970044031403580220342019c01100b5009e008804e80470044025401f8022009a00cd06b0de1004600f8019032600440c880351146008c019813b00a20174041806706320dec0d182c480bb00cc09d81be80a300cc09d8023062d00ce2b2855d006a0644451818f031600cc028402380a21c4c02e8023006a0644451818f02a2062c00880190ade085c05892d7032a07547288e6f1d3e10248758087083a053474983e51d2e16c423b91ef0f5a3efc7b681471c61065602e82a3114502c60ca805d816223ac01a81911146063c0a8818b00a201741a882d50cd62cf2058c151016200d40c888a3031e062c2b2855d11d60b7c2f140b1914600d4008801f00ba22c4058886904ea02741cc419581ea0e420a8c13b037e054209dc051114600d42b2805d06a204ec028803507260bb20a8c051114600d40c8818f02a6356c33a82e68047228c139802280a3085c0a8803500a201741a881950392075c0a8803500a201741a888a3032a0eac22e88a304d608b20ebc03500a2023401a805100ba0d444518b3d0aca15740c8818f03ae054c8d38d5a83af00d402888a3056a064400c818f03ae20b46ad41d78aca15742f18151006a014402e8351032a11740e44151806a014402e81f5114606440088019031e008c0a890ed1b11014602881bf914609ec475414d914600d40c8818f1ca639c40e08e9480a301444518035060e0542028c8a3006a06440c9818f00a207e46748d8902a60aca028c1bf00a2075c0a69048837f228c01a85650aba06440c781bf065e36220a6c8a3006a15942ae8191031e0d2c0a683211ab50c1e45180350322063c183818a86970c5c1709200864311942f343078aca157421381f885ff0dbc79842c78c0206ea162c39111d600d402e8351031e064c10f82b508724b4215ac0350326063c83f805c854b07a494f42a385fe236a0dcc1b91aea393c0e88e6480a30ad44754035806a19ec0288375006a085c2b2856f031e47b40b682a302f205fc16282a510fe217444088450e2e4824379916510e21b3443388650d6a065c73642a586ea0d4c58e814910b2212442d871705490b161518179006a014410b828923da0dd445f88831186217c38b8353091a2c72151c03508ba24920fdc50f101613da028c051124a060c47541c58cf644f2028c45d006b24bc01a8217127100d601a82c70546085c162817710f60d740fd873e806b0a8c12f83d9006a0f541c88869069a3de40e2862500a1071605c83bd00a33cac22a88e2806b085c15182c707b207d42b5855d0326063c1ae80af0c3208942ae856b0c3223ac1a0809b04be064400c818f060e0a8407a882d120e17ec32d83b51cd23a346df81c5006a0e1c0be805107ee1d5a183c8eb060e))) (q (q (ReplayFast.packedGroup 6 0x16561af86f50d3e4b4a2c7ce8b044915c64ca817712b10a0653081a5050115964c884f98e3a26e2251c0a1013e2512016c733041e3ec436b8525005a44f422084a2877f3de44c6432b865626544da872313750cae19587150e3a264a195c98f0e3226ca033c51909f1013e36b835b24261cb4157830923f617cc35f8067009e163c2ca832a81231cdc1df8090803f07c400f44fb8ae2290a273c29709cd127e27d849e81230d8429886d506ea2c74956819524563d7c18a90b5012241da28aca410e2e290a137c26f13b1139e1b584e6880f1b54298840689cf0bf42734125817e0492279ce551705133e8c4900883133de40c444bda4ae3d72208cb0f0e362c2a1f0c4cf0b2d0c0e587871716190ba65bb914915b50956389863f03a714ec2b28d6d0e4e30b209ec13d06061aaa0c4c1d3031206460bf8978831340140c48ff923da0644190817f04aa168a0c4c18903a705fc4ce41898312074c0bf897c83a7062420890050a6e0c848c190c502fe25dc4b6895f0e360db40bc894706a60d2c16f922912f613f40e984f3105212f41f08f2705d106262089005031205fc1a590c50a2a02ec2cc89bb064216822ccc34b0642166400d883d0efe048c18d89688b3326cc7a28964831305fc2cc841102fe162429b832107be06240bc89528b3305e44ac45718e3628f2208d0050b3210441a585708823166480283210ae205fc4bd841112fa257c29b84f305be116c1f0457182fe15c22ccd0050b4a0d2c7fc43df82f22512044c6d509de3ed4284859901120f7c28145a5864205fc2c385a3936e3d144b345a19e8a25aa2cfc17912ad16762ff91108b2f30b43908c2e899f1c6c38b8c2a86df0dbc36989208997028404f89da832314c40c844c98bf617fc4b443e18992133c2658b2a80971b54985842507c2012a2bdd2af25950c6e38a831a821f03cc08744f98e46165a152c4f90af5048e13382a482330464091443b8db210ea1e0c71b078115a62b49216885f0d7c21744658c8611922cdc05f105908767ab81eb06e60a0c1a8821c84631b4c118459986b6013c37845978bf64c3a2c9c6250b19163e1ad869d0ddd16362ff858c848b0cfc122458d84ce19622bdc57b164a09e4563457b84e20994571409982de0cc404c81da89f309fc1368277159d13be2bd912282e3458c0b843fd88b613ba1b8c37107f905c627c928b02e1162e1cd85e08b1326e438d89b08b0f26dc38b89b88b0b2d2438b8b468b072b0c38b8ac08ae305e44a344b98ae212e22bfc3dd0bc515f61ba856e84ab26c439089b6843b095410e457b8daa14a47ca45798dae14221eec3dd0b6a12e22bbc271157515d61ba920923060c541cf45738ab217aa0b8c4f924ba05c22b8c46f0d8915be0b6812900e5072e03a81ca8adb143c286899e8ad73ddc8b19139036a45a484c441192fa1c5c4bd41cb9ab610440e58d58899325cc26489708a5711ac29543958a0a4bd419d420780020d4410383948ad315a43938725185515a65df8721178115965e1871b177d158e5bf8b7d07762dea211c42323f515762db84b88ab72e9c04f8a0e884712ac82440a780e6108c053801e8447088c110804500c1154615a87468a9f09fc1368b448a9b2d6c5e08691175d108e211801e8a97443c20f44ff814613fa2a4cf9f0072107a0eac1d50a99108e030842289ff02a402d409989fe0262299c46f20490f3e05183ce885f1844217452b89fa11c43b080a9021501c61bf816f02da04a4038451d85124a32273c1ad05990ee61dc83b480ff137c00f807f22d9123610e82210b124302190c4e706ea4824246834b02fe0c843898f2909da201c28ac515136a1c844dd45158e2e1c6c4d9432182fe1234273834b241226dc24684e7015e0b7c1a58aff218a48248c1832102fe0b7c4c08517130a0a5c28a8f5a8a2f1a444d0451585ea2572276c32121890a6e17b829a89cf139c802442781da03fc0668073025a016c0308426864303b419044e7891a135e07984b1a2f602fc087448d9fd248247fc4477881e02f439c847681bf037c473842b0907156424140578072015a23fc0bd0a62103c36a8375080f46242034437971e3052203c40700f9103e6c180bd096210dc20782b51ebe0d8429186d508ba11540ca922b16da4b240b580932062142407b845908e6158481f8502886f360c05e8bb302fa0f344d2440f86fe07620e4c3b322e210ac32f81c8879f02a400f43cd81e60f3c7af40ad815a0f32098d227257604c212cc149262d02f67bc825901790ace0bc8a2e84b32cec1358ab0817b306c7bc847708aa096423b840f0e7610dc0af80bd06ea0b644e09165016e11fc24686a51bc219cc7008b010c022fba12ccc1708ee103c86280bb0566096460e8bef06362cea21bc477081e0534517440f9ef2103c22e8476881f360c26b840f086e2ec438a8bb4881f11dc2738455081d139e23b80bd006b03cc01a8015021d135e11680bc88ef11dc258cc1503062eca23bc47718290d261a4877b1e7112a631482fe88ef05e423b8a2e894f02ac7b5440f9676103c5f744a18e2e17ec1e041878a5e1b5c0c3448d96d61a445ff43bda28e1422121c2830485068e079852f034605ac1de81da88ff11fc050809f13a911fe578809d143511de1ba80bd01e6020a232c7130e4208ea227c08b177502f605e89a4886f) (ReplayFast.packedGroup 6 0x170c29a83d7145216544e9805323da2892008c36f076e16cc1db8011093f02f429a85bd13ea07ec5204011802217221b7c4f71456170c9048a230b2a274c9048a2306ea14dc2de89f11ef21bcc0b689e513fa044487186b5107220ec1b7874b093d14b69048a230b2a482451183791ef2279227bc5c9241216cc29686f32412397c05e837514863de4001816d022216fc23487c90e9620ac41d84f70b8a280a296c5c9241228bc37985350b9248242968f790006159c2d884f710523c9c2a890e313bd16c651f837913d9159e0fd8a448a5b172490483750b7a1b5429683551ef20bb42108f490a12003423985b10ace399a2e5c183142117260c18a0e8b8f12fc0fd40b193ae02c44c545c59462438c52245c382f2060c50541918a6a06440c189f88b8305e40c18a128b7f1ad450045bd854216da2dcc17913a516de7bc80028b6b19cc33d914a8b67165451745ad960212fc57d42818986285c2298a208457143c28589a2838f28f43908a40834b298414081a50456071a129c37f04a515962b289948b4b1c7c4dc401f803e18f22cbc53101ca10aa25cc4b909690de629a8379241d0dc61a783708b272e6c38b8b98870f18a41c3452f8a22142c51243a98a22142c4f2419186f2438a001c00303222c4c0bc80f513d50c1e8718b1685d305e44f5419180060642104c72116ed06e61748b66800706e4190852f0006060c183871307521b5c1c180b923f616ec2c9859706a21bcc3bc90491f0e038c2d6833b04123acc5bb4593800606e40c1830725460ea62d4871305b22d6a183c52f00060c1c1168592860f000c2c9852f0372060c0018321060e2d7c5aa9181075205e44f744658d6a2d3a1d4c0af01ee2e8c07b8b53097e14fc37987d324f62d2a0dcc00303720ea42c98713030614ec31d8b590e3611945af82b516b90ea6001859303721c4c29780030b4a47b41a98b1d0ae20ea40ca8149216906e600181b90b2516be9139214837306e41c186d70a5e000c0c182b50de640d482481170b5e0d4c0ba833b05924bda2d7cb5d15a63d140d18b50837316940dc85af0006164a2d8c68b053d16be29d863b03361cf20dcc0030372164e0bc89f4837314bc2d2837506a606e439b8ebd029205b20dcc5a50a5e000c2c986f306ea16cc80e85b104e609ac0a985af037116ce58e867b049d16c65248a731e8a29b22d7c39d0cea356a0dccf750cf206e22d6c53b08ca2dca0c3c3530fb6061a2d4cb790e362dca2d2c0030b2f060c5ad45938006060c23c8b5a8123397c048457196f21c5c5bb452f800613160bf898088f30d4c297424f86ea11e20bad0350706486c1278f1d2429000e0ba8003061703a481a417580063fe481a80bf070649fc09d40b1898a2642001c0b1030605e400140ad86f645f4185926c800705d407a8a4301ea0dd48b2920908ee14d43898f550a76000c144873d0ae220fc3d180fd0b2a0bb405685928b2b12fc513400386ea45947aa80030e6e0a322c9ce470a7d000e1ba91651eaa14ec001417581ea283a058c175030602c4389900502fe161c4aa84a186ea4ab2058c17f200602c41a58954816302c480142578bfa0f02058c17f137225540588375136e26742508f4524fe26c44b382d901fe095a058c3750161163e29781888ae3006c51e452f8a5e0ec40b24565a1c6260a0bac15f02ea3fda137c71f16f1098e131826e8aa3006c5cb90e3145902b636a80ac85f300dc80942a782f22902134c26905f20da20fbc6252031073e36b8383017247ec81a81cf2091079614b836b2612436a0e8c29706861e9c0e88787054d074636887a50f4e1e6c41581f6839f093c43941cd83a207340e781e51ae1073674381cd1b69074676a8d9303a23a0228cc047079510de09a843689f3213c2c74437a47e10da264c5290b290f965a18b95035a2ae21ebc3e52069069e1b0853122a6069a1dfc19714f508de1bd91f8846308c411b436986d21e8210bc745042d0aee0d9916e854703d407b8217a2963c348b840219356008422e899d057643141518f79262e0cac10b89b086571b54291859704910aee22e899d136206a415189b70e2a10b4264425b8e9e0a5210bc21704b50a8e86282a31371096e4db842d12f1085e38a89b68043008422e89aa804326744c889ab042e096c4d88565137205dc4aa81591ef60d744bc809b014602a4004842d0c5200840a88985136e17d4198832b037e103c346931510721e1c1eb898105760a4410f432b8a4a3dec27f80a902d605b40668333033b110c0ce425b9356085c81a9049042a3faa10bc9ab1362085c36e825b12c213e419583be89f3262481a838309f2140e7bc896e89f325847a2871325f9096e4ce821712ce096c264cf7912f1096e3918f44842f26c44ce821712d21324050825b13760cac01084ad9ef225ea12dc99304fe40d48248f790c3e0a3c0c78ddc842f096c4b085ff0142085c4ca8f7912de1464010425b9ef2259c2a884f912f217fc147827f04b602dc25185711bba18a406b90151bbd096e2ff85230daa07641b081951ebe05ac1bd922b01360aac049825b0a121f2c25688090b26140a2a8c72b05c63faa28cc6f70aca26c2216c5190bf60c6c065842c875b0eb42a8823a8b471cec16c45a185f22612278c0a10bfe13c43bb45998a8e165e22184a480430084278c4f10859)) (q (ReplayFast.packedGroup 6 0x4bac140853e813305e451e4059803200440018099054e0b7c23f822b171e14d402c83470601026600c80111fed016600c8011136d006602c809900320954001405981ca0164066817f013203d41b240e580b202641b740cd80b2026400c826f16b50266087817501ca033438984a1013105d606683e1021f03941a780190e26043a072c0cd003216a438980e506a20064087c24b0005039607280cd003216a41eb84c481cb033400c8208819b033400c86950005033600c80cd00060d3c3899150819b47b400c857080b3006438983810005006629d81c7003201640e9409b81ce033408784b10126039202cc0590032071c0bf858880b301640ba8019038e1c4c04d93190821026e00c805906aa1c4c0ba8d4f038e09847af809b229617d40fa83731eea08140de41f583ea0164389835500320dd438041758032071c04cc17909f5016600c81c707c100660e3801900b20e1a00ac0e7021e026400a83ce813303cc073810f00e6026202cc01902ea071c15087130a76075c298917122960f0c07b8f5f0b221a9c0498fb4803305d40e3817f003202442c3401982ea0d4c38980f700b20a84100853122e2452c7af85910d4e08341ba8018840305d41a987131a9e01640e382a10b0a164c90482d9017a1b1c80e83030b0609cc1a18197035a393465286b5040230ba0bac1c706de0e64150871302ea07ec0bc89da83f73ca4144833103f505d60bf817912aa115c1cc83550e26353c0bc81f5016e14f40e382a1144202840ba837524123af451786c7249616fc6fe417586aa482451986c700a64c4c0ba8dd08733071c0bc851486df05e41b7438782fe0d921b7ca0f0e3e290a192c053145d0b8e138827904fa291a0e3d2a30e2614ec0e3856905c605e451e8727141d071e95186d705421c4c1bb880723f602e42dd9049206a038c0e3835522be0f540e7833b04820c847d08eb2838f05e40e342cf85ea0b3a130cb9b0e362e5a104c20916e50806130819703d21b441b5829705ea080436f832486cb16944c842b385662f0a183c0d102d505d60ba89dc8603145c0e442ff82fe26642e3899e858b019c520417b852e05ea021c04309f10afe38a842c856712542794191867a0642153c3530b1d0a7e506843683a7074c89942638ada008212bc0031621085e150800280530fac014410b8a92042a025c04b075507ee1af92f280331b6400c41f1832e374a0e4c80b0dcd066e5d783bb174106461b28da282eb27dc0cb89cc802300440ba80c5032105d681a8174823b047496d4175802205d40cd80f724120aca0cdc01102ea103c26c846b023e0e648bd8191817e01420bac17501ee00420bac179033605d400885c906ea290c0e481f1107220ac0c882a6839314a48fe87370ce6459a0cdc17903363fa40ba81c90a1e07ec2308a1683f714d4261853f0fa63c9c0f8d0e30de628020e4ce5f1481066e0bc8a4282eb004407b81791ef2000c379819b016e125452186d302ea287c4ec89e9172e3e041a1836b0aa207a435a829710721e743638c6a82eb290c0cd8f7900061bcc0ba89db068613c44f54175800614d44e889e313f609e431481e902ea0bfc94c8a088337068c0bc819b0a6a17241ba8f790de605bc50289cf172e277c05d8279070d066e0bc82bf0022149c2de8f79084210ec2e4837505da05bc006800f078a0a7c0cd86d506aa0cec0f9855f0be2114c242843d088e100423d8037034a285a0cdca43147a276c520825713d50646510914913b505ee17a870682eb0cf41d4817b04c5037e19e83a88023004406f82b5076e068c0ba8aff08fe14d47bc8c0d17d2064441987a3166a14fc7a285ac8323452457d41758022037c0d19049022240d405d86f307060edc15a86d70b7a3de4001817508fe14d425f819103360d4c8f6833b01c6485431281fb097e14d42858bfb0a7e1f4c3ec877d0e9a2c3413290190b1a0dac5cb419b897e14d4285853b063e1ab41628468832312fc29a800303f62d1a06fc2170322066c06f8c0d17d23d1457d40df842e3de40c8819b0022037c0e481f1241211fa0f8cacb165e2cdc8a488290de63c9c18341c983062c8206fcc1115fa2fb47a28b3881830dbc1bf86d50a6203041b080e7245607c419d86850392037a10bc01106023de40cd821709ae11fa10bc0030de612fc29b850b0a7e07ec3e98f2721c62e620cdc011032206548bd8f5f06c214c4915809301ce462436a85bd0a76066c06680e50b2e085c337917086df03cc1b78117086a03421b7c0e705cd0c06008819103060c04904917b248e2ea45728b29032a3d145e24301802211fc29a84bf1ef2000c18081fb185d0c06008819108fe3de425f86d50a6246247af819506c2039c9158093033603340a5814701ca01541d9828e8323068c008c1791ef20c042dc8191002228644f285c31e8a0f5c514430182f206441db85b30b920f5c24f4191802202dc0c885b902f2391c50c8a2b0b860284904852d144628947bc89e51e8a28a437987370b7e1b1c704419182f206441b785c88323004472381910de60dd429a816d02220c020c8c4bf0b821bcc0c843a985e60da21b7d209145d0c0625f853f0fa61f1c23480538b7e290a008c5bd002213d4288850b184227c44e985c324120f5c72f8a23145614bc7bc83a906021bcc4fe401182f20dbc1db80111446) (ReplayFast.packedGroup 6 0xc01d417b8cde1cf20bcceb701b636ba0bac0030575048e22e80f381e6048c39187191859048e5df8715178503ce6158c2f0e3a2f0203ec27700f903460018ab480fb0d1c1c7807d074102960018b9080fb13d40e840299ef200a2034c003160900d63a38052805300a407a8b13014a053405280f500521bcc03e80690dba03448cf8b790a7211948a28035107220ac0d181b880d3125405286f3005201f436380f501a20d9c1368b7916ee2d3c29c846500d22dcc38e8629227e20f4420877f0ea200d456d828f03d20cfc091824519ca08c203ec5250dae41241c1811701e601f2068c02901ea2d6a052c02901ea026e0018b6e805300a404d822d01a205d40528015029a068c0bc40a58e262704052417988ba1b7439f828f054a187c4e08ec317ce17f42fd8aee82eb00a40688015013608b40a681750e461c6422e8c2c82eb11d415086dd0d4a1a4422e873f051e0a9476440d18052026c11680d1029a1b741c58bae81a3026c379814d092a00a411682b30d8e0054068410582d605b4077c3272451034615086dd08ea1a94348814d01a23b1c22e82a481a3053422e828e814b1c64607409b80062cfc00180290dba0a8424a80a5070a026c0eb87410de61b1c066916106263b7204dc0a5013600a49518003209204441c282a10de645841c183470dba07f43d2878b063e1ab43e88b90814b000c04d80290dba0a8424a80a501a21c4c0eb82d9163a03dc20d830d02a61a940d980cd04e640746e08e8f24f239aa068c0030052029404d86430dba0a8424a815f026a004407b86a503661bcc36380cd1e3606143b187f101a20a2433886670cee0e74139901d03763c5c7848ed91d1e39ac2c085ab03821752068c24f1d8e054c06d8dc0814b000c715809b800600a436e803b000600a41a386dd0da20a84379823b021e1c4c0c380f70d4a06cc04d801517ea187c7db8d3310524c14870409b800608ec3898b8b1e8a005456f402980522d1c04d814d0de600a415082b500d22c9c19e8b490a9e2c6c5a282f30e3a0da204dc003167e00a604d845d013603bc01480a5006a068c19e8c2f18562c345fd871d09e102960d180a4819f05341e440a581ce0a840348f5f01ee0d8436a8525092a00d40ca922b02d6024c2848597090611ca014c09b029a0a840148bc100d3149407b8f5f23121cd489891710c16452a014c09b0de6053407782b3092a1b1c1508135178203dc7af9189019e039c05280af08be02ac0688307034e0a3c15283571c6e01a4035805f1cb63aa473d8eaf1b0e070c01440cf8de61254363814d056600d414782a5032a05ac70a8147019e361a077c09b01de09b48249035042a02ec08882b50de604143898512820b2e641b381910f4a1df43c587d10d5a48540fb8b0c81df0ad40a68bc08137000c08280ef184a1b5429880f71ebe46240ba8713013505d60018385067a0a8424a86f3019a45840fe87a51e4e006c29c9144821f000c1d64105821e041204dc09b22e1043e0018c25002a068c1b08531245200441ba8737216a05241d14105800608ec8ba80ef080e00ea077c003056a3092048c0030121033600192ce8163000c59f409988ba0062048c3bf15bd01660018c0680a7000c11d401b8006309a00cc003184900465dc8003830605e40088ff91ef2006400d801102fe11e4001837501321b7405e8353021e03bc4d0401982fe2644008cf7901220064008801b019a0d4436e8321017a000c0ba80b10512436402c89eb1402014c7fd83ae816327ac0ba86f30006006400886dd064202f405889c7172e0ebc35a883b0f1e0b3a058c01900221b7419080bd000614d40ba8059020a20ec3c7805380a6280416789c881230334507401b8312006c0488a410312006c048817f003214ec05889511cbe1a541aa8737129a085c00182d9016e0f7c2518943262607c2058c01b0032004405880e58e6e0722058c1890036283c048c091019a05fc4db4091819a0244066817f08ae02644c4847f019a05fc29b805900321434203837b0aca20fc3d180b10a7d006e0bf818900b2006429d801b01ca167c508801125da05fc2cf9209017a272c51f89ed000618a40bd86f3140503960bf80cd01ca26cc25681bd06ea0d4c23c847f02fe0064131837901de269a00dc18903a63fe47bc8a3d00060064008832113d628bc4e4801b10761bcc3c78a010b7e0b3a0e9c34b0312283c0bf80cd0a0605fc066898f00b214ec17583c0839307ec187851c831305d40bf8188838f1b5425e41bda4120a9a0c4c05903120dd4862840702da02fc1c989ba8313016400c8bc5132a0f3400841759486016602c85b6821f14d400c85c681cb05fc4c940cd80320054008405981ca0ad402c409980320624190801080b305fc04c805920090266066834701320a8402c80e5030603dc00c8321081e14d42878a4b0a9a0722072c0591fd1033604c89b700b205e400a85ca8133060c02c80190022264202ccf7900060164396837706aa0a8415791fb0b76457c1ea9049206a073c17080e306423e1c1e982411d6501660bf8099000601648f68019064202f429a80cd015e0b7c1318b8f05fe14fc3ea882b13624bac4db40cd9fee026602c801505d247b400180190de641240889209017a14d404c81791482143c50089c9052e0dac0d682f5059a1e343c9882b0f46)))) (q (q (q (ReplayFast.packedGroup 6 0x4ec04a82ac80af0134127817900ae1bdc0939209029a0b7c1fe417986ea05b416f840c80af4c1c37b81270cea015a095c2df029a3de4130405780ae0d4c0268479218a48a427e920900420dd40b69183029a121c0e580d0824f049c98340578dee01341ba816d025249fc1a5814d06a613fc02b930702f6088a02bc03b009a482423c802105be0d2c8c1814d05060a2414082a704c2014c389829b084e095a01dc6f7009a43141ba834b029a15bc02b804502560a2401d412b86ea01340b684ff06960534983817b0441015e0268375218a15bc01c8057029a013416f82050696085c8c1822b06ea05b4088920908f2008407f824b05ee0a5c1a3869105521e143c584e703f9015e026814d04ca13b41ba90c50ade0b7c1a5805703661a946c280d5007e3782093c34b029a1cf202bc04d029a0994276812703d211e41ba822902da0b7c1a5839d00ae40a4146901d0cee2eea093c04d2412460c18a8b1c80af070c0fa81d108120802026c04d08fe00a41ba805708fe00a402693171352067a02bc41302d901361ba816d08fe00a4093812b20620f64093814d009a01cc01c8053060e1cf2026c31d031e04ac02683d908fe00a409384a700420dd40a6835309d20a7c0bc83a506e22c7433c8673203a015c0d986a505ba2edc7318dfb1e0607fc0fe417988fe00a4093812b094e00840a6804d053e13a41ec867b217642040d986a502f10c760c7812b024e0dd41a9831d1e5219ec3378222863b11fc014812b21020c1c1ec814d00750c1e095804d07b211fc0148127094e00840a684e9053e02fc224813b242a06cc35282e11b5e04fc768419f86ea067c8624303815e2542180c383249e014a17fcfff0de608b2179c17700f907de0fb817703910bae2158361219a3d7a001c00307c9008600180208367000c0d9404980060122174c00317e90b56001916085a3000c91042bb80063a72157c00312e90a9e0018b408547000c5f9428180062c6213bc003169909be0018b8a84db000c5ca426380062eb2130c0031665096e0018c0884ab000c5d2424b80062b5a122c00312fd09060018b568477000c5b84231800626ba116c003135508ae0018ade842f000c583420d80062bca104c00315c108160018af68403000c53741fd8006294a0fdc00314f507de0018a8883eb000c55b41f1800628ea0eec0031439074e0018ab883a3000c55441c9800627120e1c003154507060018b30837b000c4f341b98006307a0d4c0031779069e0018bf68347000c614419580062d0a0c6c003161106260d4931706564312047c08f25cd061e12e8414830b03d4013417588aa3eb20abc16f2316054208cc215209103de07b89bd0142270a07bc09d013e293a077c3272215039e12d831c81af000c591817713cd033e00189ff02ee2e02060c003064502ae03283e28113000c51b8177177101fe00182d080fb000c51b406b905249ec4ef4063805211fc8bd80ef22f1009e00a802908fe008c26e85250a8e009c1db917b22f21cfc19384632451012e70080d51b75009e01184550046005401384591ebe4b248c48086804f00a423f802309ba047c067815a804700a423f804b0046009c031822d03ae03dc001918322c20c4c0d140638096008c0318027805211fc07b8155028e07041cd80270cd606242154027873615fc0dc402380960054014847f0046009c07b800300a61a940d9806b03ae370c06d867902e901ae00180530d820e048b081870626000c0d986a50cf23a7a031c6750e8d009e014847f00d6008e0258015005211fc2988f5f073603dc011802722e245fc2ab80890b15009e011804b1ebe0054013842b0cd6162c21c80d6804f03dc025802322fe19d42c5402381ee012c1cd83610a6200a423f84df004645c48bf8557004d008e014847f09be012c1cd80630e8a19ac2ef8f1f0856008c23786812049018e014847f09be03dc025839b1ebe0054394807d085601fc0a483dd015610ac2198062815710ac1b08531032a42342bd407f805211fc26f80e723123d7c0ad807f02320f64049908d259501f626f85570d4e0634299404b8182054c07b80030156055c06082f100960054014847f0d4a06cc11681d71b863c2c8c1917906c603547038f051de20fdc03e8b9c82af055c22d805282af012c22d87468183000c025802908fe02ac07b83b72306075c8b081a28157012c014847f00d70edc3a0404b805211fc298836101ee03040ab8149009645c48a5917f0aae16440de404b818205240ab80f71ebe039c1b0802908fe012c3a28185254a02ac8bf918322f601ac25c4185802a00a423f819522f5012e00180c102a6055c07b81c306ae1ca42338bd9005211fc02581a4818300a423f8015018245c48a5859101ee155c7af8531030a022620283c3032a024c0444185a2d60a8a060c00301ce00540d38f5f005211fc06083b7230645ec0c3874522c20654055805f0cf60612013c0270a661a9a0e1c02908fe137c07b8f5f03863d7c0739189005211fc03f808f22f5070e0a983db05aa107a0e0c39b22e20d84298802908fe03dc8bf8557037b009c8bb84ee80fb000c5748b6117b601f45c341bb800648c20dcc58b1e8615720d1c0030d4a06cc76d41898d4e11bc34084b6830f000c91741859ca235dc74c81dd01a1060e00192b715c105fe0018bd88077) (ReplayFast.packedGroup 6 0x190c2f48049014a06b4048839d1ce9024617a9140809b013400582ec809b0c2c02b920908ee4a4c0a6804d0e260a240dc920f0035013612180ad107220ac00a80570e260134398872d037201f400c904903f2045c15180f9014d013600d883d0efe4a4c12f814d051206e431480a501a206b494c823880830d5495040239bd6373c864804d0dbe37a200fc127045a00640dc8167004603940dc801902ce008c00a809104be0b4421782c304ba4bc40208fe506fe007a048c1b90032059c01180150252059c0dc801902e2008c00a80c1037200640b38023002a07dc0488285019e01f404f801502ee035c96e80e90352103c35a82cf0f1a1e3c3af883b052a438c13187130a520f42050c0e9081d02460dc801902ce05c416a8023002a18440508221085e024488781b706263a6c74984290381028616a861106be097497880a10586087c0da81ed25ce0c4c17740a18c22010410584c9021902461898dda804705c401180910e6e0d54863409182e2024410080230e6e0534050815f021502860fe8355038602840fd80b70392057475e920906ea0f5c17880cd0d8e31b435981e4812316d40b880b7008a0244011412f825e0822048c73706aa1a540a693131d7a482413981cf083603346ec8dd1035a024413b4171839a1cdc1ba916482cf115c0dc412f82ee276a096c0b104ca01a2094c25502ee0772093c1271ffd047e8c48391099e05aa071c1bb0305011626580450419025e04b847c818b30b48908b96810b021456040bf8ab206aa042caad0d2229c2039c02108aa08b2030c06100e6296455240738bfa17ec527406197f229543008abc808b028404e81dc805f1b540d1401d823e00bc193801d007e0dd407484551aaa074a00ec01d08a2109411f401d805e0ccc08f8073003a14940ce401d805e059c039847109760e0c1bd811f096a031422c8455092203a4042837506660074291844324ad00762a2857308ba03cc7a181d5003900be08f802f065a05b40b78203008a03a405f823108aa1174010806103120d847f640618e7e00ec03040bf88aa14940e98061869e0422022c02f065a047c022844302dd00be017816d040605ba021c3c7109e06c2017c11f08ba11640b6812f005e0ce407484550042022c2f48043062e431401d844303fe06840d28fad008b147c7ca4043823e116422e85e901d2022c0b6802f067211540228f7902de0a3405f8443040a0e7c02181ff13e60602022c11f02da04b4094802f067211540f58061025e05c408f845908ba17a4074808b02de02ec221821503fe011c02281a5089e010c148818903b1010e1cf801c805f047c22a802f0a0e114408f8459000e1c4c06380bf08ba140436a86d701d200840b680f321be151c10283a507463d8c8df828d0086124c0d0402f823e11540b7816d08b202fc10281f501c600ba0d0c173142d038e08f85a302de15bc0b691831ef203a422181ff01c614247ca839500860684045856b0bd206941568bbb1539038e0b6833b09fa150c25983a3055a038a0eccaa115362a7c52f831b152500be08f845502de05b405f820503ea3de4017854308ba1c02017c11f08aa05bc0b680bf040a07d422c8f7901d20084111845d04620e740ec8bf9042e1514045802f05c606020ecc11f08aa05bc0b680bf040a07d40ec822304621c4c11542318b32047a115c11f02de05b405f820508ba02dc7bc80e9004205cc4ed84cb0c3e1674702839d1bba099413c89e88447047c7bc83a3073e1cec146421d82e6288210bc1731429081629282152455080e08f9215017212bc22185430af107d60fa811e83ff150425241d9823e07640c481f581d211540e9cfed0041074651e8177177d06f60de8173055d047e08f80e9012906360f881730461025604a81730459047e3d580e9a41203a426e81d081d345ec379811f24123eac03980e9007206320e8c1d10047008c04441d181d245ea0e6c0f50111070612a81c1066a09ba0e5c34502ba07a404e879b0eba0a520d9c2e504a21c420d1c6d701e6001a0c9c1931d9d065e0cb8a8c833f0c1417e8b82832f0c1417d8a7e831b0c4c0ad4181a61a060475583f91d5906061f783f11d6105ee27982b3176905e61de9214829b3de4058413b814a0bd404d412b80d2065c04d412782e60252085c03b0391025601d807c809b35ac8aa8e2f21fa0732025cd4f061a0ca411b403b86ea013493f92092102013401d91ed029a012c02b835306ea05b427f8129241211e416f90c50696460c2b78427008a06cc3528467088e11240c084ab021612341ce80951b2a03546f440958576034201dc14d0096015c389835306ea01340b684ff02ca140401d920908f2008416f927f218a0d2c8c1826d0346096c14d823b012a42040e98075043a09cc934819480af0b64029404b8076013486280bb069611e48c18375029a0d4c0258053074a47b48a8825f034e09b40c681a3032a000c1b581e9046a080a025c47900760d2c0a6871300ae049c8f682e90c3e013416f837524fe43141a5814d017e15bc01c83b10276012a093c1a7031a3d140d1404b83661a940254057a18a053406380b080770134862803b007215f201dc03b009a482423c802106ea49fc862834b230605341a98057024e0e8c389812b017e04ec06382a705020a6c12b4127873a014c8a880b0812b)) (q (ReplayFast.packedGroup 6 0x12400a852500c50026024805d0066018400480ff01860d646aa8525004200ec026805b015248a405a82ab014605bc04983330949017600480c3031900ce00483591aaa03b401d80ff018600cc02e804d051500ce01d803280b727cc803824c80130134024901d004200ec03080a900120df415a903507060a4c30f8319021606cc7bc89f300b50026026803b00123de44f94009809a01240548525001248a40b180968013013402480a900c21494010803b202209340ed800924560a2c9648b6d062204cc98184d5014502a62928104812f037405480490a4a151c06e8097015e076a04bcd55065a0c9c29281db02a2025c79d40af8a4a151c08084590892111c00e84ea815301246aa8327015214940ed8f5f00c200ec2a28e49015e111c00740af88b20122054cf9f09020432051c0a31d2e05046bb40a3827e050c6be4061856e05ac02f908080b70bbc0308e9a8093012401d818502fa01ca026c04d015e00ec00a8fff004101360c780c7002a02bc010817d00ea3dec05180a906ba05441c1803b002a060c0ac8009015e0c5c0268d77052208440e281931b2e05ec02d84db09aa05ac6a8849122c6362c0958d6883271b1c8b4857309b642dc5dd418f80760054057802102fa2a32063c35d00760024063418d80760c5a0c1c59b056e05aa0b4c17302fa2822075c0e90de603ac81a413ba18a40d480881bf0e7d04b63898543045d04ae1658562820f369c0af8ee281f73be477581251b6d039e03f8ab081cb041c91d40e395822b0c38c8a8c81b7039c5d340d38016006204ec09d03d2099c1a440718d8e03346f1405d80ba0b9c03882aa818f034c22c82d1018e0b4407181eb04be094a06cc0d901b6126c24e8e2081b7383470540d99c4a38a424c8e0e81a7026418b809901b6008403b80e50256034c06c8d4b01f603441bf832e81f7117406d825f05a2038c07d846681b7026422a830301c5036606d80d91a8d039604c804c814f0394053412b8132022a053c0a71b35045608a8e1d1c42047c7134115822a386c0ae8e22822b04540948e1e822304446fc8df5022a37c2088c1111bde047c6f94111825205746f64029805211fa067c25f13e6491415892668133026422e80cf1ef20342075c3830582116422485af0bc103462a7807a819f3de40b48099262e04440c49209017a0dd412f92930de63de41a884c1073e0e94178871301a2033c13e8b4481a309ac1388b7314fa0fec55f40999ef2026400182d081333de4096407f94fe1ad4561404b82f605dc192402381d6008c766849d1da5008e24c8192803f115c03f818308ba0a2401d84cb016e0a1c0959209003e02640258023072e073c20d80cd00d219cc1634099803e060c22e814d0512034200fc12b08ba0a1c321801f01321cdc025412b88ba025203fc45d051201fa068c7131e8a01a2011c0d1025604ec011407f80fe02520c0c5250301060e22e82a2830300a4896847e82ff151497e4171982e0584558416985c6033c13a8b0a82cf126c6e3407b82ce01ec1388a5c82cf01ec545402d87ea00b20b0c5d10059057e1fb802c82bb0fcc016407980f200b20abc4c7005904f61f8802c825f0fbc016412987da00b2092c3eb0059047e1f4802c822b0f9c016410f87f200b204ac0950f5504360808156821704d409e4027870a009a073cbfd0e322fea072c4cd0059035e08a8499092e38da064ce1701923792056ce33022a126c757407780ee00b203fc0f501ae04bc06b80ad0016035c03f81291e8a1c4c005830103ad035e187806901ae4a4c861814c81af190c07280d705450396379801e81af0d3c75e87131e8a053203dc27b00f5033e2bb8a6280f709f41358b24809f1c4c029404d809a067c2d08990809b065c4ae404180f600b2007c1a50059002e36e804d0016007c3218095021e2542005c00b04520532005c37b0532013436a800b0612254415c82ea80171b541ad921303ce0dec8c1804d019e003c005918912a206f402790bb06e201040c6825f0e2611dc0dc8539095202ec8188168819f0dec0b7812502d90136379804d029902b67bc80d6809b03d404482290dba007c321804d051a4a4a053c3bb005900ce1488159052500b601680a7174100b60168bdd08ba05fa016c17f005a06245f1402d805a2f940bf87150076285c0b989970de648245c48bd521c620e441581f908aa2f22016c17f014e2e84399802d04be1de45758279019e2f72016c17f014e2e840168a1700662f8c39980ad15d602740678bdd0bfa05cc4cb89c122b62f3c0738b62819f029c0cc40ad82fe029c5d090c501764c5c0888fb10c4a083c356873307060d4487d83a3165a0bc41708a9d05a62e22053c38502fa05dc4cb8185142d015e29186d5084e047c0e3852b0896113400e404980760042001c0d10de63de405680a70092015c904847706ea0054389816d0222029414b82f508a608f40d3819503e2000c04f851b06d60d14166878d01831d7c0b040ada06a41241ba804d015a045c16484490e2102b60248057209240d4026818f06ea0d440f782ed0102114c824903503661cb439892090892111c388922724e21864056839f0442492c2a540ad873a081c5dd40a7809a026a048cf7904ad0126026809b00ae48243798f7904e602c4135804903720a240ef86c7019a28e4052404984d6) (ReplayFast.packedGroup 6 0x7c04081450519003e00b800f24120034014808f2189003e904800d02a6023423b8011000e443400986f3001d004e90480291e41003e02e801f0c3e016c90486c70132378c6ee80c5044e0092006c0c90026003c00880990019003e00b800f000a0044069400f802203240098099001d004e00880450192002c00980710149004e00b80c900163e2c0029209005202c402c839d02b614647d68047017e11b4013801300a202cc00d812100da086c07340c9803e0322061c03b003e014c06189b102fa2efa049c005007e13fc0494005865a0012064c0110bd100b601680c9042637ca064c49702cd00b66e58dfd093237da013c02d004d006e4d6801b025e032205ac0cb022901fe5108177174d01be03780fa801313ac0428073001201e41bb80b5218900260048fec80f3036c04280d700fe01e4045800900e605cc7f680ad1482007c2f48a3d02c21c540298db881b702144dc81730012290a06bc95d02e600244e4407980ee01e44ae40d39f5a10fc247406f820e047c09e8d9e80ab1224052402d805a369c0948db6805b04bc0878ef8801b00b402a812f001901566bd81291afd0006038846b0001012e0258efb1dca057c6d4404b8096047c09e8da08003034c2848059065a0002025cdb9024a3bb2024c0290de6012a003c66f000d00b67588d7d027a3aaa013cdb11e0204f477a4019948605dc5e1400f804e3a9c758802d1afd001e0038039214a03a423b8f790de617a402987130016091c223843f205a05ac86280d3022e046c1488561029203f44cd8a7114fe034456180df1519001e01c804900a61c4c0038021001e429403b85e9001600642238f79218a0a4402a401982ae04e40ae81711f1e354a007c021007217a402480530e26001c00c8dab0272003c6ab4019804204dc00c800fa14a002c0378447001d00e67748039248a05aa043c08702a601f498f917a810f00e40434097803e17a2043c011010d000e04b8002809b013400140d58246000a069c12d000502a60548002819b04ec00140c781d6000a061c181000502d60bf80028163078400140af883a000a02bc057000502b60c48002814b05d400140a3a27a000a04ec2490005026e86f8002812b407c00140919f62000a044c4d500050216271800280ff1384001407d89ba000a03ac4db000501c628f800280d3139400140618e56000a02ec7390005016e399800280b3151c00140538a8a000a024c543000501062a08002807f149400140378a46000a01ac5210005009e0138ea502be35f2013c10f02ba35e2012cc2f0d6a2e6200bc4550005001600185050a02141c0138001800600dc00080050a8a0ccc01283a50746412c00380170dae1b540308f07237e05cc02089c8804b00dc0008005007d005e00b80370002001419980252496000c36a84e30d4a001c0aa8c4f18820e342a64025800615141998024802f000c01b8001000a151436c8501002e44b4271801f005e13446a780790daa1a9436b808501ce350200bc003006e000400280070daa1b5c00b802108c63c1a00bc037000201dc002c00309ca13840844001800600dc2a286d90dae000427284db083213841ff845b082e117c2058021000a0dc4821801718a205cc19240178daa02f436b801700ea01fa00bc13701ca3282002c2a10daa1b5c07980490465000600f80030002005c003854506661b5436b802f0746459415c8f07000e1b5403b80351892313c24481af000a312a020c04118920584027c1731479000600b85e90006001c01b854500020ce419986d50dae118c3368679043e0e9407180b701b601e42658c34806b00bc03b8035008b111c8624017a10e00dc0008337002e412c15e815509164aa201bc0370542011400185450466001c20c83ff082e102c024cc531a3234bc1d38d0a808b000c36a86d70076048a01fc00308ba00ba01bc037066614140864037800614040b2803f0a8a06048048552806b3114624811f1885009e2a384590259007e22e8002803736440948d8c8033050471f401188b2000a007cf8f2145002e20f800e8007002c02d801f009201f40b9822d0006026402e920906ea006406686c70022020c22b8037008a378a00cc00b23da016a008c07d02e608b402d920900ba000c04c800b003e03343638d8701aa378c22b80b6801b043c756400b801600ec02e800b00a600443968355012a000c00680b7008a026401382a1011215d4038401180160254001800d016e011404c861f05d202246ee400d80220034013807d00160254001806900ba016400d80a50da60a5c1b681cb0299004603e800b012a000c029804f002206e2006c053012a013c03e800b0006009c15081b9001a00463968019002201a2006c4210006180c39e835506ea3de4176816f02da10ec00683c5023a0cec0f9855f0c1212147b28453088e11ec20082f9001d00467bc809d0161002e0058010804f009c36e8035024e01cc048800301ea01f40a6804f004e06e404e80688123009c0058127009e06e412082450006092c04d807d013a024204dc00b00760902013c0d30135002e02983850e8e049c116800b004e0bca04bc1192069024e21884a48113053400f90c280c71124223801c80c3007c1d2405d85fe00ec03e81730de601ca02dc00901110136399926480130024024403381ae02b2004c4550012))) (q (q (ReplayFast.packedGroup 5 0xe7bc89e302ee2c7a000c017000600340108001043a005c001800d004205cc00f8017000600340108001147a00b45208f79218a00164f580bb053a003c31280908007007c00b80011ef203440018011000a04d407480130de603f401481d100fe001c5078a0113ea064406f87a7148620ac03082c4800f03a409a80291ef2027c0bb8b2716b60d140038061048e00e45e083b90011001e1a2809f0a362f0c90780c1107100160008fee8007005c000801103ea3fbc00f802b00b2000c39f8005088610fc8088031012e0022002c0050a12001c0708472800f007c0158059000e15647da83c70bd200cc22380088007001481a90490886112408b81788003004400b8001005e022a000c041005e0084000847f02ae01dc0818f79000600ec01780210186009402984d302fa2f045d38b27057e2f0a001c01f007603446be817d051e2d6c00180af1786044c5c14001800210fc220801c808300bc008808b0022005c020802f004201dc7d6817d00762ebc0538ba68083005400b8041005e008401d817d175d0106008802b002e3eb4017802100ee00ec04580a702fa2e9a01ec0790145005600f80148073007c0634033803e0332018c0370085004e0098058805f00340c2402d815a3fb2015c01309d5005603a80148053103c013c00d00e50056009808b0076014c00a842301e6015401d802f007e08642f4804a802b02248c48f5f22d6024c02b80a88017005400984eb0912002600480390015009602985a68047014c00f80f309a6004c7f740098026002200dc0632189004e0a58069012e004a00ac44500a60052009c00d00fa004c03486f3209205ac8ff816d00921b1c2238327066201bc029804100d20214006801f05b606bc78282251ee20a3c15280f31d95004e0a78012802b00c40298041087e1114098870a8027005c0b5816d064e004c01f80152451004e8ff816b02da41243798013001a00440508007001a125402486c7011e0cc4193800d003e054c14885e9243e0ac406780ef1bc6062c07b4013a3fe003400f829102a6021c379904902da05ac90f83270662004c04a85e9019e0ac436381e3031629fa009c16b00be1bcc824800d02a6021c207804121de100c363800d003e0a440118033071201ea006c00d00a6007c7bc82591d89003e4f58a2114820c6c521400d813a004400780170019003e16b800e801b004c878800c802700349048029030e02f4009802500360194877800c804b0034904803d0796155405f80ab028e00b406580d88037045406581108027003c904800d0052054c04880b1009a11140788071006a0d4405b80130056044422480b48027) (ReplayFast.packedGroup 3 0x8740038001006a000c0068021007e00dc0b990c5000a2902003c01f0006000401f8035001a013c0104003803e000c000803f03a1000e0008035000e05f4010827f02ee000c038803f006e00645138a411ef20e0c37989eb0106280474880f913e9001e0008071007e00dc01a80070ab6283c5e0834d076a00440cd4007806a2e9a001c001006a001c0be802102ee00fc7bc80e90de6103c00983410012000c4fd82691385004e000803f006e2902004c17700ce0afc0354007800200dc01a8f79002600845d380e90de6002420780071781004e01f803502d205cc004c03f006e284415f89e0800f0afc0fc927d1629)) (q (ReplayFast.packedGroup 2 0x2e4007400780120054003400980021c4c0518007803607d2002c0010e26026c00b80010e26001400392fb1845001e00280270012001c0b9800280130004389803c800f00147bc8027218a02b405d8173001d00160008713002201c402c8023012e002a001c01f147900067bc8001006a000c0068021007e) (ReplayFast.packedGroup 1 0x3800500021c4c008802b00b200dc001800d0b4e0352001c0010e26001400380110056016401f8f79006e005c0398fef02e6431400180bb0892))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27721 : (runProg 6 (evenMask 217) (s27721,get4 s27721 0) p27721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h74 h79 h80 h84 h103 h104 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s27721 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3821,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1117,(R (R Z5135 u60 60) u124 124),Z1117,Z1117⟩,⟨(R u104 Z1850 104),Z5841,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2754,Z7028,Z2754,Z2754⟩⟩,⟨⟨Z182,Z4186,Z182,Z182⟩,⟨Z1223,(R Z5361 u84 84),Z1223,Z1223⟩,⟨(R u74 Z2171 74),Z6152,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u113 Z2921 113),Z7583,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z503 74),Z4602,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1425,(R (R Z5496 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u109 Z2316 109),Z6548,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3233,Z7821,Z3233,Z3233⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4988 u60 60) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1594 93),Z5658,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),Z6824,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3857,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1144,(R (R Z5162 u60 60) u124 124),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5864,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2785,Z7138,Z2785,Z2785⟩⟩,⟨⟨(R u8 Z263 8),(R (R (R Z4301 u60 60) u84 84) u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1307,(R Z5381 u84 84),Z1307,Z1307⟩,⟨Z2217,Z6288,Z2217,Z2217⟩,⟨(R Z2993 u124 124),Z7641,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z546,Z4694,Z546,Z546⟩,⟨(R u29 Z1474 29),Z5535,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),Z6644,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3278⟩,⟨⟨Z926,(R (R Z5039 u60 60) u124 124),Z926,Z926⟩,⟨Z1654,(R (R Z5714 u60 60) u124 124),Z1654,Z1654⟩,⟨(R u49 Z2577 49),Z6847,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1177,(R (R Z5190 u60 60) u124 124),Z1177,Z1177⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5988,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2835,Z7390,Z2835,Z2835⟩⟩,⟨⟨(R u103 Z342 103),Z4364,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1362,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1362,Z1362⟩,⟨Z2246,Z6408,Z2246,Z2246⟩,⟨Z3044,Z7680,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z583 16),Z4732,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1504 29),Z5579,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u104 Z2472 104),Z6704,(R u104 Z2472 104),(R u104 Z2472 104)⟩,(R Z3313 u124 124)⟩,⟨⟨Z991,(R Z5078 u84 84),Z991,Z991⟩,⟨Z1736,(R (R Z5750 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2615 113),Z6881,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1202,(R Z5335 u84 84),Z1202,Z1202⟩,⟨(R u104 Z2068 104),Z6076,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u104 Z2869 104),Z7546,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4504 u60 60) u124 124),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1396,Z5459,Z1396,Z1396⟩,⟨Z2279,Z6480,Z2279,Z2279⟩,⟨Z3175,Z7735,Z3175,Z3175⟩⟩,⟨⟨(R Z696 u10 10),Z4955,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u93 Z1536 93),Z5612,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2512 113),Z6800,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3456⟩,⟨⟨Z1007,Z5104,Z1007,Z1007⟩,⟨(R u103 Z1809 103),Z5785,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2675 u124 124),Z6979,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3827,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1125,Z5139,Z1125,Z1125⟩,⟨Z1854,Z5846,Z1854,Z1854⟩,⟨Z2768,Z7036,Z2768,Z2768⟩⟩,⟨⟨(R Z191 u84 84),(R Z4266 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1242,(R Z5368 u84 84),Z1242,Z1242⟩,⟨(R u74 Z2177 74),Z6168,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u113 Z2934 113),Z7622,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4612 u60 60) u124 124),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1440,Z5502,Z1440,Z1440⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6564,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3242,Z7840,Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5003,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1623 16),(R (R Z5669 u60 60) u124 124),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2549 113),Z6828,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3566⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z1148,Z5176,Z1148,Z1148⟩,⟨Z1943,Z5868,Z1943,Z1943⟩,⟨Z2796,Z7156,Z2796,Z2796⟩⟩,⟨⟨Z290,(R Z4305 u84 84),Z290,Z290⟩,⟨(R Z1330 u10 10),(R Z5398 u84 84),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2224,Z6356,Z2224,Z2224⟩,⟨Z2997,Z7650,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z551 79),Z4704,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1485 93),Z5541,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z6660,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3292⟩,⟨⟨(R Z932 u84 84),Z5047,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1658 u80 80),Z5724,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2587 49),Z6855,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4058 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,(R Z5314 u84 84),Z1182,Z1182⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6008,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2844,Z7495,Z2844,Z2844⟩⟩,⟨⟨(R u8 Z354 8),Z4378,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1375,Z5421,Z1375,Z1375⟩,⟨Z2253,Z6428,Z2253,Z2253⟩,⟨(R Z3049 u124 124),Z7686,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u74 Z594 74),Z4909,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u29 Z1508 29),(R (R Z5585 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z6726,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3318⟩,⟨⟨Z995,(R (R (R Z5085 u60 60) u84 84) u124 124),Z995,Z995⟩,⟨Z1760,(R (R Z5758 u60 60) u124 124),Z1760,Z1760⟩,⟨Z2628,Z6925,Z2628,Z2628⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1206,(R Z5340 u84 84),Z1206,Z1206⟩,⟨(R u45 Z2084 45),Z6092,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u104 Z2876 104),Z7560,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u74 Z488 74),Z4538,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1408,Z5468,Z1408,Z1408⟩,⟨(R Z2291 u124 124),Z6492,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3182,Z7753,Z3182,Z3182⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4964,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1557 29),Z5623,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2516 113),Z6807,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3493⟩,⟨⟨(R u29 Z1044 29),Z5111,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,(R (R Z5799 u60 60) u124 124),Z1821,Z1821⟩,⟨(R (R Z2679 u84 84) u124 124),Z6989,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3843,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1133,Z5146,Z1133,Z1133⟩,⟨Z1858,Z5852,Z1858,Z1858⟩,⟨Z2775,Z7111,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z226 65),(R Z4276 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5372 u84 84),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u74 Z2182 74),Z6252,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2965,Z7632,Z2965,Z2965⟩⟩,⟨⟨Z512,Z4649,Z512,Z512⟩,⟨(R Z1460 u84 84),Z5516,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2333 45),Z6584,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3263 u111 111),Z7846,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5009 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1637,(R (R Z5699 u60 60) u124 124),Z1637,Z1637⟩,⟨(R u113 Z2553 113),Z6833,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1160,Z5181,Z1160,Z1160⟩,⟨(R u104 Z1954 104),Z5874,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2817,Z7332,Z2817,Z2817⟩⟩,⟨⟨(R Z294 u72 72),Z4326,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1344,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1344,Z1344⟩,⟨Z2235,Z6376,Z2235,Z2235⟩,⟨Z3012,Z7667,Z3012,Z3012⟩⟩,⟨⟨Z558,(R (R Z4712 u60 60) u124 124),Z558,Z558⟩,⟨(R u93 Z1490 93),Z5554,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2365 109),Z6676,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3299⟩,⟨⟨Z959,(R (R Z5051 u60 60) u124 124),Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5739,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),Z6867,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1193,(R Z5320 u84 84),Z1193,Z1193⟩,⟨(R (R u103 Z2029 103) u111 111),Z6024,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2851,Z7501,Z2851,Z2851⟩⟩,⟨⟨(R u8 Z359 8),Z4406,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1383,(R (R Z5428 u60 60) u124 124),Z1383,Z1383⟩,⟨(R Z2266 u60 60),Z6444,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7715,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z601,Z4916,Z601,Z601⟩,⟨(R u93 Z1528 93),Z5599,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2502 49),Z6768,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3339⟩,⟨⟨Z999,Z5093,Z999,Z999⟩,⟨Z1765,Z5772,Z1765,Z1765⟩,⟨Z2647,Z6957,Z2647,Z2647⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4166,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1211 8),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 Z2122 109),Z6100,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2881,Z7569,Z2881,Z2881⟩⟩,⟨⟨(R u74 Z495 74),Z4556,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1413,Z5475,Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6512,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3207,Z7767,Z3207,Z3207⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4969,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1580 93),Z5646,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z6813,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3505⟩,⟨⟨(R u93 Z1082 93),Z5120,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z5807,Z1828,Z1828⟩,⟨(R u113 Z2714 113),Z6995,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3853,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1138,Z5158,Z1138,Z1138⟩,⟨(R u104 Z1862 104),Z5859,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2781,Z7121,Z2781,Z2781⟩⟩,⟨⟨(R Z244 u77 77),(R Z4297 u84 84),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1281 93),(R Z5377 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,Z6272,Z2198,Z2198⟩,⟨(R Z2972 u60 60),Z7637,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z542,(R (R Z4664 u60 60) u124 124),Z542,Z542⟩,⟨(R (R Z1465 u84 84) u124 124),Z5527,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2337 45),Z6600,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3268,Z7851,Z3268,Z3268⟩⟩,⟨⟨Z905,Z5022,Z905,Z905⟩,⟨Z1645,(R (R Z5705 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u113 Z2557 113),Z6839,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3882,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1171,Z5185,Z1171,Z1171⟩,⟨(R u104 Z1966 104),Z5968,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2822,Z7344,Z2822,Z2822⟩⟩,⟨⟨(R Z299 u72 72),Z4356,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u74 Z1349 74),(R Z5411 u84 84),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2240 u111 111),Z6392,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3037,Z7671,Z3037,Z3037⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4722 u60 60) u124 124),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1497 93),Z5571,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z6688,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3306⟩,⟨⟨(R Z985 u84 84),(R (R Z5055 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1712,(R (R Z5744 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2605 113),Z6873,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4114,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1198,(R Z5325 u84 84),Z1198,Z1198⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6052,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R Z2864 u40 40),Z7509,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z4418,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1389,Z5439,Z1389,Z1389⟩,⟨Z2272,Z6460,Z2272,Z2272⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7730,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z611,Z4920,Z611,Z611⟩,⟨(R u93 Z1532 93),Z5604,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),Z6793,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3359⟩,⟨⟨Z1003,Z5098,Z1003,Z1003⟩,⟨(R Z1791 u39 39),(R (R Z5780 u60 60) u124 124),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2652 u60 60),Z6969,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3761⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4176,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u8 Z1217 8),(R Z5357 u84 84),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z2159 u10 10),Z6132,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u104 Z2885 104),Z7575,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u74 Z499 74),(R (R Z4578 u60 60) u124 124),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1418,Z5490,Z1418,Z1418⟩,⟨(R u45 Z2305 45),Z6528,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3216,Z7785,Z3216,Z3216⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R Z4976 u60 60) u124 124),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1590 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z6819,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3530⟩,⟨⟨Z1107,Z5127,Z1107,Z1107⟩,⟨Z1838,(R (R Z5811 u60 60) u124 124),Z1838,Z1838⟩,⟨Z2743,Z7016,Z2743,Z2743⟩,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1119,Z5136,Z1119,Z1119⟩,⟨(R u104 Z1851 104),Z5842,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2757,Z7029,Z2757,Z2757⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R Z4254 u84 84),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1229,(R Z5362 u84 84),Z1229,Z1229⟩,⟨Z2174,Z6156,Z2174,Z2174⟩,⟨(R u113 Z2927 113),Z7587,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z504 74),Z4606,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1427,Z5499,Z1427,Z1427⟩,⟨(R u109 Z2322 109),Z6552,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3234,Z7824,Z3234,Z3234⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4991,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z5660 u60 60) u124 124),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2530 49),Z6825,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1145,Z5172,Z1145,Z1145⟩,⟨(R u109 Z1906 109),Z5865,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2786,Z7139,Z2786,Z2786⟩⟩,⟨⟨Z281,(R (R (R Z4302 u60 60) u84 84) u124 124),Z281,Z281⟩,⟨Z1322,(R Z5385 u84 84),Z1322,Z1322⟩,⟨Z2218,Z6292,Z2218,Z2218⟩,⟨(R Z2994 u124 124),Z7642,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z547,Z4696,Z547,Z547⟩,⟨(R u29 Z1477 29),Z5537,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),Z6648,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3279⟩,⟨⟨Z927,Z5040,Z927,Z927⟩,⟨(R Z1655 u80 80),Z5718,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2578 49),Z6849,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3958,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1179,(R (R Z5191 u60 60) u124 124),Z1179,Z1179⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5992,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2840,Z7489,Z2840,Z2840⟩⟩,⟨⟨(R u79 Z343 79),Z4366,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1368,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1368,Z1368⟩,⟨Z2247,Z6412,Z2247,Z2247⟩,⟨(R Z3046 u124 124),Z7681,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 Z584 16),(R Z4905 u84 84),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1505 29),Z5580,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u104 Z2475 104),Z6708,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3314⟩,⟨⟨Z992,(R Z5079 u84 84),Z992,Z992⟩,⟨Z1749,(R (R Z5751 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2616 113),Z6882,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4134,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1203,Z1203⟩,⟨(R u104 Z2070 104),Z6080,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u104 Z2872 104),Z7549,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4518,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,Z5460,Z1402,Z1402⟩,⟨Z2281,Z6484,Z2281,Z2281⟩,⟨Z3176,Z7739,Z3176,Z3176⟩⟩,⟨⟨(R u74 Z714 74),Z4961,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1553,(R (R Z5614 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2513 113),Z6803,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3473⟩,⟨⟨Z1008,Z5106,Z1008,Z1008⟩,⟨Z1815,(R (R Z5786 u60 60) u124 124),Z1815,Z1815⟩,⟨(R (R Z2676 u84 84) u124 124),Z6980,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,Z5141,Z1127,Z1127⟩,⟨(R u104 Z1855 104),(R (R Z5847 u60 60) u124 124),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2771,Z7059,Z2771,Z2771⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4272 u84 84),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5369 u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u74 Z2178 74),Z6240,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u113 Z2939 113),Z7625,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z509 74),Z4614,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1442,(R (R Z5503 u60 60) u124 124),Z1442,Z1442⟩,⟨(R u45 Z2330 45),Z6568,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3258 u111 111),Z7841,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5006,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1624,Z5675,Z1624,Z1624⟩,⟨(R u113 Z2550 113),Z6829,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1154,Z5177,Z1154,Z1154⟩,⟨(R Z1947 u40 40),(R (R Z5869 u60 60) u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2809,Z7165,Z2809,Z2809⟩⟩,⟨⟨Z291,(R Z4308 u84 84),Z291,Z291⟩,⟨Z1335,(R Z5399 u84 84),Z1335,Z1335⟩,⟨Z2225,Z6360,Z2225,Z2225⟩,⟨(R Z2998 u124 124),Z7653,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4708,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1486 93),Z5544,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),Z6664,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3293⟩,⟨⟨(R Z933 u84 84),(R (R Z5048 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1659,Z5732,Z1659,Z1659⟩,⟨(R u49 Z2588 49),Z6863,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3620⟩⟩,⟨⟨⟨Z88,(R Z4060 u84 84),Z88,Z88⟩,⟨Z1184,(R Z5316 u84 84),Z1184,Z1184⟩,⟨(R u103 Z2016 103),Z6012,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2845,Z7498,Z2845,Z2845⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4384,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1380,Z5424,Z1380,Z1380⟩,⟨Z2255,Z6432,Z2255,Z2255⟩,⟨(R Z3050 u124 124),Z7687,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u74 Z595 74),Z4911,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u29 Z1509 29),Z5587,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),Z6737,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3333⟩,⟨⟨Z996,(R Z5086 u84 84),Z996,Z996⟩,⟨Z1761,Z5760,Z1761,Z1761⟩,⟨Z2638,Z6930,Z2638,Z2638⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4152,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1207 8),(R Z5342 u84 84),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u109 Z2110 109),Z6093,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2877,Z7564,Z2877,Z2877⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4542 u60 60) u124 124),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1409,(R (R Z5470 u60 60) u124 124),Z1409,Z1409⟩,⟨(R Z2292 u124 124),Z6496,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3183,Z7757,Z3183,Z3183⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4965,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1564 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6809,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3495⟩,⟨⟨(R u93 Z1070 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,Z5800,Z1822,Z1822⟩,⟨(R (R Z2680 u84 84) u124 124),Z6991,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3847,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1134,Z5147,Z1134,Z1134⟩,⟨Z1859,Z5853,Z1859,Z1859⟩,⟨Z2776,Z7113,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z227 65),(R Z4278 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5373 u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2183,Z6256,Z2183,Z2183⟩,⟨(R Z2967 u60 60),Z7633,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z522,Z4652,Z522,Z522⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5518 u60 60) u124 124),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2334 45),Z6588,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3264,Z7847,Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5010,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,Z5700,Z1639,Z1639⟩,⟨(R u113 Z2554 113),Z6834,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1167,Z5182,Z1167,Z1167⟩,⟨Z1960,Z5930,Z1960,Z1960⟩,⟨(R u103 Z2819 103),Z7334,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z295 u72 72),Z4332,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u74 Z1345 74),(R Z5408 u84 84),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R Z2236 u111 111),Z6380,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3017,Z7668,Z3017,Z3017⟩⟩,⟨⟨Z562,Z4714,Z562,Z562⟩,⟨(R u93 Z1492 93),Z5567,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2381,Z6677,Z2381,Z2381⟩,Z3300⟩,⟨⟨Z960,Z5052,Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5740 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),Z6868,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4104,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1195,(R Z5322 u84 84),Z1195,Z1195⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6028,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2853,Z7503,Z2853,Z2853⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z4410 u60 60) u124 124),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1384,Z5432,Z1384,Z1384⟩,⟨(R Z2268 u60 60),Z6448,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7716,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u74 Z605 74),Z4917,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u93 Z1529 93),Z5601,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),Z6769,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3351⟩,⟨⟨Z1000,Z5095,Z1000,Z1000⟩,⟨(R Z1786 u39 39),Z5775,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2649 u60 60),Z6958,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3758⟩⟩,⟨⟨⟨Z141,Z4170,Z141,Z141⟩,⟨Z1212,(R Z5350 u84 84),Z1212,Z1212⟩,⟨Z2133,Z6108,Z2133,Z2133⟩,⟨(R u104 Z2882 104),Z7571,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u74 Z496 74),Z4564,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1414,Z5476,Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z6516,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3208,Z7776,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4972,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1581 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,Z6815,Z2522,Z2522⟩,Z3506⟩,⟨⟨Z1091,Z5122,Z1091,Z1091⟩,⟨Z1832,(R (R Z5808 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2720 113),Z7002,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1140,Z5159,Z1140,Z1140⟩,⟨(R u104 Z1863 104),(R (R Z5860 u60 60) u124 124),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2782,Z7128,Z2782,Z2782⟩⟩,⟨⟨Z247,(R Z4298 u84 84),Z247,Z247⟩,⟨(R u93 Z1286 93),(R Z5378 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,Z6276,Z2199,Z2199⟩,⟨Z2979,Z7638,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z543 79),Z4680,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u29 Z1468 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),Z6632,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3272,Z7852,Z3272,Z3272⟩⟩,⟨⟨Z906,Z5024,Z906,Z906⟩,⟨Z1647,(R (R Z5706 u60 60) u124 124),Z1647,Z1647⟩,⟨(R u113 Z2558 113),Z6841,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1172,Z5186,Z1172,Z1172⟩,⟨Z1969,Z5976,Z1969,Z1969⟩,⟨(R u103 Z2823 103),Z7346,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z300,(R (R Z4358 u60 60) u124 124),Z300,Z300⟩,⟨(R u74 Z1353 74),(R (R (R Z5412 u60 60) u84 84) u124 124),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2241 u111 111),Z6396,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3038,Z7673,Z3038,Z3038⟩⟩,⟨⟨Z573,(R (R Z4724 u60 60) u124 124),Z573,Z573⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5574 u60 60) u124 124),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2435,Z6692,Z2435,Z2435⟩,Z3310⟩,⟨⟨(R Z986 u84 84),Z5056,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1723,Z5745,Z1723,Z1723⟩,⟨(R u113 Z2612 113),Z6875,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4118,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1199,(R Z5328 u84 84),Z1199,Z1199⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6056,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R Z2866 u40 40),Z7510,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R Z4458 u60 60) u124 124),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1391,(R (R Z5440 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2273,Z6468,Z2273,Z2273⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7731,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4942 u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1533 93),(R (R Z5605 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),Z6794,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3430⟩,⟨⟨Z1004,(R (R Z5099 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u103 Z1796 103),Z5781,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2653 u60 60),Z6971,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3762⟩⟩,⟨⟨⟨Z161,(R (R Z4178 u60 60) u124 124),Z161,Z161⟩,⟨(R u8 Z1218 8),(R Z5358 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2165,Z6136,Z2165,Z2165⟩,⟨(R u104 Z2886 104),Z7576,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4580 u60 60) u124 124),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1419,(R (R Z5491 u60 60) u124 124),Z1419,Z1419⟩,⟨(R u45 Z2308 45),Z6532,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3228,Z7786,Z3228,Z3228⟩⟩,⟨⟨(R u16 Z793 16),Z4977,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5653,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u49 Z2526 49),Z6820,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3531⟩,⟨⟨Z1108,Z5129,Z1108,Z1108⟩,⟨(R u104 Z1845 104),(R (R Z5814 u60 60) u124 124),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2748,Z7019,Z2748,Z2748⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3825,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1121,Z5137,Z1121,Z1121⟩,⟨Z1852,Z5843,Z1852,Z1852⟩,⟨Z2762,Z7030,Z2762,Z2762⟩⟩,⟨⟨(R Z189 u72 72),(R Z4258 u84 84),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1231,(R Z5363 u84 84),Z1231,Z1231⟩,⟨(R u74 Z2175 74),Z6160,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨(R u113 Z2928 113),Z7612,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u74 Z506 74),Z4608,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1430,(R (R Z5500 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u109 Z2323 109),Z6556,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3235,Z7825,Z3235,Z3235⟩⟩,⟨⟨(R u16 (R Z800 u15 15) 16),(R (R Z4999 u60 60) u124 124),(R u16 (R Z800 u15 15) 16),(R u16 (R Z800 u15 15) 16)⟩,⟨Z1606,Z5666,Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z6826,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,Z5174,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5866 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2787,Z7143,Z2787,Z2787⟩⟩,⟨⟨Z282,(R (R (R Z4303 u60 60) u84 84) u124 124),Z282,Z282⟩,⟨(R Z1328 u10 10),(R Z5388 u84 84),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2219,Z6349,Z2219,Z2219⟩,⟨(R Z2995 u124 124),Z7645,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z548,(R (R Z4698 u60 60) u124 124),Z548,Z548⟩,⟨(R u29 Z1483 29),Z5538,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),Z6652,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3280⟩,⟨⟨(R Z930 u84 84),(R (R Z5044 u60 60) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1656 u80 80),Z5720,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2579 49),Z6850,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4050,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1180,Z5192,Z1180,Z1180⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5996,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2841,Z7490,Z2841,Z2841⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4370,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1369,(R Z5417 u84 84),Z1369,Z1369⟩,⟨Z2249,Z6416,Z2249,Z2249⟩,⟨(R Z3047 u124 124),Z7684,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z585,Z4906,Z585,Z585⟩,⟨(R u29 Z1506 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u104 Z2478 104),Z6712,(R u104 Z2478 104),(R u104 Z2478 104)⟩,(R Z3315 u124 124)⟩,⟨⟨Z993,(R Z5083 u84 84),Z993,Z993⟩,⟨Z1756,Z5752,Z1756,Z1756⟩,⟨(R u113 Z2617 113),Z6896,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4138,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1204 8),(R Z5338 u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u104 Z2073 104),Z6084,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 Z2874 104),Z7556,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4534,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5463,Z1406,Z1406⟩,⟨Z2286,Z6485,Z2286,Z2286⟩,⟨Z3180,Z7740,Z3180,Z3180⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4962,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1554 29),Z5621,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),Z6805,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3488⟩,⟨⟨Z1009,Z5108,Z1009,Z1009⟩,⟨Z1818,(R (R Z5787 u60 60) u124 124),Z1818,Z1818⟩,⟨(R Z2677 u84 84),Z6983,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1131,Z5143,Z1131,Z1131⟩,⟨(R u104 Z1856 104),(R (R Z5850 u60 60) u124 124),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2773,Z7061,Z2773,Z2773⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z4273 u84 84),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z5370 u60 60) u84 84) u124 124),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2179,Z6244,Z2179,Z2179⟩,⟨Z2946,Z7626,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z510 74),Z4616,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1445,(R (R Z5506 u60 60) u124 124),Z1445,Z1445⟩,⟨(R u45 Z2331 45),Z6576,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3260 u111 111),Z7844,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5007,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1625 16),Z5697,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2551 113),Z6830,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1155,Z5179,Z1155,Z1155⟩,⟨(R Z1948 u40 40),(R (R Z5870 u60 60) u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2810 u39 39),Z7320,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z292,(R Z4309 u84 84),Z292,Z292⟩,⟨(R u74 Z1336 74),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2230,Z6364,Z2230,Z2230⟩,⟨Z2999,Z7654,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4709 u60 60) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1488 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),Z6668,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3294⟩,⟨⟨Z941,Z5049,Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5733,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),Z6865,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4066,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1186,(R Z5317 u84 84),Z1186,Z1186⟩,⟨(R u103 Z2019 103),Z6016,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2847,Z7499,Z2847,Z2847⟩⟩,⟨⟨(R u8 Z356 8),Z4386,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1381,Z5426,Z1381,Z1381⟩,⟨Z2257,Z6436,Z2257,Z2257⟩,⟨Z3051,Z7698,Z3051,Z3051⟩⟩,⟨⟨Z599,Z4912,Z599,Z599⟩,⟨(R u29 Z1510 29),Z5593,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2493 49),Z6741,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3335⟩,⟨⟨Z997,(R Z5087 u84 84),Z997,Z997⟩,⟨Z1762,Z5770,Z1762,Z1762⟩,⟨Z2640,Z6947,Z2640,Z2640⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4154,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1209 8),(R Z5343 u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 Z2115 109),Z6095,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u104 Z2878 104),Z7566,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z4544 u60 60) u124 124),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1410,Z5472,Z1410,Z1410⟩,⟨(R Z2293 u124 124),Z6500,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3195,Z7758,Z3195,Z3195⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4967,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1566 29),Z5643,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),Z6811,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3498⟩,⟨⟨(R u93 Z1076 93),Z5113,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1826,Z5801,Z1826,Z1826⟩,⟨(R u49 Z2682 49),Z6992,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3850,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1135,Z5148,Z1135,Z1135⟩,⟨Z1860,(R (R Z5854 u60 60) u124 124),Z1860,Z1860⟩,⟨Z2777,Z7116,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),(R Z4280 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R Z5375 u84 84),Z1254,Z1254⟩,⟨Z2189,Z6260,Z2189,Z2189⟩,⟨(R Z2969 u60 60),Z7634,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z536,Z4654,Z536,Z536⟩,⟨(R (R Z1463 u84 84) u124 124),Z5521,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2335 45),Z6592,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3266,Z7848,Z3266,Z3266⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5011,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1641,Z5701,Z1641,Z1641⟩,⟨(R u113 Z2555 113),Z6836,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1169,Z5183,Z1169,Z1169⟩,⟨(R u104 Z1962 104),Z5956,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2820,Z7336,Z2820,Z2820⟩⟩,⟨⟨(R Z296 u72 72),Z4334,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u74 Z1347 74),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2237 u111 111),Z6384,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3018,Z7669,Z3018,Z3018⟩⟩,⟨⟨Z565,Z4716,Z565,Z565⟩,⟨(R u93 Z1493 93),(R (R Z5569 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6680,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3304⟩,⟨⟨(R Z983 u84 84),Z5053,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5742,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),Z6869,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4110 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1196,(R Z5323 u84 84),Z1196,Z1196⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6040,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2855,Z7506,Z2855,Z2855⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (R Z4412 u60 60) u124 124),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1385,Z5434,Z1385,Z1385⟩,⟨Z2269,Z6452,Z2269,Z2269⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7718,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u74 Z606 74),(R (R Z4918 u60 60) u124 124),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u93 Z1530 93),Z5602,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),Z6770,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3352⟩,⟨⟨Z1001,Z5096,Z1001,Z1001⟩,⟨(R Z1788 u39 39),(R (R Z5776 u60 60) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2650 u60 60),Z6959,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3759⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4172,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u8 Z1213 8),(R Z5352 u84 84),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨(R u104 Z2883 104),Z7572,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u74 Z497 74),Z4568,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1415,(R (R Z5478 u60 60) u124 124),Z1415,Z1415⟩,⟨(R u45 Z2301 45),Z6520,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3209,Z7780,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z790 16),Z4974,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5648,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u49 Z2523 49),Z6817,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3527⟩,⟨⟨Z1095,(R (R Z5124 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1833,Z5809,Z1833,Z1833⟩,⟨Z2734,Z7003,Z2734,Z2734⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3855,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1142,Z5160,Z1142,Z1142⟩,⟨Z1864,(R (R Z5861 u60 60) u124 124),Z1864,Z1864⟩,⟨Z2783,Z7130,Z2783,Z2783⟩⟩,⟨⟨(R u8 Z261 8),(R Z4299 u84 84),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u93 Z1287 93),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,Z6280,Z2209,Z2209⟩,⟨Z2990,Z7639,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4681 u60 60) u124 124),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u29 Z1470 29),Z5532,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2339 45),Z6636,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3273⟩,⟨⟨Z907,(R (R Z5026 u60 60) u124 124),Z907,Z907⟩,⟨Z1650,Z5712,Z1650,Z1650⟩,⟨Z2575,Z6842,Z2575,Z2575⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1173,(R (R Z5187 u60 60) u124 124),Z1173,Z1173⟩,⟨Z1975,Z5980,Z1975,Z1975⟩,⟨(R u103 Z2832 103),Z7351,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4360 u60 60) u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1355,(R Z5413 u84 84),Z1355,Z1355⟩,⟨Z2242,Z6400,Z2242,Z2242⟩,⟨Z3042,Z7674,Z3042,Z3042⟩⟩,⟨⟨Z575,(R (R Z4726 u60 60) u124 124),Z575,Z575⟩,⟨(R u29 Z1501 29),Z5577,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u16 Z2454 16),Z6696,(R u16 Z2454 16),(R u16 Z2454 16)⟩,(R Z3311 u124 124)⟩,⟨⟨Z988,(R Z5073 u84 84),Z988,Z988⟩,⟨Z1733,Z5746,Z1733,Z1733⟩,⟨(R u113 Z2613 113),Z6876,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4126 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,(R Z5329 u84 84),Z1200,Z1200⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6060,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2867,Z7511,Z2867,Z2867⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z4460 u60 60) u124 124),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1394,Z5441,Z1394,Z1394⟩,⟨Z2275,Z6472,Z2275,Z2275⟩,⟨Z3158,Z7732,Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4949 u60 60) u84 84) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z5606,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),Z6795,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3451⟩,⟨⟨Z1005,Z5101,Z1005,Z1005⟩,⟨Z1799,(R (R Z5783 u60 60) u124 124),Z1799,Z1799⟩,⟨(R Z2654 u60 60),Z6977,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3763⟩⟩,⟨⟨⟨Z165,(R (R Z4180 u60 60) u124 124),Z165,Z165⟩,⟨(R u8 Z1220 8),(R Z5359 u84 84),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u74 Z2166 74),Z6144,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u49 Z2895 49),Z7577,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u74 Z501 74),Z4584,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1421,Z5493,Z1421,Z1421⟩,⟨(R u109 Z2314 109),Z6536,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3229,Z7789,Z3229,Z3229⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4978,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1592 93),Z5654,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2527 49),Z6822,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3536⟩,⟨⟨Z1111,Z5131,Z1111,Z1111⟩,⟨Z1846,(R (R Z5815 u60 60) u124 124),Z1846,Z1846⟩,⟨Z2749,Z7020,Z2749,Z2749⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3826,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1122,Z5138,Z1122,Z1122⟩,⟨Z1853,(R (R Z5844 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2764,Z7035,Z2764,Z2764⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4260 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1236,(R Z5366 u84 84),Z1236,Z1236⟩,⟨Z2176,Z6164,Z2176,Z2176⟩,⟨(R u113 Z2933 113),Z7618,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 Z507 74),(R (R Z4610 u60 60) u124 124),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1437 u60 60),Z5501,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2325 109),Z6560,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,Z7835,Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5002,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u16 Z1620 16),Z5667,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2532 49),Z6827,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1147,(R (R Z5175 u60 60) u124 124),Z1147,Z1147⟩,⟨Z1924,(R (R Z5867 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2789,Z7152,Z2789,Z2789⟩⟩,⟨⟨Z283,(R (R (R Z4304 u60 60) u84 84) u124 124),Z283,Z283⟩,⟨Z1329,(R Z5397 u84 84),Z1329,Z1329⟩,⟨Z2223,Z6352,Z2223,Z2223⟩,⟨(R Z2996 u124 124),Z7646,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4700 u60 60) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1484 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z6656,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3284⟩,⟨⟨(R Z931 u84 84),Z5045,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1657 u80 80),(R (R Z5722 u60 60) u124 124),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2586 49),Z6854,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4052,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1181,(R Z5313 u84 84),Z1181,Z1181⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6004,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2842,Z7494,Z2842,Z2842⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4374,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1370,Z5420,Z1370,Z1370⟩,⟨Z2251,Z6424,Z2251,Z2251⟩,⟨(R Z3048 u124 124),Z7685,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u74 Z593 74),Z4907,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u29 Z1507 29),(R (R Z5584 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6720,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,(R Z3316 u124 124)⟩,⟨⟨Z994,(R Z5084 u84 84),Z994,Z994⟩,⟨Z1759,Z5754,Z1759,Z1759⟩,⟨Z2626,Z6923,Z2626,Z2626⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4142,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1205,(R Z5339 u84 84),Z1205,Z1205⟩,⟨(R u104 (R Z2082 u72 72) 104),Z6088,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2875,Z7559,Z2875,Z2875⟩⟩,⟨⟨(R u74 Z486 74),Z4536,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1407,Z5466,Z1407,Z1407⟩,⟨(R Z2289 u124 124),Z6488,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3181,Z7748,Z3181,Z3181⟩⟩,⟨⟨(R u79 Z767 79),(R (R Z4963 u60 60) u124 124),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1555 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),Z6806,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3489⟩,⟨⟨Z1042,Z5110,Z1042,Z1042⟩,⟨Z1820,Z5798,Z1820,Z1820⟩,⟨(R (R Z2678 u84 84) u124 124),Z6985,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1132,(R (R Z5145 u60 60) u124 124),Z1132,Z1132⟩,⟨(R u104 Z1857 104),(R (R Z5851 u60 60) u124 124),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2774,Z7066,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z221 65),(R Z4275 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1251 u72 72),(R Z5371 u84 84),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u74 Z2180 74),Z6248,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2952,Z7630,Z2952,Z2952⟩⟩,⟨⟨(R u74 Z511 74),Z4618,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1451,(R (R Z5507 u60 60) u124 124),Z1451,Z1451⟩,⟨(R u45 Z2332 45),Z6580,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3261 u111 111),Z7845,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5008,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1628,Z5698,Z1628,Z1628⟩,⟨(R u113 Z2552 113),Z6832,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1158,(R (R Z5180 u60 60) u124 124),Z1158,Z1158⟩,⟨(R Z1950 u40 40),(R (R Z5872 u60 60) u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u103 Z2816 103),Z7323,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z293,(R Z4310 u84 84),Z293,Z293⟩,⟨(R u74 Z1343 74),(R Z5401 u84 84),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2231,Z6368,Z2231,Z2231⟩,⟨Z3011,Z7658,Z3011,Z3011⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4710 u60 60) u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1489 93),Z5552,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),Z6672,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3298⟩,⟨⟨Z958,Z5050,Z958,Z958⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5735 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),Z6866,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4080,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1190,(R Z5318 u84 84),Z1190,Z1190⟩,⟨(R u103 Z2022 103),Z6020,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2849,Z7500,Z2849,Z2849⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4402,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1382,Z5427,Z1382,Z1382⟩,⟨Z2260,Z6440,Z2260,Z2260⟩,⟨Z3105,Z7703,Z3105,Z3105⟩⟩,⟨⟨Z600,Z4914,Z600,Z600⟩,⟨(R u93 Z1527 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2496 49),Z6766,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3337⟩,⟨⟨Z998,Z5090,Z998,Z998⟩,⟨Z1763,(R (R Z5771 u60 60) u124 124),Z1763,Z1763⟩,⟨Z2644,Z6948,Z2644,Z2644⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1210,(R Z5347 u84 84),Z1210,Z1210⟩,⟨(R u109 Z2121 109),Z6096,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u104 Z2880 104),Z7567,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u74 Z492 74),Z4550,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1411,Z5474,Z1411,Z1411⟩,⟨(R Z2294 u124 124),Z6508,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3206,Z7761,Z3206,Z3206⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4968,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1568 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6812,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3500⟩,⟨⟨(R u93 Z1077 93),Z5116,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1827,(R (R Z5804 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2708 113),Z6994,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3852,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1137,(R (R Z5154 u60 60) u124 124),Z1137,Z1137⟩,⟨(R u104 Z1861 104),(R (R Z5857 u60 60) u124 124),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2780,Z7119,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z233 65),(R Z4293 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),(R Z5376 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,Z6268,Z2197,Z2197⟩,⟨(R Z2970 u60 60),Z7636,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4662 u60 60) u124 124),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5525,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2336 45),Z6596,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3267,Z7849,Z3267,Z3267⟩⟩,⟨⟨Z894,(R (R Z5018 u60 60) u124 124),Z894,Z894⟩,⟨Z1643,(R (R Z5702 u60 60) u124 124),Z1643,Z1643⟩,⟨(R u113 Z2556 113),Z6837,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1170,(R (R Z5184 u60 60) u124 124),Z1170,Z1170⟩,⟨(R u104 Z1963 104),Z5960,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u103 Z2821 103),Z7341,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z297 u72 72),Z4336,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1348,(R Z5410 u84 84),Z1348,Z1348⟩,⟨(R Z2238 u111 111),Z6388,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3023 u60 60),Z7670,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4720,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1495 93),Z5570,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),Z6684,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3305⟩,⟨⟨(R Z984 u84 84),(R (R Z5054 u60 60) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5743,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),Z6872,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4112 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1197,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1197,Z1197⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6048,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2858,Z7507,Z2858,Z2858⟩⟩,⟨⟨(R u8 Z365 8),Z4414,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1388,Z5438,Z1388,Z1388⟩,⟨Z2270,Z6456,Z2270,Z2270⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7725,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u74 Z607 74),Z4919,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u93 Z1531 93),Z5603,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z6773,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3357⟩,⟨⟨Z1002,Z5097,Z1002,Z1002⟩,⟨Z1789,Z5779,Z1789,Z1789⟩,⟨Z2651,Z6966,Z2651,Z2651⟩,Z3760⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4174,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u8 Z1215 8),(R Z5353 u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2150,Z6124,Z2150,Z2150⟩,⟨Z2884,Z7573,Z2884,Z2884⟩⟩,⟨⟨(R u74 Z498 74),Z4576,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1416,Z5489,Z1416,Z1416⟩,⟨(R u45 Z2303 45),Z6524,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3211,Z7781,Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z4975,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1583 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),Z6818,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3528⟩,⟨⟨Z1102,Z5126,Z1102,Z1102⟩,⟨Z1834,Z5810,Z1834,Z1834⟩,⟨Z2742,Z7007,Z2742,Z2742⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3856,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1143,Z5161,Z1143,Z1143⟩,⟨Z1868,(R (R Z5863 u60 60) u124 124),Z1868,Z1868⟩,⟨Z2784,Z7131,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z262 8),(R Z4300 u84 84),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1304,(R Z5380 u84 84),Z1304,Z1304⟩,⟨Z2212,Z6284,Z2212,Z2212⟩,⟨Z2991,Z7640,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4684 u60 60) u124 124),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u29 Z1473 29),Z5533,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),Z6640,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3274⟩,⟨⟨Z908,Z5027,Z908,Z908⟩,⟨(R Z1653 u80 80),Z5713,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2576 49),Z6846,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3885,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1175,Z5188,Z1175,Z1175⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5984,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u103 Z2833 103),Z7377,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4362,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1360,(R Z5414 u84 84),Z1360,Z1360⟩,⟨Z2243,Z6404,Z2243,Z2243⟩,⟨Z3043,Z7677,Z3043,Z3043⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4728 u60 60) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1502 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u40 40),Z6700,(R Z2456 u40 40),(R Z2456 u40 40)⟩,(R Z3312 u124 124)⟩,⟨⟨Z990,(R Z5077 u84 84),Z990,Z990⟩,⟨Z1735,(R (R Z5747 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2614 113),Z6877,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4130,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,(R Z5330 u84 84),Z1201,Z1201⟩,⟨(R u104 Z2067 104),Z6068,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2868,Z7516,Z2868,Z2868⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4474,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1395,Z5449,Z1395,Z1395⟩,⟨Z2277,Z6476,Z2277,Z2277⟩,⟨Z3169,Z7734,Z3169,Z3169⟩⟩,⟨⟨Z671,Z4952,Z671,Z671⟩,⟨(R u93 Z1535 93),Z5607,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z6799,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3452⟩,⟨⟨Z1006,Z5103,Z1006,Z1006⟩,⟨(R u103 Z1808 103),Z5784,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2660,Z6978,Z2660,Z2660⟩,Z3765⟩⟩,⟨⟨⟨Z176,Z4182,Z176,Z176⟩,⟨(R u8 Z1221 8),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2170,Z6148,Z2170,Z2170⟩,⟨(R u49 Z2907 49),Z7582,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u74 Z502 74),Z4588,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1424,Z5494,Z1424,Z1424⟩,⟨(R u109 Z2315 109),Z6544,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3232,Z7794,Z3232,Z3232⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4986,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5656,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2528 49),Z6823,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3540⟩,⟨⟨Z1114,Z5133,Z1114,Z1114⟩,⟨(R u104 Z1849 104),(R (R Z5840 u60 60) u124 124),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2750,Z7027,Z2750,Z2750⟩,Z3820⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27721 ok27721)
