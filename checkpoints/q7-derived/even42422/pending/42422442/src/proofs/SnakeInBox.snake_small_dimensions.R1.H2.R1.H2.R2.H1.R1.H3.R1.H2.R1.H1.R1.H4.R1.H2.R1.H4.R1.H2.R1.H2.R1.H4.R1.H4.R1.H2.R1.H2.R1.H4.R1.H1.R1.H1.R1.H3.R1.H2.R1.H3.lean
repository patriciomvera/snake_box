import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s41272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072701) (lf 101164465455116) (lf 57349)) (node (lf 8412526040113757855906) (lf 13087703092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127008023044231) (lf 98966650126366) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892547) (lf 8855446060660679245876) (lf 1892547) (lf 1892547))) (node (node (lf 13355835527) (lf 3211529) (lf 17181212708) (lf 13355835527)) (node (lf 59926403915789) (lf 954870334661230632) (lf 59926403915789) (lf 59926403915789)) (node (lf 1663119) (lf 138550679928886) (lf 1663119) (lf 1663119)) (node (lf 16175145189) (lf 9372026976508780085344) (lf 16175145189) (lf 16175145189))) (node (node (lf 9961448981879698046982) (lf 3473729) (lf 7305793459875714990136) (lf 9961448981879698046982)) (node (lf 1098979476296319140) (lf 1135014321366990912) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9002984002601856041108) (lf 9298113863140357341214) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13503521126143666995246) (lf 1130504672546062372) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615985488019) (lf 3375473) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 95667175669776) (lf 8389140541) (lf 8389140541)) (node (lf 1827019) (lf 7822230229749414133804) (lf 1827019) (lf 1827019)) (node (lf 16443416757) (lf 140751984590875) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1204359) (lf 69826975227967) (lf 91268994875406) (lf 1204359)) (node (lf 100617059360903) (lf 14228414548) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 109962437656616) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 8855337980866691924032) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261111941) (lf 3293463) (lf 127554489745446) (lf 110512261111941)) (node (lf 25841409253391) (lf 963864889196724268) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679505) (lf 139651399532616) (lf 1679505) (lf 1679505)) (node (lf 16040943819) (lf 972852294557827080) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 3162443) (lf 1153040265016705092) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 963882483530252364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 8264916056523206393896) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114718383) (lf 1130537658029604902) (lf 17114718383) (lf 17114718383))) (node (node (lf 1810573) (lf 3187075) (lf 1810573) (lf 1810573)) (node (lf 1441187619047702584) (lf 8855148803294062952464) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353237) (lf 9298167914032467279916) (lf 16980353237) (lf 16980353237)) (node (lf 16577880247) (lf 78074452492296) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630618117) (lf 141304359002337) (lf 108861583835156) (lf 4630618117)) (node (lf 57728185999397) (lf 16913031292) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 123156845821996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986815079) (lf 9298113886230101524552) (lf 7986815079) (lf 7986815079))) (node (node (lf 909820592747806859) (lf 3309863) (lf 129754720993336) (lf 909820592747806859)) (node (lf 130853629116558) (lf 918841538044854318) (lf 130853629116558) (lf 130853629116558)) (node (lf 1080987069563076752) (lf 131956428636256) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 68726792429613) (lf 1130522263255973902) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1543675923) (lf 3211609) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813353) (lf 1008922877850550356) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 7379517376979811090472) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248952553) (lf 1130512370469748792) (lf 17248952553) (lf 17248952553))) (node (node (lf 1843359) (lf 117660831105059) (lf 1843359) (lf 1843359)) (node (lf 1613893) (lf 6715398548333900709904) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 8265060175009817395246) (lf 17114587351) (lf 17114587351)) (node (lf 16577896681) (lf 127552476479496) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 129752439291926) (lf 1006706695)) (node (lf 8560118005452542083208) (lf 1080950779504255006) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249124496039062568972) (lf 105565196386356) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577781959) (lf 9371909871923351961676) (lf 16577781959) (lf 16577781959))) (node (node (lf 13758505101) (lf 3391797) (lf 127557845188696) (lf 13758505101)) (node (lf 64325255864341) (lf 1144021519816441908) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 8264925058224903012382) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 130307497500845) (lf 1130538756333289492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12147925139) (lf 3228003) (lf 12147925139) (lf 12147925139)) (node (lf 516157) (lf 1080987063388209219) (lf 516157) (lf 516157)) (node (lf 1008925627905638600) (lf 7822338313941447966760) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 64328208916533) (lf 1130538759554515012) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 24741763391493) (lf 1135014318145765392) (lf 24741763391493) (lf 24741763391493)) (node (lf 7822338331541218279556) (lf 9298023783451228373008) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17248821465) (lf 7379562419573154644020) (lf 17248821465) (lf 17248821465)) (node (lf 17248886969) (lf 7969885227341442498568) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 155655) (lf 14020088513050675347516) (lf 127552744914956) (lf 155655)) (node (lf 1368103) (lf 13087719478) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 112160789856286) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 8265006136212335362102) (lf 1925283) (lf 1925283))) (node (node (lf 7305658333200028598407) (lf 3244301) (lf 1153029267752779812) (lf 7305658333200028598407)) (node (lf 11068532865973856059404) (lf 1080956280485314600) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1958111) (lf 116561118134336) (lf 1958111) (lf 1958111)) (node (lf 16175145161) (lf 1130480481410842632) (lf 16175145161) (lf 16175145161))) (node (node (lf 96217938927759) (lf 3178821) (lf 1153040264211398712) (lf 96217938927759)) (node (lf 1499191) (lf 954873077803057187) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 9298122870339612098590) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203907735783) (lf 1130537657895387172) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 118208171532423) (lf 3539313) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592311) (lf 109960827043856) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 8264961094718503436332) (lf 2056395) (lf 2056395)) (node (lf 9298262528114529304756) (lf 1130537662458789992) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1335435) (lf 14093884496544365527102) (lf 118756785979406) (lf 1335435)) (node (lf 8486322024707362447522) (lf 14362001475) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490512009) (lf 123156577386536) (lf 13490512009) (lf 13490512009)) (node (lf 16443580645) (lf 9298077853035035983936) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454313395251101828) (lf 3440927) (lf 1153022670817132582) (lf 7379454313395251101828)) (node (lf 11142112669538808283150) (lf 1080958476085649452) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1974497) (lf 131955086458956) (lf 1974497) (lf 1974497)) (node (lf 1941613) (lf 1130534357481406472) (lf 1941613) (lf 1941613))) (node (node (lf 149534722326536) (lf 3391821) (lf 8560262136579375169606) (lf 149534722326536)) (node (lf 135802102669479) (lf 1080976068271767587) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 7084333443002902364200) (lf 135804116164807) (lf 135804116164807)) (node (lf 1657386792662171752) (lf 16845930564) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 52228882882575) (lf 3416479) (lf 52228882882575) (lf 52228882882575)) (node (lf 175926223011896) (lf 6715371526736136437776) (lf 175926223011896) (lf 175926223011896)) (node (lf 2072797) (lf 9372080991117006307372) (lf 2072797) (lf 2072797)) (node (lf 16577781975) (lf 90169080578056) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9463472261) (lf 17249067201) (lf 1153022669609173012) (lf 9463472261)) (node (lf 101716168335525) (lf 878296495940796446) (lf 101716168335525) (lf 101716168335525)) (node (lf 12175328511995280900106) (lf 98967723868206) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449927751) (lf 9371909869724328706120) (lf 7449927751) (lf 7449927751))) (node (node (lf 42332338626565) (lf 3309867) (lf 17181376568) (lf 42332338626565)) (node (lf 12282405043) (lf 1080959575597277230) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 139654083887216) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091627) (lf 140754333843470) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10134659219) (lf 3490139) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423445291048) (lf 1144030862041055299) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 12691792317210438565960) (lf 7527136365566029725736) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16443662547) (lf 1130534360702631992) (lf 16443662547) (lf 16443662547))) (node (node (lf 1843393) (lf 878288798419763216) (lf 1843393) (lf 1843393)) (node (lf 97926681115943860034904130) (lf 7822203192758487072784) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 17114587295) (lf 9298113871936450363438) (lf 17114587295) (lf 17114587295)) (node (lf 17249001689) (lf 135249057988616) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1153040261929697302) (lf 1543626759)) (node (lf 3154485291) (lf 1144001175226966046) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871749) (lf 117659824472116) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 9372081008709192351820) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 3178809) (lf 135254426697816) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 900825483422728227) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530389) (lf 7527091324072197799966) (lf 119311307530389) (lf 119311307530389)) (node (lf 8855504637150434525356) (lf 16845553686) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295408773) (lf 3178857) (lf 14295408773) (lf 14295408773)) (node (lf 1007677) (lf 1144037459110920259) (lf 1007677) (lf 1007677)) (node (lf 761883) (lf 9371900844932887904296) (lf 761883) (lf 761883)) (node (lf 13724904574675183108148) (lf 1130522267014070342) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 88255274414891845003001860) (lf 13087522846) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 8855355968876922372112) (lf 1630279) (lf 1630279)) (node (lf 827427) (lf 7822320306140008218676) (lf 827427) (lf 827427)) (node (lf 1153056760913526968) (lf 1153030365385375752) (lf 1153056760913526968) (lf 1153056760913526968))))) (node (node (node (node (lf 548883) (lf 141304224719085) (lf 17181016076) (lf 548883)) (node (lf 88859811120682653817520134) (lf 13087801408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259986953) (lf 131951999451166) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 8265060179407863906358) (lf 1876069) (lf 1876069))) (node (node (lf 40134926016521) (lf 3375377) (lf 1153049058962374692) (lf 40134926016521)) (node (lf 130303739125901) (lf 1144006675268616232) (lf 130303739125901) (lf 130303739125901)) (node (lf 13624729743) (lf 138551351017536) (lf 13624729743) (lf 13624729743)) (node (lf 1925227) (lf 738665113934135304) (lf 1925227) (lf 1925227))) (node (node (lf 10671480971) (lf 3293509) (lf 1153055657374416952) (lf 10671480971)) (node (lf 65424767508519) (lf 963880284506996808) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 9371954882630858309662) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203907735727) (lf 16845684774) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963857191810515078) (lf 3342709) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309039) (lf 123154966773776) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 8265060173910305767468) (lf 6510321741) (lf 6510321741)) (node (lf 69826975162455) (lf 140754334613612) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 7158066364012550996100) (lf 141304358887647) (lf 135249460641806) (lf 7158066364012550996100)) (node (lf 1384489) (lf 15033172035) (lf 1384489) (lf 1384489)) (node (lf 15638012101) (lf 95669054717996) (lf 15638012101) (lf 15638012101)) (node (lf 15906676933) (lf 8265105220901695832128) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 3195173) (lf 1153040263003439142) (lf 1138699)) (node (lf 11142328850567594819598) (lf 1144008871808360492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16174915785) (lf 123159530176596) (lf 16174915785) (lf 16174915785)) (node (lf 68726792478765) (lf 16845471756) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731956873) (lf 3539277) (lf 1153055658313941062) (lf 9731956873)) (node (lf 135801968320663) (lf 1135019269370642508) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 7084360464600666636328) (lf 135804116066455) (lf 135804116066455)) (node (lf 202317723697256) (lf 15838576667) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 10551960982613777399822) (lf 3539325) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 9371702673355143708688) (lf 565315) (lf 565315)) (node (lf 6510338079) (lf 8264961095818015064110) (lf 6510338079) (lf 6510338079)) (node (lf 140204310421687) (lf 91268592222216) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 10000375941) (lf 17249050817) (lf 7969732112650693017622) (lf 10000375941)) (node (lf 128105521160359) (lf 864777994370547742) (lf 128105521160359) (lf 128105521160359)) (node (lf 1925323) (lf 112161863598126) (lf 1925323) (lf 1925323)) (node (lf 6912794663) (lf 9372081006510169096264) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731940491) (lf 3440941) (lf 129755526299716) (lf 9731940491)) (node (lf 16308953267) (lf 954870335466537012) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 7379454321087469649950) (lf 14430134419) (lf 14430134419)) (node (lf 130307900154029) (lf 16845537300) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161207443) (lf 3408225) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719529) (lf 1080981565829988419) (lf 106115288719529) (lf 106115288719529)) (node (lf 1549291054346960968) (lf 9298023796645367906344) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16309182643) (lf 891820483057057819) (lf 16309182643) (lf 16309182643))) (node (node (lf 352291) (lf 878297594512916496) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 7084360451406527102992) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 8855446057362144362542) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16577667257) (lf 7969822176946659196936) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 107763145932836) (lf 4764917767)) (node (lf 11745468587) (lf 810740302842593320) (lf 11745468587) (lf 11745468587)) (node (lf 13758931085) (lf 139650057355316) (lf 13758931085) (lf 13758931085)) (node (lf 108807456308923179341512744) (lf 9371954912317672259668) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 17043571204107) (lf 3391803) (lf 134155988795496) (lf 17043571204107)) (node (lf 99517816152213) (lf 963875879145463872) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 7527136360068471586846) (lf 134704738771141) (lf 134704738771141)) (node (lf 1957999) (lf 1130522263792844822) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 3309929) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 1135039060579942512) (lf 417835) (lf 417835)) (node (lf 680011) (lf 9298239969427482083368) (lf 680011) (lf 680011)) (node (lf 16443662517) (lf 1130538759688732742) (lf 16443662517) (lf 16443662517))) (node (node (lf 125905692598437) (lf 11544059948) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504384708614) (lf 8855391997673941401616) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 106994141370981130044981282) (lf 9298059832039456702516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153055660596461752) (lf 9076770936559321677832) (lf 1153055660596461752) (lf 1153055660596461752))))) (node (node (node (node (lf 1204357) (lf 1153060609606910172) (lf 6124994650483552600078) (lf 1204357)) (node (lf 127005338443943) (lf 13690830883) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745161) (lf 95668786282536) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258149) (lf 8855446061760190873654) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205152083120300038) (lf 3522833) (lf 101166210285606) (lf 9740205152083120300038)) (node (lf 129753983303820) (lf 864785690951942188) (lf 129753983303820) (lf 129753983303820)) (node (lf 1071978770662473870) (lf 117661166649416) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449960491) (lf 1130504670667014152) (lf 7449960491) (lf 7449960491))) (node (node (lf 11745222791) (lf 3260743) (lf 9002902928456405270596) (lf 11745222791)) (node (lf 65424633258007) (lf 1144024269602144328) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748167) (lf 6641602578033813061672) (lf 119311441748167) (lf 119311441748167)) (node (lf 16040943791) (lf 1130522264866586662) (lf 16040943791) (lf 16040943791))) (node (node (lf 253979) (lf 3277175) (lf 253979) (lf 253979)) (node (lf 8523341871) (lf 6420178585559972954128) (lf 8523341871) (lf 8523341871)) (node (lf 8389369933) (lf 8265096202707324796972) (lf 8389369933) (lf 8389369933)) (node (lf 13798732086116386390070) (lf 1130538762775740532) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2483101701) (lf 1153061709118554334) (lf 1153040261392826382) (lf 2483101701)) (node (lf 31338833174537) (lf 16107044931) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595131529) (lf 109962706092076) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 9298239982621621616704) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3162407) (lf 107764488110136) (lf 9597722763)) (node (lf 131403384938639) (lf 819750794189783086) (lf 131403384938639) (lf 131403384938639)) (node (lf 16175079625) (lf 123159664394326) (lf 16175079625) (lf 16175079625)) (node (lf 68727060930637) (lf 1130537656284774412) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731940489) (lf 3359063) (lf 1153055660864077932) (lf 9731940489)) (node (lf 1107986675685179542) (lf 963886874261880899) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 9076770979996205891734) (lf 8855247895680004816936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175194345) (lf 16846340214) (lf 16175194345) (lf 16175194345))) (node (node (lf 14966579343) (lf 3441023) (lf 14966579343) (lf 14966579343)) (node (lf 1614019) (lf 7527046280379342618640) (lf 1614019) (lf 1614019)) (node (lf 15101321431) (lf 8265006131814288850990) (lf 15101321431) (lf 15101321431)) (node (lf 140204310192311) (lf 101164197019656) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221666949) (lf 9482770506746634698944) (lf 7305658333195195957270) (lf 13221666949)) (node (lf 128104447385737) (lf 954870333990141982) (lf 128104447385737) (lf 128104447385737)) (node (lf 51132458639373) (lf 131953073193006) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638257831) (lf 9371900864724097204300) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758472331) (lf 3359023) (lf 127556637229126) (lf 13758472331)) (node (lf 31339638579237) (lf 1008913530995081268) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610181) (lf 7084324430306089467934) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104396091565) (lf 1130522263658627092) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801122323) (lf 3514795) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953526453) (lf 1144031961552699459) (lf 12953526453) (lf 12953526453)) (node (lf 15101272279) (lf 8265042157312772997160) (lf 15101272279) (lf 15101272279)) (node (lf 68727329415221) (lf 1130531062973005892) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1400995) (lf 954870333050617872) (lf 1400995) (lf 1400995)) (node (lf 125908377247941) (lf 7379562399781945344016) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843423) (lf 7379517383576880857140) (lf 1843423) (lf 1843423)) (node (lf 16443580633) (lf 7969876220142187741192) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 129753378816036) (lf 11208302727)) (node (lf 15772016811) (lf 900812289282998307) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 116560447045686) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175145191) (lf 9371954913417183887446) (lf 16175145191) (lf 16175145191))) (node (node (lf 25840603750407) (lf 3350935) (lf 17181802604) (lf 25840603750407)) (node (lf 134702591025317) (lf 1080969471201927232) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 7896125284738862252062) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856897071) (lf 1130537656955863062) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 47832447049751) (lf 3162479) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 1144052856904466556) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 9297942734051098345516) (lf 1810643) (lf 1810643)) (node (lf 16980549845) (lf 1130533263338471512) (lf 16980549845) (lf 16980549845))) (node (node (lf 125906229502117) (lf 13087653934) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 9372080975723843518480) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876163) (lf 8265096207105371308084) (lf 1876163) (lf 1876163)) (node (lf 2072827) (lf 1153055654153191432) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 155653) (lf 68727329366109) (lf 107761535320076) (lf 155653)) (node (lf 8412490009117514285188) (lf 12214255651) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 100066161770526) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 9298167918430513791028) (lf 1892515) (lf 1892515))) (node (node (lf 11208417415) (lf 3260681) (lf 7231952429390097743908) (lf 11208417415)) (node (lf 11068316684945203691532) (lf 963877533915988008) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1827015) (lf 139650191573046) (lf 1827015) (lf 1827015)) (node (lf 15638241481) (lf 9372081019704308629600) (lf 15638241481) (lf 15638241481))) (node (node (lf 96216999387275) (lf 3506497) (lf 1153029269094957112) (lf 96216999387275)) (node (lf 1098979476296319124) (lf 1144019866924638272) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002017000365523092) (lf 9371900839435329765406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140203907735787) (lf 1130512369127571492) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118208171532435) (lf 3408241) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 98965710602256) (lf 4094074925) (lf 4094074925)) (node (lf 2056415) (lf 8264952087519248678956) (lf 2056415) (lf 2056415)) (node (lf 139104664461525) (lf 140754334449752) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1335431) (lf 14093884496544902529118) (lf 101164599672846) (lf 1335431)) (node (lf 127005875364007) (lf 14227767363) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 112161460944936) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564517) (lf 9298059838636526469184) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261177481) (lf 3326231) (lf 129753513033766) (lf 110512261177481)) (node (lf 61026049810471) (lf 963864884029186092) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843401) (lf 116561923440716) (lf 1843401) (lf 1843401)) (node (lf 16040943787) (lf 1130522262853320712) (lf 16040943787) (lf 16040943787))) (node (node (lf 1224988445433233416) (lf 3244363) (lf 1153049061109858372) (lf 1224988445433233416)) (node (lf 93696104730988573316399126) (lf 1008918477656555596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 9297933724652820332584) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372026984762366017710) (lf 1130538757541249062) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14765162636) (lf 3219847) (lf 14765162636) (lf 14765162636)) (node (lf 1441187619047702584) (lf 9297870661063897497616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810645) (lf 9371954890327439704108) (lf 1810645) (lf 1810645)) (node (lf 17114783975) (lf 81372987424776) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483200005) (lf 141304359002305) (lf 127553281785876) (lf 2483200005)) (node (lf 57727112224777) (lf 17046986878) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 131952938975276) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 8265105225299742343240) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155085) (lf 3326247) (lf 130854232637496) (lf 1155085)) (node (lf 1071952929991475342) (lf 954870335063883822) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728595) (lf 138553498501216) (lf 1728595) (lf 1728595)) (node (lf 68726792233005) (lf 1130531059349127182) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3422740499) (lf 3277145) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558569) (lf 1080980471888609364) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106603593) (lf 8264961092519480180776) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153054011731837160) (lf 1130522266074546232) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12953313425) (lf 10939924496) (lf 12953313425) (lf 12953313425)) (node (lf 46734412161093) (lf 7084333429808762830864) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 9298077843139431333934) (lf 14967038111) (lf 14967038111)) (node (lf 16577896665) (lf 129751499767816) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 1543577607) (lf 3227907) (lf 17181098006) (lf 1543577607)) (node (lf 1044936279962468488) (lf 1080971123556745246) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249124504285601153036) (lf 109963242962996) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577781927) (lf 8855446073854818779212) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552868493) (lf 3424565) (lf 129756868477016) (lf 112711552868493)) (node (lf 64324987297813) (lf 864791194952532022) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 7379508364282998194206) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104127393965) (lf 140754333892628) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295408787) (lf 3260771) (lf 14295408787) (lf 14295408787)) (node (lf 499763) (lf 1080987068958376032) (lf 499763) (lf 499763)) (node (lf 778333) (lf 8265060171711282511912) (lf 778333) (lf 778333)) (node (lf 13724936101522781798484) (lf 140750642249755) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 29140078338053) (lf 1144021517400522768) (lf 29140078338053) (lf 29140078338053)) (node (lf 8412634141899923931268) (lf 9371810759746200797200) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105569) (lf 7527136372163099492404) (lf 2105569) (lf 2105569)) (node (lf 17248755897) (lf 8560181037701221892104) (lf 17248755897) (lf 17248755897))))) (node (node (node (node (lf 286727) (lf 14020088513050675216444) (lf 129751768203276) (lf 286727)) (node (lf 30239724216359) (lf 12885426211) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 116558836432926) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 9298023804341949300790) (lf 1990851) (lf 1990851))) (node (node (lf 1122313) (lf 3162383) (lf 1153030367264423972) (lf 1122313)) (node (lf 11068532865973856010252) (lf 1080971124227833896) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1826959) (lf 117660629778496) (lf 1826959) (lf 1826959)) (node (lf 16175145129) (lf 1130481580922486792) (lf 16175145129) (lf 16175145129))) (node (node (lf 10671497359) (lf 3195205) (lf 1153049060304551992) (lf 10671497359)) (node (lf 65424767508531) (lf 954873085252239432) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106488855) (lf 9371909846634584522782) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194343) (lf 1130538757407031332) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782210711) (lf 3195253) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592303) (lf 112159850332176) (lf 4362592303) (lf 4362592303)) (node (lf 1126021967398977738) (lf 7822284272944942678060) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 2023543) (lf 1130538761970434152) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597579) (lf 115457101795695841518534718) (lf 127552879132686) (lf 1597579)) (node (lf 8486285992611741450374) (lf 14362894422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119310502125705) (lf 131952670539816) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241477) (lf 9371864829330008408128) (lf 15638241477) (lf 15638241477))) (node (node (lf 900812293645844612) (lf 3473695) (lf 7305793449980110340134) (lf 900812293645844612)) (node (lf 11142328850567594852390) (lf 1080971124496269356) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1843345) (lf 138552156323916) (lf 1843345) (lf 1843345)) (node (lf 68727060930667) (lf 1130537656016338952) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 79724190736521) (lf 3440973) (lf 1153040265150922822) (lf 79724190736521)) (node (lf 100617327796375) (lf 1080976073842098252) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 7379481348182792060968) (lf 118211661586583) (lf 118211661586583)) (node (lf 1657386792662171752) (lf 16845946950) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10551816850382935736334) (lf 3441021) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17248559289) (lf 7084306408210998558736) (lf 17248559289) (lf 17248559289)) (node (lf 1826911) (lf 7084360467899201519662) (lf 1826911) (lf 1826911)) (node (lf 16577781943) (lf 7969732104954111623176) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000343173) (lf 141304358904001) (lf 8707836061681529323540) (lf 10000343173)) (node (lf 92919941079177) (lf 783713201077731358) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679563) (lf 100067235512366) (lf 1679563) (lf 1679563)) (node (lf 7449927719) (lf 8855446071655795523656) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217707533) (lf 3326251) (lf 108864805060676) (lf 42334217707533)) (node (lf 12148170899) (lf 1080971124630487086) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 139654889193596) (lf 16309199059) (lf 16309199059)) (node (lf 132507057873069) (lf 1130485979774369812) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013707411) (lf 3539291) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719541) (lf 1144030866671910996) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549291054346977364) (lf 7822284270745919422504) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16443662515) (lf 1130537659237564472) (lf 16443662515) (lf 16443662515))) (node (node (lf 123158188507280) (lf 774698305241579536) (lf 123158188507280) (lf 123158188507280)) (node (lf 97926090784102505085681668) (lf 9297942718657935556624) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 8265105211006091182126) (lf 1843297) (lf 1843297)) (node (lf 17249001657) (lf 17180983304) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 2617368583) (lf 3293443) (lf 91270471270436) (lf 2617368583)) (node (lf 3020251147) (lf 1144021518340046878) (lf 3020251147) (lf 3020251147)) (node (lf 130305886871693) (lf 123157382692916) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129453998121) (lf 9298122900026426048596) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13758734477) (lf 3211577) (lf 17181638744) (lf 13758734477)) (node (lf 101716973740197) (lf 918839882200670272) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 8264961087021922041886) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298240007368015970476) (lf 1130504671606538262) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295670933) (lf 3211625) (lf 14295670933) (lf 14295670933)) (node (lf 516139) (lf 1144037463741677664) (lf 516139) (lf 516139)) (node (lf 778315) (lf 8265105207707556298792) (lf 778315) (lf 778315)) (node (lf 13724936101521842143284) (lf 1130531063107223622) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 88255274414894044026257412) (lf 11274616867) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504451858498) (lf 9298077826646756917264) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 942183) (lf 7896107282434980642868) (lf 942183) (lf 942183)) (node (lf 1153056760913395896) (lf 8560262102494514708488) (lf 1153056760913395896) (lf 1153056760913395896))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513900345131228) (lf 1153022669072302092) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 13423108168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 138549069316126) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 9371864823832450269238) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740061023700435124228) (lf 3408145) (lf 1153051257985663012) (lf 9740061023700435124228)) (node (lf 130303739076749) (lf 1144021519011135528) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681615) (lf 139650862661696) (lf 16040681615) (lf 16040681615)) (node (lf 7449976939) (lf 1130493675550572552) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222795) (lf 3342661) (lf 7969885260326791331908) (lf 11745222795)) (node (lf 65424767508503) (lf 1080973874818842696) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 9298239963929923944478) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16175194287) (lf 1130504672680280102) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870386419851410) (lf 3162487) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309023) (lf 131951059927056) (lf 4228309023) (lf 4228309023)) (node (lf 8389402717) (lf 8855355984270085161004) (lf 8389402717) (lf 8389402717)) (node (lf 69826975162423) (lf 1130537662861443182) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1089541) (lf 9445881521099734106334) (lf 17181032462) (lf 1089541)) (node (lf 31338833174565) (lf 15033983072) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490495625) (lf 98967589650476) (lf 13490495625) (lf 13490495625)) (node (lf 15906676901) (lf 8855446067257749012544) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3260709) (lf 1153049059096592422) (lf 1006739467)) (node (lf 96218744414351) (lf 1144021519279570988) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758963857) (lf 131955623329876) (lf 13758963857) (lf 13758963857)) (node (lf 68727060930661) (lf 1130504670935449612) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731956873) (lf 3391829) (lf 1153051261475323992) (lf 9731956873)) (node (lf 828762948696850582) (lf 1144026466477916236) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9076798002144061571270) (lf 7379508369780556333096) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303419363565) (lf 16846258284) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 86441664369572064459407374) (lf 3359103) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 6420241635954756255760) (lf 581699) (lf 581699)) (node (lf 8523604055) (lf 9371765740242601426990) (lf 8523604055) (lf 8523604055)) (node (lf 135805995245751) (lf 6789149491433807593480) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11074117765) (lf 141304224686273) (lf 9076536757075279380502) (lf 11074117765)) (node (lf 128104447402121) (lf 878307491057238046) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663115) (lf 116559910174766) (lf 1663115) (lf 1663115)) (node (lf 16040927463) (lf 7896161338824648720460) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 3457325) (lf 135253084520516) (lf 95117487743115)) (node (lf 16308920467) (lf 963877534721294388) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 8264898036627138740254) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104396091621) (lf 1130504671472320532) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161436819) (lf 3440993) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 1080981571400237142) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509781) (lf 7527172394363048755240) (lf 123709622509781) (lf 123709622509781)) (node (lf 9224480056519836713138) (lf 1130512371275055172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 417827) (lf 918813493921603600) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 7084369458605781860368) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556818524) (lf 9298167915131978907694) (lf 193520556818524) (lf 193520556818524)) (node (lf 17248985321) (lf 9002839845076273135624) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 108862657576996) (lf 4765048839)) (node (lf 11611234443) (lf 819747502097350696) (lf 11611234443) (lf 11611234443)) (node (lf 15906611405) (lf 105565330604086) (lf 15906611405) (lf 15906611405)) (node (lf 13282128667113555558440) (lf 9298239993616737894484) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 17043571204103) (lf 3473723) (lf 135255500439656) (lf 17043571204103)) (node (lf 134702322573477) (lf 1008911880586788928) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 8265006123018195828766) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826572574827) (lf 1130531059885998102) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 30238650327059) (lf 3342697) (lf 30238650327059) (lf 30238650327059)) (node (lf 94905178124558540946620442) (lf 1144046257687216240) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 614427) (lf 9372026945722454507560) (lf 614427) (lf 614427)) (node (lf 139104664576213) (lf 140750776483867) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99517145063557) (lf 11543273516) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430052551) (lf 9298113855443775946768) (lf 14430052551) (lf 14430052551)) (node (lf 1892581) (lf 9371846808334429126708) (lf 1892581) (lf 1892581)) (node (lf 2056315) (lf 1153040260990173192) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335429) (lf 1139548161054703836) (lf 82472901722126) (lf 1335429)) (node (lf 100616656707719) (lf 13691543628) (lf 100616656707719) (lf 100616656707719)) (node (lf 12101532535098123534344) (lf 98967321215016) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7852630117) (lf 9298167919530025418806) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740205152083120300036) (lf 3424531) (lf 107763280150566) (lf 9740205152083120300036)) (node (lf 1062944631225090188) (lf 900827139401121836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679561) (lf 123158724870216) (lf 1679561) (lf 1679561)) (node (lf 16040960235) (lf 1130511267736879112) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745353871) (lf 3293511) (lf 9076689904751377694788) (lf 11745353871)) (node (lf 65424633159703) (lf 954875276826345539) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415315) (lf 7084324435803647606824) (lf 135804250415315) (lf 135804250415315)) (node (lf 17114718439) (lf 1130531060959739942) (lf 17114718439) (lf 17114718439))) (node (node (lf 221203) (lf 3309943) (lf 221203) (lf 221203)) (node (lf 8523341855) (lf 6641539514444890226704) (lf 8523341855) (lf 8523341855)) (node (lf 16980386013) (lf 8265105209906579554348) (lf 16980386013) (lf 16980386013)) (node (lf 13798700558169410289718) (lf 140754334679156) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630585349) (lf 1148555360443678942) (lf 1153051256509267982) (lf 4630585349)) (node (lf 57728185999399) (lf 16107724912) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638143177) (lf 112161729380396) (lf 15638143177) (lf 15638143177)) (node (lf 9003074085041038983332) (lf 9372081002112122585152) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476770955) (lf 3211559) (lf 108863999754296) (lf 11476770955)) (node (lf 96218677297294) (lf 864786796906020910) (lf 96218677297294) (lf 96218677297294)) (node (lf 15101141137) (lf 131955757547606) (lf 15101141137) (lf 15101141137)) (node (lf 68727060930605) (lf 1130485979371716622) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1187981) (lf 3408215) (lf 1187981) (lf 1187981)) (node (lf 1107986125593821334) (lf 963886881576763476) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061472918) (lf 9297969753449839362088) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248952559) (lf 2097179) (lf 17248952559) (lf 17248952559))) (node (node (lf 122056462221454) (lf 3473791) (lf 122056462221454) (lf 122056462221454)) (node (lf 1630403) (lf 8855211853688846254096) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 9298023799943902789678) (lf 1843423) (lf 1843423)) (node (lf 135805189939383) (lf 107761266884616) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13221798021) (lf 3162371) (lf 108861718052886) (lf 13221798021)) (node (lf 828755251310133384) (lf 963857187447791646) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551661581) (lf 138550143057966) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577847527) (lf 8265105227498765598796) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 3457327) (lf 129755660517446) (lf 112711552835723)) (node (lf 64324987412517) (lf 1080962877555081268) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 8264916051025648255006) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057627309) (lf 1130531059751780372) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801122309) (lf 3539297) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416622761) (lf 1144031966183538774) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 8855337967672552390696) (lf 14564384969) (lf 14564384969)) (node (lf 68727329300565) (lf 1130533261996294212) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1466531) (lf 963849490866397200) (lf 1466531) (lf 1466531)) (node (lf 117111747289221) (lf 7527136352371890192400) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843421) (lf 7896026217641687826484) (lf 1843421) (lf 1843421)) (node (lf 16443580601) (lf 8560172030501967134728) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 130852890460196) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 900812289283219496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 117659958689846) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638257865) (lf 9298239994716249522262) (lf 15638257865) (lf 15638257865))) (node (node (lf 81604190059559036492267526) (lf 3375425) (lf 17181818990) (lf 81604190059559036492267526)) (node (lf 134702591025301) (lf 1080971125838446656) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 9371864810638310735902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826572574767) (lf 1130538756467507222) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10256632915856606773254) (lf 3211631) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16778674346) (lf 86871082516496) (lf 16778674346) (lf 16778674346)) (node (lf 1810635) (lf 9371729710346070769708) (lf 1810635) (lf 1810635)) (node (lf 16980549813) (lf 1130534362850115672) (lf 16980549813) (lf 16980549813))) (node (node (lf 125905692565637) (lf 12080021539) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503909063) (lf 92369580261406) (lf 15503909063) (lf 15503909063)) (node (lf 1876131) (lf 8265105214304626065460) (lf 1876131) (lf 1876131)) (node (lf 2089211) (lf 90169349013516) (lf 2089211) (lf 2089211)))))) (node (node (node (node (node (lf 286725) (lf 68727329366077) (lf 108861046964236) (lf 286725)) (node (lf 8412526037914533249156) (lf 12215148598) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 105563719991326) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 9371954894725486215220) (lf 1990891) (lf 1990891))) (node (node (lf 13355901063) (lf 3293449) (lf 1153022670682914852) (lf 13355901063)) (node (lf 11068532865973856059428) (lf 1008898686447255592) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1958087) (lf 109964048269376) (lf 1958087) (lf 1958087)) (node (lf 15638241449) (lf 9372081028500401651824) (lf 15638241449) (lf 15638241449))) (node (node (lf 9731956875) (lf 3522881) (lf 7969885253729721565240) (lf 9731956875)) (node (lf 1098977826827436180) (lf 1144021520621748288) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834291348) (lf 8265105202209998159902) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175194347) (lf 1130522264732368932) (lf 16175194347) (lf 16175194347))) (node (node (lf 118209782145171) (lf 3457393) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 100065222246416) (lf 8389107765) (lf 8389107765)) (node (lf 1728715) (lf 9297969755648862617644) (lf 1728715) (lf 1728715)) (node (lf 139104664461493) (lf 1130533264412213352) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1597575) (lf 14093884496544902529086) (lf 107761669537806) (lf 1597575)) (node (lf 127005338427527) (lf 14228676692) (lf 127005338427527) (lf 127005338427527)) (node (lf 14564270279) (lf 116559507521576) (lf 14564270279) (lf 14564270279)) (node (lf 6778560549) (lf 7822338327135587500096) (lf 6778560549) (lf 6778560549))) (node (node (lf 756683911430455428) (lf 3359007) (lf 17181229094) (lf 756683911430455428)) (node (lf 61026049810447) (lf 963877534184423468) (lf 61026049810447) (lf 61026049810447)) (node (lf 1974473) (lf 117661435084876) (lf 1974473) (lf 1974473)) (node (lf 15772246187) (lf 1130531058946473992) (lf 15772246187) (lf 15772246187))) (node (node (lf 149534722342924) (lf 3293515) (lf 1153051260133146692) (lf 149534722342924)) (node (lf 101717107957927) (lf 1008918473160097859) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 6641611585233067819048) (lf 119311441649815) (lf 119311441649815)) (node (lf 1974385) (lf 140754334040102) (lf 1974385) (lf 1974385))) (node (node (lf 1302559) (lf 3375485) (lf 1302559) (lf 1302559)) (node (lf 175926223028284) (lf 9371657637358869921808) (lf 175926223028284) (lf 175926223028284)) (node (lf 16980353229) (lf 9298239971626505338924) (lf 16980353229) (lf 16980353229)) (node (lf 17114783959) (lf 6124994647185017716744) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4630683653) (lf 17249067249) (lf 129752305074196) (lf 4630683653)) (node (lf 57728185999369) (lf 17046683715) (lf 57728185999369) (lf 57728185999369)) (node (lf 7181279307) (lf 138550008840236) (lf 7181279307) (lf 7181279307)) (node (lf 7047274535) (lf 8855401035659521736776) (lf 7047274535) (lf 7047274535))) (node (node (lf 42332338626571) (lf 3457321) (lf 134152767569976) (lf 42332338626571)) (node (lf 1466419) (lf 963865983540813870) (lf 1466419) (lf 1466419)) (node (lf 5839167571) (lf 139653010145376) (lf 5839167571) (lf 5839167571)) (node (lf 110016824881924623630630956) (lf 1130533258372415502) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5570224147) (lf 3359067) (lf 5570224147) (lf 5570224147)) (node (lf 35737953542185) (lf 1135023662652096579) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348809) (lf 9297978760649094119464) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913395) (lf 1130531062167699512) (lf 7986913395) (lf 7986913395))) (node (node (lf 1581201) (lf 13087408144) (lf 1581201) (lf 1581201)) (node (lf 55531042086981) (lf 7379481334988652527632) (lf 55531042086981) (lf 55531042086981)) (node (lf 2089183) (lf 9371864819434403758126) (lf 2089183) (lf 2089183)) (node (lf 16577896633) (lf 130851011411976) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 1153022669743390742) (lf 2617319431)) (node (lf 1044936279962452104) (lf 1134993975838007326) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12249124504285601103884) (lf 112162266251316) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15503777959) (lf 9298167931624653324364) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988677) (lf 3359031) (lf 130856380121176) (lf 11610988677)) (node (lf 93089501971846011145191444) (lf 878307492667850806) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 8264952079822667284510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368016167116) (lf 1130493676490096662) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117110136283283) (lf 3309923) (lf 117110136283283) (lf 117110136283283)) (node (lf 499755) (lf 1135030264486920288) (lf 499755) (lf 499755)) (node (lf 761931) (lf 7896161319033439420456) (lf 761931) (lf 761931)) (node (lf 13724936101522781798452) (lf 140750642700356) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 55528894341157) (lf 10940039198) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 7896107262643771342864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 843877) (lf 8265006135112823734324) (lf 843877) (lf 843877)) (node (lf 15638143161) (lf 8707754990291166740488) (lf 15638143161) (lf 15638143161))))) (node (node (node (node (lf 548871) (lf 14020088513050138345532) (lf 130851279847436) (lf 548871)) (node (lf 88859811120685952419553314) (lf 12886237248) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57730333745223) (lf 117658348077086) (lf 57730333745223) (lf 57730333745223)) (node (lf 1597603) (lf 8855337975369133785142) (lf 1597603) (lf 1597603))) (node (node (lf 22541129293831) (lf 3244303) (lf 9076770951952484466724) (lf 22541129293831)) (node (lf 95119232770189) (lf 1134999476013858856) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958031) (lf 123158187999296) (lf 1958031) (lf 1958031)) (node (lf 15638012073) (lf 1130484879457419272) (lf 15638012073) (lf 15638012073))) (node (node (lf 11745239183) (lf 3227973) (lf 1153051259327840312) (lf 11745239183)) (node (lf 65425170178103) (lf 963880277192015907) (lf 65425170178103) (lf 65425170178103)) (node (lf 65426915254295) (lf 8855446048566051340318) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192058031) (lf 140754334023716) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118209782145159) (lf 3277173) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592287) (lf 116557896908816) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 8265006130714777223212) (lf 1810525) (lf 1810525)) (node (lf 69826975260759) (lf 140754334580840) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1335443) (lf 141304358953199) (lf 129751902421006) (lf 1335443)) (node (lf 8486322021408760414342) (lf 15033172003) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 138549740404776) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 8265096213702441074752) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812294115631238) (lf 3490079) (lf 1153029267886997542) (lf 900812294115631238)) (node (lf 11142328842320922066958) (lf 1135014320024813612) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1974417) (lf 139651667968076) (lf 1974417) (lf 1974417)) (node (lf 62129722712141) (lf 1130538755527983112) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9731956877) (lf 3457357) (lf 1153049061244076102) (lf 9731956877)) (node (lf 135801968418983) (lf 1135019267223158860) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 8264925063722461151272) (lf 135804116164759) (lf 135804116164759)) (node (lf 202317723713644) (lf 16846094424) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 10551960965571011592206) (lf 3473789) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17181450424) (lf 8855193839290336739344) (lf 17181450424) (lf 17181450424)) (node (lf 6510338135) (lf 8264952088618760306734) (lf 6510338135) (lf 6510338135)) (node (lf 16577650871) (lf 8560027915313891016712) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 11074084997) (lf 17249050865) (lf 1153051256911921172) (lf 11074084997)) (node (lf 128104447402149) (lf 819744752982736926) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772262603) (lf 105564793733166) (lf 15772262603) (lf 15772262603)) (node (lf 7986798663) (lf 9298239987019668127816) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217674757) (lf 3375405) (lf 118760409858116) (lf 42334217674757)) (node (lf 16308936883) (lf 1135014320159031342) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 6641584558137745408030) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639757) (lf 1130493676355878932) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (node (lf 101717107974313) (lf 1008923970718318659) (lf 101717107974313) (lf 101717107974313)) (node (lf 1549287205854937160) (lf 8265006128515753967656) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16577880275) (lf 1130538758749208632) (lf 16577880275) (lf 16577880275))) (node (node (lf 303139) (lf 878296495001272336) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 9371729694952907980816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 9298122879135705120814) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16577798361) (lf 7231952413996934955016) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 1153012775078117412) (lf 4764852231)) (node (lf 3154468875) (lf 774711505823563816) (lf 3154468875) (lf 3154468875)) (node (lf 14832738501) (lf 131953475846196) (lf 14832738501) (lf 14832738501)) (node (lf 13282160193960349040712) (lf 9371909876321398472788) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7527046280383705464964) (lf 3277113) (lf 129757942218856) (lf 7527046280383705464964)) (node (lf 101716973740181) (lf 918841539252813888) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470319253) (lf 9297978755151535980574) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298226494919463764140) (lf 1130511268676403222) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136283269) (lf 3228009) (lf 117110136283269) (lf 117110136283269)) (node (lf 516123) (lf 1135039055815114787) (lf 516123) (lf 516123)) (node (lf 1007711) (lf 8855446054063609479208) (lf 1007711) (lf 1007711)) (node (lf 16980549875) (lf 1130533262130511942) (lf 16980549875) (lf 16980549875))) (node (node (lf 99517413531813) (lf 11275624488) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 9371864802941729341456) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 843843) (lf 8265042163909842763828) (lf 843843) (lf 843843)) (node (lf 1108019664322756792) (lf 8707836055084459556872) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 1106053) (lf 1153060609606975724) (lf 1153040261258608652) (lf 1106053)) (node (lf 100617059377319) (lf 13422362691) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166948361) (lf 139648580960286) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 8265096208204882935862) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760605864921497911300) (lf 3457297) (lf 1153052357497307172) (lf 79791760605864921497911300)) (node (lf 95119165653132) (lf 783720904101576748) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966907023) (lf 112163608428616) (lf 14966907023) (lf 14966907023)) (node (lf 7315742795) (lf 1130494775062216712) (lf 7315742795) (lf 7315742795))) (node (node (lf 96217938911367) (lf 3162439) (lf 8560181070686570725444) (lf 96217938911367)) (node (lf 30239992635415) (lf 1135017070347386952) (lf 30239992635415) (lf 30239992635415)) (node (lf 103366625961301253300994070) (lf 9372080983420424912926) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114718443) (lf 1130511269750145062) (lf 17114718443) (lf 17114718443))) (node (node (lf 963870385950048390) (lf 3211639) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341879) (lf 138548129792016) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 9298077842039919706156) (lf 6241820749) (lf 6241820749)) (node (lf 69826975031351) (lf 1130538762373087342) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 872488965) (lf 1153061709118619886) (lf 1153022669206519822) (lf 872488965)) (node (lf 22542605918217) (lf 16107044899) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 100067101294636) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 9298167925027583557696) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885804043) (lf 3309861) (lf 1153051258119880742) (lf 2885804043)) (node (lf 131403384971431) (lf 878300895061114926) (lf 131403384971431) (lf 131403384971431)) (node (lf 16175079629) (lf 138552693194836) (lf 16175079629) (lf 16175079629)) (node (lf 62129722662989) (lf 1130522263121756172) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1187983) (lf 3424597) (lf 1153055659521900632) (lf 1187983)) (node (lf 1107986675685277862) (lf 1144026463994478659) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 8191327264458147414166) (lf 7896017203845363302440) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175194349) (lf 16846274670) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546511) (lf 3383707) (lf 10671546511) (lf 10671546511)) (node (lf 614467) (lf 6715389541134645952528) (lf 614467) (lf 614467)) (node (lf 6376054815) (lf 7379562416274619760686) (lf 6376054815) (lf 6376054815)) (node (lf 140204310323415) (lf 7305658325498614562824) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221601413) (lf 17248952545) (lf 1153011674626949142) (lf 13221601413)) (node (lf 101716168319113) (lf 918821190502998046) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 117659421818926) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 8265096220299510841420) (lf 16577798375) (lf 16577798375))) (node (node (lf 112709673787531) (lf 3506477) (lf 17181474884) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 1008905283517022260) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 8855193846986918133790) (lf 1744981) (lf 1744981)) (node (lf 132507057823917) (lf 1130511268542185492) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 945853788350218387) (lf 3473761) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12416639145) (lf 1135024762163740739) (lf 12416639145) (lf 12416639145)) (node (lf 119311441764553) (lf 7822320299542938452008) (lf 119311441764553) (lf 119311441764553)) (node (lf 2007157) (lf 972885277557686299) (lf 2007157) (lf 2007157))) (node (node (lf 1351843) (lf 918841536031588368) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 7822239221555506102288) (lf 125907840344261) (lf 125907840344261)) (node (lf 193520556818520) (lf 9371954891426951331886) (lf 193520556818520) (lf 193520556818520)) (node (lf 17248985305) (lf 1153022668803866632) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 9597689991) (lf 3449251) (lf 118758262374436) (lf 9597689991)) (node (lf 15772000427) (lf 878301994170105896) (lf 15772000427) (lf 15772000427)) (node (lf 15906480269) (lf 109963377180726) (lf 15906480269) (lf 15906480269)) (node (lf 13282160193960348811304) (lf 9372081013107238862932) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 25840603766799) (lf 3506491) (lf 17181769832) (lf 25840603766799)) (node (lf 134702322573461) (lf 1008911876090257472) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 9298023791147809767454) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856929839) (lf 1130533258909286422) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 47830836371475) (lf 3195245) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 1144046259834699888) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 7527055302971760164908) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664576181) (lf 140754334302278) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125906229469349) (lf 13087637548) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503794375) (lf 9371900831738748370960) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 7896125296833490157620) (lf 1925349) (lf 1925349)) (node (lf 1024123) (lf 1153049057083326472) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597573) (lf 2089087) (lf 90169483231246) (lf 1597573)) (node (lf 127005875314855) (lf 13690830915) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512069) (lf 100066832859176) (lf 13490512069) (lf 13490512069)) (node (lf 7315693637) (lf 9371954895824997842998) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111943) (lf 3277077) (lf 108862791794726) (lf 110512261111943)) (node (lf 129753983254668) (lf 918841537910636588) (lf 129753983254668) (lf 129753983254668)) (node (lf 1843405) (lf 131954818023496) (lf 1843405) (lf 1843405)) (node (lf 15906726091) (lf 1130512367248523272) (lf 15906726091) (lf 15906726091))) (node (node (lf 6420178585566483398790) (lf 3342663) (lf 1153030369411907652) (lf 6420178585566483398790)) (node (lf 93694038668630720082395158) (lf 954875284275494988) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 7379472340983537303592) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203773452463) (lf 1130533259983028262) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220749) (lf 3342711) (lf 1220749) (lf 1220749)) (node (lf 1581121) (lf 7084261372214724771856) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 8855401020266358947884) (lf 1843421) (lf 1843421)) (node (lf 17114783987) (lf 140754334695542) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1409392645) (lf 17249067261) (lf 90169885884436) (lf 1409392645)) (node (lf 57727112241161) (lf 16912769148) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564270217) (lf 116559775957036) (lf 14564270217) (lf 14564270217)) (node (lf 1892455) (lf 7896161336625625464904) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3227943) (lf 118759604551736) (lf 11476787339)) (node (lf 130853629149350) (lf 878307492130979886) (lf 130853629149350) (lf 130853629149350)) (node (lf 16174882961) (lf 138552827412566) (lf 16174882961) (lf 16174882961)) (node (lf 62129722466349) (lf 1130493675953225742) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187977) (lf 3424599) (lf 1187977) (lf 1187977)) (node (lf 1515577) (lf 1008922871206674467) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 9371756729744811786280) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175177961) (lf 2097403) (lf 16175177961) (lf 16175177961))) (node (node (lf 1302673) (lf 3506559) (lf 1302673) (lf 1302673)) (node (lf 1663171) (lf 9297933711458680799248) (lf 1663171) (lf 1663171)) (node (lf 17114603743) (lf 9371810776238875213870) (lf 17114603743) (lf 17114603743)) (node (lf 9372058511608756486326) (lf 108860778528776) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 118757322850326) (lf 7231862348606289805445)) (node (lf 1044936279962468516) (lf 963877533244899358) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249124504285601153092) (lf 139649654702126) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911047) (lf 8855401037858544992332) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 3506479) (lf 134153707094086) (lf 95117487743109)) (node (lf 31339638464533) (lf 1080971125033140276) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 7084333437505344225310) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127590605) (lf 1130533258775068692) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1243022085866012676) (lf 3162467) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12953526441) (lf 1080987063388209187) (lf 12953526441) (lf 12953526441)) (node (lf 15101272277) (lf 9298059825442386935848) (lf 15101272277) (lf 15101272277)) (node (lf 68727329300533) (lf 1130534361507938372) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1351717) (lf 1080943082922860560) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 7822284257551779889168) (lf 125908377182341) (lf 125908377182341)) (node (lf 17248821465) (lf 8264961099116549947444) (lf 17248821465) (lf 17248821465)) (node (lf 16443449529) (lf 9002893888271801679880) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 10134610055) (lf 3383707) (lf 134151425392676) (lf 10134610055)) (node (lf 1417261) (lf 900827139132686376) (lf 1417261) (lf 1417261)) (node (lf 1663175) (lf 123157516910646) (lf 1663175) (lf 1663175)) (node (lf 15638257833) (lf 9372026971011221946454) (lf 15638257833) (lf 15638257833))) (node (node (lf 9961376916589078724614) (lf 3408193) (lf 17181868148) (lf 9961376916589078724614)) (node (lf 134702322458773) (lf 1135012670153392192) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 8265096195010743402526) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826438324271) (lf 140747555692566) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10256777044238822162438) (lf 3244399) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362575925) (lf 92368640737296) (lf 4362575925) (lf 4362575925)) (node (lf 2056413) (lf 7379508371979579588652) (lf 2056413) (lf 2056413)) (node (lf 16443547861) (lf 1130537661385048152) (lf 16443547861) (lf 16443547861))) (node (node (lf 125906229436549) (lf 12080930868) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430036103) (lf 94568603549726) (lf 14430036103) (lf 14430036103)) (node (lf 1925351) (lf 9298122882434240004148) (lf 1925351) (lf 1925351)) (node (lf 2056435) (lf 1153011673955860492) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 90119) (lf 14020088513050675347548) (lf 118756651761676) (lf 90119)) (node (lf 8412526040113556504708) (lf 12214362166) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 109961766567966) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925315) (lf 7527136373262611120182) (lf 1925315) (lf 1925315))) (node (node (lf 13356032135) (lf 3326217) (lf 7305793448880598712356) (lf 13356032135)) (node (lf 11068532857727317475340) (lf 1008913530189774888) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1630351) (lf 112163071557696) (lf 1630351) (lf 1630351)) (node (lf 128108474212521) (lf 138004279394331) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96216999387271) (lf 3547567) (lf 1153030368606601272) (lf 96216999387271)) (node (lf 1098979476296204436) (lf 918844288233209928) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1761367) (lf 8855401012569777553438) (lf 1761367) (lf 1761367)) (node (lf 132507192090799) (lf 1130533259848810532) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488007) (lf 3482023) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107757) (lf 105562780467216) (lf 8389107757) (lf 8389107757)) (node (lf 2056403) (lf 7084369473998944649260) (lf 2056403) (lf 2056403)) (node (lf 139104664330421) (lf 1130534363923857512) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1204363) (lf 14093884496544902398014) (lf 108861181181966) (lf 1204363)) (node (lf 6715398561535624495238) (lf 14362632278) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012103) (lf 117659019165736) (lf 15638012103) (lf 15638012103)) (node (lf 15906709733) (lf 8265060184905422045248) (lf 15906709733) (lf 15906709733))) (node (node (lf 900799099506311300) (lf 3408159) (lf 7231952430489609371686) (lf 900799099506311300)) (node (lf 61026049777679) (lf 1008913530458210348) (lf 61026049777679) (lf 61026049777679)) (node (lf 1646737) (lf 123158993305676) (lf 1646737) (lf 1646737)) (node (lf 9224444023324234301610) (lf 1130533257969762312) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 149534722342920) (lf 3375437) (lf 1153055658179723332) (lf 149534722342920)) (node (lf 101717107859607) (lf 1008918479804039244) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 6715398561528040243240) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856946281) (lf 16845832248) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 34636696838159) (lf 3391869) (lf 34636696838159) (lf 34636696838159)) (node (lf 175926223028280) (lf 6420223621556246741008) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810637) (lf 9372026947921477763116) (lf 1810637) (lf 1810637)) (node (lf 17114783927) (lf 7305586267904576503816) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630814725) (lf 17249067233) (lf 17181081620) (lf 4630814725)) (node (lf 10920940896786378440712) (lf 17047249022) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5167996939) (lf 139649520484396) (lf 5167996939) (lf 5167996939)) (node (lf 7986864231) (lf 9298122893429356281928) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740152582149) (lf 3162411) (lf 135252279214136) (lf 24740152582149)) (node (lf 3691421747) (lf 1008913530592428078) (lf 3691421747) (lf 3691421747)) (node (lf 5704933395) (lf 138554572243056) (lf 5704933395) (lf 5704933395)) (node (lf 110016382146554406048989228) (lf 1130537656418992142) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 82814444134824463330082835) (lf 3391835) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11511056563710617616424) (lf 1135023667417153620) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 53332287332425) (lf 7379562412976084877352) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577896691) (lf 1130533261190987832) (lf 16577896691) (lf 16577896691))) (node (node (lf 1843345) (lf 711647910458277904) (lf 1843345) (lf 1843345)) (node (lf 46734412128261) (lf 7527055287578597376016) (lf 46734412128261) (lf 46734412128261)) (node (lf 1826975) (lf 8265096203806836424750) (lf 1826975) (lf 1826975)) (node (lf 17249001705) (lf 134149546344456) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4764803079) (lf 3260675) (lf 1153029266813255702) (lf 4764803079)) (node (lf 1400875) (lf 1135014319085289502) (lf 1400875) (lf 1400875)) (node (lf 13758980293) (lf 116560312827956) (lf 13758980293) (lf 13758980293)) (node (lf 9076870068535266164902) (lf 9372026965513663807564) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758472325) (lf 3424567) (lf 134154915053656) (lf 13758472325)) (node (lf 93091568025198314593337380) (lf 900827140072210486) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726246480931749908) (lf 8855247890182446678046) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298240007368016167084) (lf 1130494776001740822) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12147925125) (lf 3342691) (lf 12147925125) (lf 12147925125)) (node (lf 499739) (lf 1144037461594194016) (lf 499739) (lf 499739)) (node (lf 1007709) (lf 8265096200508301541416) (lf 1007709) (lf 1007709)) (node (lf 13724936101522781667380) (lf 140754334285892) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 88255274378863047984037892) (lf 10603749406) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 7822338300747308433424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942181) (lf 7527172400960118521908) (lf 942181) (lf 942181)) (node (lf 1153056760913527000) (lf 9002902895471056437256) (lf 1153056760913527000) (lf 1153056760913527000))))) (node (node (node (node (lf 286739) (lf 114852565098911132447113276) (lf 134149814779916) (lf 286739)) (node (lf 88859811084653856798556166) (lf 12885450816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 123155906297886) (lf 48933166964745) (lf 48933166964745)) (node (lf 8929278100447367282850) (lf 9371846809433940754486) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 40133315338247) (lf 3326223) (lf 1153040262869221412) (lf 40133315338247)) (node (lf 130303739125925) (lf 1135014319756378152) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040681671) (lf 131954281152576) (lf 16040681671) (lf 16040681671)) (node (lf 8855486620552901755048) (lf 1130485978969063432) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96217938911371) (lf 3260741) (lf 1153052358839484472) (lf 96217938911371)) (node (lf 31339772698647) (lf 963880277192015939) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 9298167906335885885470) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114734831) (lf 11140382747) (lf 17114734831) (lf 17114734831))) (node (node (lf 819742003734659206) (lf 3309941) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523358271) (lf 117657408552976) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 9371810775139363586092) (lf 6510321749) (lf 6510321749)) (node (lf 69826975260727) (lf 1130537662727225452) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1597587) (lf 141304358953183) (lf 134149948997646) (lf 1597587)) (node (lf 8486322024707295297670) (lf 15033720928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564270277) (lf 139649252048936) (lf 14564270277) (lf 14564270277)) (node (lf 16443613413) (lf 8855392024062220468288) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812294115631236) (lf 3178789) (lf 1153030367398641702) (lf 900812294115631236)) (node (lf 11142328850567594852366) (lf 1144008874291871788) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15101173961) (lf 117661971955796) (lf 15101173961) (lf 15101173961)) (node (lf 68726792478797) (lf 140754333794312) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956877) (lf 3490125) (lf 1153051260267364422) (lf 9731956877)) (node (lf 135801968418967) (lf 1135019264605519939) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 6715425583125804515368) (lf 135804653068487) (lf 135804653068487)) (node (lf 202317723713640) (lf 16846225512) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 10551960982613777399830) (lf 3506557) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1597507) (lf 9297915697060171284496) (lf 1597507) (lf 1597507)) (node (lf 8523620447) (lf 7084369475098456277038) (lf 8523620447) (lf 8523620447)) (node (lf 140204310421719) (lf 1153011673687425032) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 13221568645) (lf 17249050849) (lf 90170020102166) (lf 13221568645)) (node (lf 101716168335497) (lf 864780749256523806) (lf 101716168335497) (lf 101716168335497)) (node (lf 13758980235) (lf 109962840309806) (lf 13758980235) (lf 13758980235)) (node (lf 7986798631) (lf 9372026963314640552008) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887797121270128132100) (lf 3391789) (lf 127556503011396) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 1144021519413788718) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 7084306415907579953182) (lf 16309215443) (lf 16309215443)) (node (lf 139104127639725) (lf 1130494775867523092) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12013723795) (lf 3375457) (lf 12013723795) (lf 12013723795)) (node (lf 12416639157) (lf 1008923977362178134) (lf 12416639157) (lf 12416639157)) (node (lf 1549291054346977352) (lf 8855301938875533361192) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577880243) (lf 140754334187576) (lf 16577880243) (lf 16577880243))) (node (node (lf 319523) (lf 783705504496336912) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 6715425569931664982032) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 9371909855430677545006) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16577798329) (lf 7305739390291907379208) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2617434119) (lf 3326211) (lf 101166076067876) (lf 2617434119)) (node (lf 90068884478223274941366282) (lf 878296496611885096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480325) (lf 138550545711156) (lf 15906480325) (lf 15906480325)) (node (lf 13282160193960349040680) (lf 8855446078252865290324) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1171471) (lf 3359035) (lf 130857453863016) (lf 1171471)) (node (lf 134702591025331) (lf 954868679756505152) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510599237781) (lf 9371765731446508404766) (lf 121510599237781) (lf 121510599237781)) (node (lf 9298240007367613317292) (lf 1130512368188047382) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087049461892) (lf 3260777) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1007679) (lf 1135039055815114819) (lf 1007679) (lf 1007679)) (node (lf 778267) (lf 9371954888128416448552) (lf 778267) (lf 778267)) (node (lf 16443662549) (lf 1130537660177088582) (lf 16443662549) (lf 16443662549))) (node (node (lf 95119098552453) (lf 13087604776) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 7896161305839299887120) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 942147) (lf 8855337974269622157364) (lf 942147) (lf 942147)) (node (lf 1153056760108089528) (lf 9002983960264349253640) (lf 1153056760108089528) (lf 1153056760108089528))))) (node (node (node (node (lf 1138821) (lf 1153060609606975708) (lf 81373390077966) (lf 1138821)) (node (lf 96218610196615) (lf 13423370312) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729259970569) (lf 94569274638376) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 9298122883533751631926) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205152082650513412) (lf 3490065) (lf 1153055656032239652) (lf 9740205152082650513412)) (node (lf 129753983303844) (lf 810742501865848876) (lf 129753983303844) (lf 129753983303844)) (node (lf 16040648847) (lf 116561655005256) (lf 16040648847) (lf 16040648847)) (node (lf 7449960523) (lf 16845438984) (lf 7449960523) (lf 7449960523))) (node (node (lf 10671480967) (lf 3211591) (lf 8707755023276515573828) (lf 10671480967)) (node (lf 65424633258023) (lf 1144024264971190307) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215151126) (lf 6420241649148895789096) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203773485231) (lf 1130512369261789222) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870386419851398) (lf 3252619) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228243487) (lf 139647641436176) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 9371864818334892130348) (lf 8389369941) (lf 8389369941)) (node (lf 13798732086116386390102) (lf 140754334629998) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1409359877) (lf 1153061709118619870) (lf 1153029266276384782) (lf 1409359877)) (node (lf 57727112241189) (lf 16107462768) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 105564659515436) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547813) (lf 9371954901322555981888) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033287691) (lf 3326245) (lf 1153055656166457382) (lf 5033287691)) (node (lf 131403384971407) (lf 819750800632234030) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174915729) (lf 139652204838996) (lf 16174915729) (lf 16174915729)) (node (lf 62129722662957) (lf 1130531059214909452) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731940489) (lf 3539285) (lf 1153056759033544792) (lf 9731940489)) (node (lf 1107986675685277846) (lf 1144026468625399884) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9076798002144061571222) (lf 8264952085320225423400) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419363561) (lf 16846323828) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14966579351) (lf 3408255) (lf 14966579351) (lf 14966579351)) (node (lf 680003) (lf 7084324422609508073488) (lf 680003) (lf 680003)) (node (lf 8523603999) (lf 7822284274044454305838) (lf 8523603999) (lf 8523603999)) (node (lf 140204310323383) (lf 1153012773199069192) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074183301) (lf 17248952513) (lf 91269531746326) (lf 11074183301)) (node (lf 128105521160357) (lf 918841536971112478) (lf 128105521160357) (lf 128105521160357)) (node (lf 42336231399437) (lf 123156980039726) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 9298113888429124780108) (lf 15638257863) (lf 15638257863))) (node (node (lf 11610988683) (lf 3522861) (lf 118760544075846) (lf 11610988683)) (node (lf 1482805) (lf 1008905279020490804) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 9371702681051725103134) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104396091597) (lf 1130512368053829652) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1220629) (lf 3490145) (lf 1220629) (lf 1220629)) (node (lf 106115288703145) (lf 1135024766928781398) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564384981) (lf 7896107275837910876200) (lf 14564384981) (lf 14564384981)) (node (lf 68727329415253) (lf 1130522266879852612) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1368227) (lf 954842291477438480) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 9297978747454954586128) (lf 125907571875973) (lf 125907571875973)) (node (lf 193520556802136) (lf 9372026949020989390894) (lf 193520556802136) (lf 193520556802136)) (node (lf 17248985273) (lf 7305793433487435923464) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 127554355527716) (lf 10134560903)) (node (lf 11745452171) (lf 864783498371137576) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629957) (lf 112162400469046) (lf 130306960629957) (lf 130306960629957)) (node (lf 13282160193960214593576) (lf 8855446079352376918102) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 25840603750411) (lf 3522875) (lf 135255768875116) (lf 25840603750411)) (node (lf 101716973625493) (lf 1008913531800387648) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 9371810767442782191646) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826572574823) (lf 1130534358420930582) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 30238650327047) (lf 3244397) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056371) (lf 1144052854756982908) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 8264925065921484406828) (lf 1827037) (lf 1827037)) (node (lf 16980549861) (lf 1130531064315183192) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517413499013) (lf 11677319203) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 9298239956233342550032) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990885) (lf 8265060178308352278580) (lf 1990885) (lf 1990885)) (node (lf 1040507) (lf 1153051256106614792) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1138823) (lf 69826975227999) (lf 1153011674090078222) (lf 1138823)) (node (lf 127004935774343) (lf 13691805772) (lf 127004935774343) (lf 127004935774343)) (node (lf 119310502125765) (lf 105564391079976) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693605) (lf 9372080996614564446262) (lf 7315693605) (lf 7315693605))) (node (node (lf 92918464454789) (lf 3277079) (lf 118758396592166) (lf 92918464454789)) (node (lf 1433647) (lf 954857684640227372) (lf 1433647) (lf 1433647)) (node (lf 1974477) (lf 138551887888456) (lf 1974477) (lf 1974477)) (node (lf 15906726059) (lf 972852292208517128) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 3457353) (lf 8560262135479863541828) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 963882476215304259) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 7527046293573482151976) (lf 122610110881991) (lf 122610110881991)) (node (lf 16040911023) (lf 1130534359494672422) (lf 16040911023) (lf 16040911023))) (node (node (lf 1810581) (lf 3449251) (lf 1810581) (lf 1810581)) (node (lf 1441187619047702584) (lf 7822131135164449013776) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832804045) (lf 8855446056262632734764) (lf 14832804045) (lf 14832804045)) (node (lf 16577880279) (lf 76974940848136) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 2483134469) (lf 141304359002353) (lf 91269397528596) (lf 2483134469)) (node (lf 31338833158153) (lf 16912449603) (lf 31338833158153) (lf 31338833158153)) (node (lf 15638012041) (lf 117659287601196) (lf 15638012041) (lf 15638012041)) (node (lf 7449944167) (lf 8855392028460266979400) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3260711) (lf 127555697705016) (lf 13624270987)) (node (lf 130853629149326) (lf 900815587817930787) (lf 130853629149326) (lf 130853629149326)) (node (lf 16175079569) (lf 139652339056726) (lf 16175079569) (lf 16175079569)) (node (lf 68726792429645) (lf 16845488142) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1204243) (lf 3178841) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 1008922871206674499) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 7084369471799921393704) (lf 1777753) (lf 1777753)) (node (lf 17248952557) (lf 1130511270958104632) (lf 17248952557) (lf 17248952557))) (node (node (lf 1581215) (lf 3539327) (lf 1581215) (lf 1581215)) (node (lf 1728707) (lf 9371720687753653223440) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 7822338317239982850094) (lf 1827031) (lf 1827031)) (node (lf 17249001717) (lf 118756383326216) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1105927) (lf 3195139) (lf 127553416003606) (lf 1105927)) (node (lf 1044928033423917192) (lf 1008913529518686238) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249052438445024641036) (lf 100067638165556) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040911015) (lf 9298122895628379537484) (lf 16040911015) (lf 16040911015))) (node (node (lf 11611021453) (lf 3375413) (lf 17181491270) (lf 11611021453)) (node (lf 64325255864357) (lf 1135006073083625524) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 7895990176750040891422) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127590573) (lf 1130537656821645332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10182981059645083369476) (lf 3195235) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 864792845495992488) (lf 1080987066810892384) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14564368585) (lf 9371846801737359360040) (lf 14564368585) (lf 14564368585)) (node (lf 68727329169461) (lf 1130537660042870852) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29140078370853) (lf 1080971122617221136) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 8855301925681393827856) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843417) (lf 9297978767246163886132) (lf 1843417) (lf 1843417)) (node (lf 17248887001) (lf 1153029265873731592) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 135250937036836) (lf 11208351879)) (node (lf 59926403964965) (lf 918841537642201128) (lf 59926403964965) (lf 59926403964965)) (node (lf 1958091) (lf 131953610063926) (lf 1958091) (lf 1958091)) (node (lf 128108608430249) (lf 9298240000213807661152) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961448974183116652550) (lf 3440961) (lf 17181884534) (lf 9961448974183116652550)) (node (lf 828761849185206420) (lf 1135012667535679552) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9003002018649834406036) (lf 8855392005370522796062) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 110621361578709332567834670) (lf 16845668388) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 84023517546408279781031942) (lf 3285391) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575917) (lf 94567664025616) (lf 4362575917) (lf 4362575917)) (node (lf 1827027) (lf 7527082324569524437036) (lf 1827027) (lf 1827027)) (node (lf 16443547829) (lf 1130538760896692312) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641602578041397330052) (lf 12080144436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503777927) (lf 95668115193886) (lf 15503777927) (lf 15503777927)) (node (lf 1990887) (lf 9371909858729212428340) (lf 1990887) (lf 1990887)) (node (lf 2056427) (lf 91268860657676) (lf 2056427) (lf 2056427)))))))
set_option maxRecDepth 524288 in
private def p41272 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x406463a8c21064e099431585a307bd22de03084871d7e19941dd808d011e017c80b91ad066240c448688b708052436241847d0a4a14ac1f9858b033e243280bc061011e023433284870776017c8e88403116e40c4198805f032e06fc80b51d1811e023406783f318ea085461048ed92fe23b2067c0cf2037018c0338061203546ae1dc91d0819f019403380cf235642728e9c4c90b1546ae0678309023e019c03091ab204e017c8e151d187ce126c1f251ab819e019c0309027019e0c24033805f036a0acc7958cf706f5033e032806100be033c18491aa819f019403080cf2339263e2cf858a819f017c33280cf011e018424383bb0186409475f841d080611f4241852b0b1611b464a9019019630e4138829492f326844bc486d90da263a8dac47d090614ac2c5505b916225aa80cc63900b60f8a067c30900c6019c06791b520b6018c032806100be46b480c51cb929a24428e4c19f0b1546d60678309023e019c030805f238646d481351c3836a063c013811ca36b0c24067805f00c201948d55019890e4062458c9a3116146ae8d6919d890e4082067c309019e405e047811f00c60194033806100be406c0619017204e06d40e58cdd232716740d150178776121c8108665202e40a482fc525084a100a80bc4871d7e120c23e83bb20be100c295858b033e168c80b918b89b6325a82fc4871d7e120c23e849b094a0fcc0ca8151029221942c5901704f209c42d485a309b61bac651845b205940be0a5837a916f00340058001084a109c814902b0c2e19048c580cb0ce625ac43088b11216079c1e7901d09aa136c26c9017205e052402b82fd02dd21c643888b6921b023c08f806500c2017c1dd847d090e120c75f90212052405c33284db0806141c295858b0bb6464c22a845b098240b4486873d2055415e30b867323120f3a527c97f1285243630b800d000246441e748a5a33a2292444c2f30c6e1d2c3c4487d83de00c2432c487239111668e188a487971bc415f40cfa39606fc52783090186018c032806700c2017c06784590796072443282712036337467b81a30afa0dea43ac19719ee0fcc795837a90cb2ff462081990b6e47421e5c30903920f2c13888652356474c66248658ff6417c1bd848719ee416a1e5c30917fa311c0cc81ab10ea417a067c08d239606fc527808f0186018c030800d000e000406783cb1112219448683cd0c3a188482b87f7236a301c61c8c95033206ac0e49175114a326c371887d0b1e327c4d28806a3a716c40cc91d18356473e452887d239b253c2e951cb837e293c184808d011e030c031806700c2017c0659057236a32542d381a319ba406e82d8487203546d60308063061207248da81990b6e06ac452887d129e018c033805f0936472c653848720b6174c66e858d0345472e031806700c2017c80d9027032e109c8e5505780be0184033806500c60c2482b905f236a06640d58875915221d447391cf090e427282fc7fb2036409c810819719ee1704298837b056a20ea82bc05f00c2019c0328063061246ac6508cad033206ac2d388a9034621d466e88e720b6415c774901b084e0acc82f837b231647328e7c7210b8a0acc3fd883b0f160dec8e6c2c50645472e8158531231640c28e4c485057d462e320918aa38b1fec117865f0cc620ea8dec663045946c60eb822e99ef053c0c74cdd8292063a667c1c11809293e8de839307220e241ca808d011e030c031806700be471467b8a4f14a6333c66e87210ff646c40658cd904e20afc14a837b022607bc018814f090e416a8e2d1bd07220e241ca808f238a313461b91b91925471e08d82bea38b032c8d851c3936a253a8e0c16902c600c28dfc1ef052946f61c98391037e2ffc1c98395235646ee42491aea3731c848dbc11b235309c415f43cb801a001c00080cf23520f2a8dacc090936301a8d9d19f0ba546c6643849b190946be3fd85c50e4220e28d6c1d70cca08ba8d5c1bf182946a64868997111122764bf889c92ef265c4bb51a78ff220628d2c9a31215468e332822ca343253c49cc9b51271233e4d488cea33f451c4a8519d936a269249ec8751279466e60a9199837e324a8cbc911129a22d28cac5a508f5464e0068001079646462a6918f9216268c4a0518d86ba1a343f748358ff620d28c5c00d0002185c1e686732313242c4d1896aa30f0e3c1cc8db4a30b1a6c373518393661cb28c0c271057913b6276858aa2ff1aa48ba49b3936626d44c0517d935a2616396887790ee26128bdd13d134945e619d8375058545de0ec81db06f545d61388298a2e722e44d08908a2e3113c2c5516f8ff21b8c40d515b8712456a463c0ef10ee22540924897a2ba0e8243cc879112d217642e88c704dd45b60f68294a2d723f4470c9a911c145a61de83bf0b15459e2628516a293452439851658d760a228b1c6bb10194586164915f84e20dea8aed14711f9456e1638320a2b318d41f25157934222e28aac3a9074d24161d0887b90f624124aec85d12ba17c246dc98711b5454e157898111b326d446c5151829200c28a7c4c909fd45361228730a2971cb440691499306451e4d489a6a28b06641c683a50362450e47d9141936a229289fc9bd115b2564456513d936a26ca89dc3a5075326cc4da88fa874f0ea41b083a68baf06642d8838d035d17562eb85630ba9) (q (ReplayFast.packedGroup 6 0x75c94d52fd89c24bee4a88933935224ca939c3b10c2e49ca976c3b325d91d263a4858b02a2134a920c14d0b1513de27b9240879f0ec41e752f9839e0842961c1cf0c8a4b0a97bc3090f35484e3219212845f020c0eb8331045d4bd632183eca5e7185492351a383ae468a978c037012d4bbe0898030a5db142c1f743cd8762185c1e651a3864e468a975c64324f94a6e331929aa5d31a742c552e785220dea4b9c88712e619c2959c721107514be29792b289d313a42c54495892a162a4d1c3bb010a14c4201495f8e0217c44bd89a312bd49660379258a5cb167c27f43e580b20f941f184f725c54b4611c80650c9e4b4282fc5af20bd003e323800e92eb268c4ba52e38896162a970c62109be1da28fdc31123f648aa96fc04f0155222e4d0888a92fb265c4be52dd809602aa21ac62b08692646461876911f2264296dc1b503214b6602780a6932b17148b4443589e610d2477c9b511de0dca007c6930f3626544ce89a311f2257c45185f1001e05f296bc6850c1d057e26d804502bd4b5602580a6a5a7075c8d152d1a4561d143cd92a111854b3e3d683388a0b012c05245018a0215e428252cd8f5a14e2965c3b907c94b262c285810a654b1e024813701494b160248137014d17a62f485e525870c3c10852c18b0a14ca95bc3b900aa4ada95fc29f0e014af6176837aa457073c915490b9216136c4d189410aa14aee0a0817ca5730ecc18d926d25224a1e943891aa56f11e41f152b580c6025a959c5290b154ac62df858a8c9319241f652af9346242c93c52ad80ce0fb2955c79d0c1d4aa6033928ea54f1d2c1bd52a58b8a20ea196c32d06f54a8e210868ea54323e44ce529f9346257c2f8422d83ae08b2488c76310db21b448849939342264a94ec1cf00ca48ae327922a81371a6c37440998132000404d529b865208b294cc3b100760f3a94bc5070612065221ac3b908694a5613c837aa52700ec93c443580b210d2948c1cf0ca20842128c65904a110d621a83e4a51f0ecc326850907dd496e18782e123f6496a946c915134221fc04b528b84c23082944d1a5122d4a1e4a688c0a50b181439143cd80760f32941c6130ce51486290851d0b154a0693d8672a4ff19cc93ec3ed24f7481c4b452798762188426c83cea427221c47c891d07d914ee1dd8423242514e629c857f0a7549de2648536a4eb1d1c31a860ea4e7136c1e744378c6a13c421b515987724562938c03b012d49be2858c98a4db193428883eea4d7491c033926992e2025c442c94d1109499e03b80aa825701240959234a4b7073c92d5265809a498e03d80aaa4c306540c980190216029a07dc0fb117a22364cb888ca4bf006400a818ea4bb00540c8525b8c8a01bc1085259839e0504187821102fa22fc44fc97f113d495e3d287a7032549560cc87f70b5e0e6c413913f035d494e2df83f30a65468e04391a2a4a3171438788329b0b0e041be837f1b09065e02480a5003e03b20c9c1970042064a927c7a7106949360ea805303fd1bbe1c685b123e51bae37785f50dd5492e3fa8599019647b43618289249326b4469c98711a5235e48388d6a48f190c339524584d20aba921c639040d4906275858aa47f05240c8523d8be617d4391497391f225ca0f3c1cd007e0a040f3523b829205ba91cc16b060548de05c811ca46b02e4076523383ae08be331822e91ef0dcc48388f6937313442e1853286430c844dc88e7933e239a918c4cb0ea5262e4d1898aa45f457c391522d83b209cc018522b86220842914c0230c1d489e32883ed87660fb2912c8b3131b25fc4c6522385920dea910c1d70cbe183a90fd15710fd487603a91f8a437455c4b4521984e20aea90bcf4b05ba3b7a90ac4e1135624d64cf8934a2971fd48a54437877210dc909c04f07c9484630787fd0e9a162a907c1cd232e07aa4d3c38b074121ce4d3887312a21742906c3811011482e1d883cca4130ecc1f5520793422452902c1cd03cd20263fa8808a40701dc053520184ba099410b80a6900f1fd440351ff8fea0e1440447498ffa1d242c551fd8c2e104c33951fb869222e44d088e8a3f309c405e811ca3ef1e1c40b51f58b9220e28f9c5650ba147c63fd85c10f7220da8b1c36f06c2458a8f7c7fb0f3a212441b5031871640c23b9c7830ee6183a8f6c3870d8620328f5c3810b2616b48f4c5d30acb0e94232c95712b2240a230c4610aca11928f3c58f0a8e17328f2c7f90b421de440d51e38b321ae48a545178a2e24f445448198b4a20628f0c7f9102e20643a3862f0c1d02be0ea804d0c6e0be412a8204815b02bc00a80ac90c301641f0485f8026218442f51df8ff61e7441b857f0ea5417e2e98829203744f44a748b78c560f7a43ac62d049a1a3a128c1d7064e094411640cf8c32079a047c3bb20bd023680d806500ce22dc84e88b700ce0184813805f023e06d48ed88b7019e023404780671e5621d48eec32b06f5476e05e82b3023921d660e91c3036a0acc10a887518e946762ce81ca916f22dc03280612339415e006800120ad4766168837aa3af0eec2138657080547561648334a3a301640b7503187020e92812c8b111d5405e42b81ca928726844b4486990d2250c2a6490d8292065241dc7fb107522de33283bb019e023404780610116017c2438ebf116e409420e840308fa120c295858b08da) (ReplayFast.packedGroup 6 0x25a9ddc7390d1d4c6626f9318a77318e42178986a0a701fc82953b791de233414453b580a6080a9cec63927394e4602b9390a767005410253b18e960b529d7c22b22c208b29d6c083064e08b29d5c0570c6e0bf410253a980aa0f8298bc41f262d4e9e31c805b07cd25ce3218411007218644b953a584f60dea9d1c6a304f54e860a482f702dd4e7e12491a28133023404c539d80b64b2a4b9c97301294e6e23e851f8a3e14642c55399854e4d1a9cbc41d130d4e562ef8560a72718ac2188986a2b301648ac498780aa261a24ac49109294e4612b862d271f0bdc102538b85be4e2a9c6c62524154e2e31181e8a713102c1f65387889a1a9a812d02506914e1621083e2a70719941155381887a4dfe09e80aca6fb0c3c60e537ba41646243385379887a4b129bbc06f061e4be29bac07926e704f405353718c6e08129b7c13d25a94db6023840903d2416c923534ba69625aa9b5c2c9066d4da62bb8536a6cf01e405553658c5a080a9b1c4c925614d86023862526c20b74438c91310e207a29b0c4db079d4d7e0269326a6bb10a4053535b8092029a9acc04d014d4d5e116822b040a458410153558c7208129a9c63904054d46976850b10d321a448c534f809a07fa9a6c5bf0a654d2e45881e8a693013405253478c8a08f4107534580ca08f497842b98572471632f91b0a0a70ae48e25051a0a2142c82944ef8062060408e44e989de13a2994d32924114bb603892eca6871db430753338d3e4cca9a0c5d111e6254299fc66304554cf6168861ea67709e430744ed833e13b43a4533982aa00c299bc4f907cd49fe321861724fd4cd63519333817609ea998c907265f4624336532d8f0213ea995c7c721014ca65278918a64b4a3c2849324a64f01dc05253259232293c2a7491580de2452485c90b120d4c8e2a08c26a6430c4c2868c7aa63f481c913531d82ca055298dc6150ce54c6631083cea62f13cc9655315a0ea143483f52d18b8e06ea07fd2d101fd4c4e027862b07c542361648300a0a714448465051a0a21424829530585960552981c25300f202a28f1d1e320dd4b4644688628cef01ac4da46758cee179433a52b992d219b28acc4f922b14a5e03d9164a4eb17240dd5273889e0302781cf030b1549be3ec8502a4db185c338526b8cba100a930c63107c5492e2848c98a3ef1a143e687d90ea6183a8f6c3090f79478e83b823b20d5471632f822aa387199420151658cae100a3a4d1690e910f961dc83e4a2c701f4930515b882249aa667c7f523c526d632293049353103c93749a1870e492a4cfc07d238526660eb91c4932f0e1c8b2498787724c0a4bfc083252d259e18892d08bd301bc2f44965877249d24b1c073257125861d9926c819f073406749598fea47b24abc59322c525363fc91f69297072466741ab833206aa0d8c1990361203e3fa880e83d707340f541e9839a07a21e4c3b107910f461d883d092930cfc8ad41b3833206ca0d7c199035d06b60cc81ac8427073c10943ef87660fba107c1cf041d08360e7820c904b1fdc412482b8fee20aa413c7f7104d208e3fb882290171fd440543f187660fc2406c7f5101920a63fb8828920f104c9394899920e226247ac95911e924be4ac895691f32564497486791f2219a437c8f910dd223e47c888e910f23e444348cb929a232a435c94d10d5246e4a6891a91432534450492d930e24b248fc987123d23164c388c4912b261c44a4147933e051a471c99f11c523ce4d488f2913726a444d4929935224a2490c9b5124123964da88e4928f25fc4cc4449932e1122478c9a111e1216e4d0885a8be3259c2f8494592ca17c2492c9630be1248e4b085f08aeb252c2ba4921928a15d247ac9490ae923ce4a385748893248c22448f192421122465c92508910dce47a8372919323cc1b9489b91e20dca137c8c904dd219e465826e828f226c0a3401390ce004a431c8630025216e42d801290d721ac009486f90de004a988c6050dcd19260368648a55301dc963529180e64a42921c40f255148c60ea92428c3f1ff491841e78c3e079a928c7fb24a1489e039922690331fe440c48618772218245bc3b9116d023e042808e90eb196443a51db80fe476a3a9c7fd0ea509ee0ec827a90671fec41948378ff620da41cc7fb107108ae0eb822a8453075c114420783aa081a102c1d5040908060ea820084070754101422783ae089a1f0c3b907c10f9e1dc83e68d4f1ffc35348178ff2205a40ac7f91029204e3fc881288070eec20142d583b60b52269c3bf09a507fe0ea81fe90371fe440d43e387720f8a1efc3b907bd46f604191bca567171495949a38cc2268a128c08304a147d63fd91f4a35b021c8d65019877240628b7c5a522dd4c0e23883e2a5030dd419a43eb8c860ecc94083eaa543104c95042118c8a073c9818210a61f1c9c33652c38aea0dcc9618948a61b02cc07f5273808a49ca4a1c1a5039522e632188b91286491a95bc631256d4b0e4ac88f4a52f052498648c391f2230a48ac23b258522e60e783b311722454108929707dd4c361988194a6170c941bd53098756072a451c7450a220c6c451521ba43619c2983c5c110754a8602291fd231249ca92dc23b24b5228e0be879b2542228a982c23b24564c0e90d8672a37b075c19891bca603161429e52ff83ae0ca43318228a537))) (q (ReplayFast.packedGroup 6 0x48c2aa9c7f910361b74366858b099e183aaa8c39b228244f42db9541035e1e2c0b88536aa9f1c7410c9180aa9b068c8ac9476aa9716442e95549a0324adc14a55478bc61302aa2c16903455336164816b2999550e4d8887b206155061cd8826aa7f085419953d78b664f5aa9ec5bd106d54ee1bf839ea90b0f7c2d39484aa7316dc8a0913d035e0c4c4135537823606eaa9ac5af0ba154ce0b5878109fd54c616593eaaa5f037c8b0857d034554b6388884523e93ad675a858aaa57062c96845178a2e06baa94d13d105220942b7831711dd549e1a183a6aa4b16c43fb85d320be253c3789141235203bc0d855238ba2548680d8826a2cf15048b3551f871e4fa2a8ec5c9106d546e3bd8814aa331c3c8fa551786ea07b414b53eb857a0afc05c93eaa7b74f6c180551586b607b49ed93eeaa271c6c3d18832aa2301fc919550f8dc62062a86c7150c1d542e2e581caaa13473c0d855078e2220d2955c7a3255554160298293040d11de225846d0b1511a623484770b15540e31794c6a2b700ec30b915a8dff1a4c37f550182964ec29a3c065268d4cbe30b932f252553fe21494dea66f016499b530f8c264c3a29dd2970b7e10b4315853b2626167c26492e2a9fb011c31283cea70b18ac2109385010e4b2c8b294fb8b3e112c9b154f98cb2094c98184b70d1d53de03b890ca50f4bb49439376a4373e84815823d2041083e90d820e84230c3c10854f588de1b92a75c62529d553ce03d80a6a9e3038c37254ef866e46b2a75c04729d548160238625240953b623a86e4a453009491454eba416465c90254c38862530a82dc6e501d21b9a067d05b019d53a630b920aa9cf1a6c41687330e4553962f9809aa9c7107497054e1a3662032970c46f203106a602981a8a58721b497041a98c660a4c10141a7834e06a496154df8272012405454dd8b6e06c2a6dc613047a19c2a6cd14307454e0e0439382a9af23f41cf54d591de253aa69c7a50a6553460269372a97718c402784332975533e41e8816a7bf16dc9ef54cd869e0c0aa47c057291d532e26c8a8092e7019c4b94099806a0262a64c06707dd531e34d9220a98b0ee41dd8440a98718c4a5d54c18c8219caa5fc1f7052952f6318842f297711bc1f154b980ce08fc04b54b78472025aa5ac8c112360fc2a59c3111a5d52c6907920aa95f16c4a3f54ad8cb208aaa55c523066d52a61dd8498a94f0e341d1494d8b422532434c50910d24a3aa52c2f904012f165e485471789528e1df83bb0a695286318862f09f5527e2c988971019527642691a6a937170c3d6818b0a6d526642685a9102e469c3b6948aa92f0e2418e9495874623fe47388fe8d431ffc350858aa92707640eb82ba82db05b43c08500a923060c0c48030a91f0bf4a34548d84ee0afaa45c6d30d92183a3bac7750f0a183aa44c5d5024a22644ad5487812204a2a42c63522b24b2ca41c0e7034552062c285810a6d51fe0d8828b88b21742143c28b06ca0a1aa3ed13d22820e6ca2281b10de203bc24c53018b7e4c0424c547b899216fc1f9855524a614d4a3cc78b02e24952a3bc44b08f5026e39a809aa8eb42e485e84151f7151ce2d1884f28e31de440b546f842a0b0247ac7f511e951b62d491a6a8d70dfca1754698c6e081aa33c5bf07fa1262a32c7210581518e3d285c1106d51860868713057d494642287a524a1517e3d292b292b316444398958a8bb085419c545b8e2220e247ac8f51019516610a9457a5020af22bac87b0ae951561d48826a8a7236415454518cc608a2a27c269134151362688154836716dc1cd87950365512e03f8226a893268c8e18334a88f1beca22c39b0b6e20a2a21d0c110224312a20c45301814a162ff9284a87f1664406482b8e9a134a0d9c179105644fc0d9543d81de0f2aa1dc8dd055d50e62e28838a8530e0c163834103be0b94a14828aa86f420487c94358c66080246ec8ad11b950ce2b1880ca86318dc319881aa85f09a4144542d8d861664407542b8b322562a14c8e311a1509e10b8030a84b2114388924ea8471a2c132542182ae138aa0fc84f283b1dec40b410588a60414060541b84420ccaa0cc86b12891b2e36a86cb0c1d505e1c78826a7c30e143af880a81bb460c396856b27c2260a069c0dd01a55056138810d0e420afaa09c3450741504637d882881a7034c018540f85920c0aa06d15d1015502e31892ca91eb23d44d75409912e202aa03c78b02e20ce2a02c21b0665500e8ae880ca803213c2cd8816a7ff4f5422e53fd8cbe08a29fdc711057a01fc15f53f9a27a20a29fbc2cf099a05529fac23521414fce14a93f18c6608129f7c1ed06014fb62648534a7d701fc01853e98df6460a9f3c6d9234d4f9636d93e381c60a628c1d18310514f864948462a7bf0e6c413913f03614f7618293db86ea0a5a9ecc56b08c54f5e3ca8826a7ab23e44d753d38c6e08029e8c9ad125a118a9e7c295279b09d437253cb89f6016493053c980ae07fa9e3c1710f160cda9e2c21505754f0e3168200a0b3032c07a81b11f6b049444a88aa9f4f4c2c1614fa5a0b23e9c03980711f493e9e82c8fb500de3e9a82cc06300ca019c82c519189b601148c883cea52f10b494b52a38c564a8a812d38b05be40929e0c0472716465c93c515180fa45429dfc14d00614ef60a582d4857301fc15c40998132) (q (ReplayFast.packedGroup 6 0x974132809d133153161c087a72b960e9447e91470f3a1e8c1148d632ab24f6cac581f703f209d49559229014a5312aacc7fb0d521b84368961290631a349b2482d8ab65562276c97f05da31ac6629601105a13b4341877f0fda157c41895bb09365872ab1c20923a920c63bf8683070207e418082c92b9655d2276ccc518d60bb44bf9601106220b437883810ff613b48c295632b960e9448088772b76586c334868d0e564ff435d8d771b12585c690561b8702572c1d288fd228e580c3fd87ed0ab6157c0e5961d0b4e586cb0f843d04c5587e15c8999010606eab0dd5ff059a0b2cafcc4d325c5558e37882c9066e0cd410481d70cbe020c115868d2ac6586c3f6855f2c3a169c181837b033a5764afc561d870257744d8887b206235dcac38dc0abbb55f46c895b32bb9586e1c087712c0626c443d9031158e183c351837aaac7367c6e8838b04d240c4ab182aa89db20c441687fb09da586a6b1ce111b82585c6b1561b8702572c1d288fd228e126cad344ed85920cdc19a865f010608ac0f693ef05fe1f540a4868d04ca02841bd922d077e0ef41dd853309d958663aa87811016165c737560187021014b0086110d061dfcaf587a72b9658641d288fd198231048a395870d76569c87c83d50c6621c2b0cd5cb070207e4abac3a511fa451cad386e12ae9585e105834321315806b0081caac2b171441b56018ff654748bb91df0cb61c54519860e92ff58046628c6b05da4acc4bf81caac27203495596118b1a45a2b07c3752675583665c8179181d25fe8d787bf2be6046c4bf9536ac170dd41805609821e00c2a54c3bd295125fe15f82c106ea25fc181560788de1102b01c7550f02580a8b8c7fb0376067ca48852d22e158161668752ac07202440586bb0b2e3662b00c72119894b0e9618044abff0c041818057040521c684090c921aa43d49c68047048221c25afcb5f16c6183aafec6bb1b2157ee73195871b3d477e166877123bd57e6217847aabef1c848db81caabeb05ac2d181a305260c1aaf9c7a5260d396e73b957d1cb557c622886a6abdf0b2c01855ed84e2169c075915f05360bc40d155eb8efe1fa2af4d15f22ee0b3430755e78b32165c72a431585520c540d555e5ab6a072aaf1c5a703451d362d3917722d2183c166874d06f657642c555e18186068aaccc1a906091ede3db9598abbf085c08a82c085db331463584a505d9577672a942b1b31576e15e95d7057d5766226844f04f54cee8bb933b06f5572e1c595caabaf01fc11655d59a42561c6b155d384ce0a6aae8c1ed04bd573e0ce829cab9b0a4c18255cb871236c2ae4c2cd06f5571e07a81b0ab8b55bc18255c386f645dc13a860eab8345a491655bf92d2481c32455ad80aa0f9aad5c027032956a63a6860eab3f01d493a42ed85da323270ac20b2149359e03c822685db56a43548381067a0e9c47e9147101220343aa85972b5a1aa41ad8381067a0e9c47e9147101a1634ad587cb10121d542cb92b311f623641a787fb2b4a03acabd81a3039638546b38dc705da17241c4820b06f6567c41d55bd83460bb48af55ab8d520e0419e83a711fa451c406859710121d54ad595adab5a1baaad5c6a907020d6c19e83a711fa451c40685990b1a1fec8d795ab03961724a8e91f522d245dc3e7869b21ea4aac31986e1210208dc6b155bb9b3e561c24d8e62ab7302f413d55b78b3e55faad7c2eb06f556a61c0833d2b520e9c47e91472b5d56d62e4883aab67165c35d880cab6305ac0d155af9982569462086bb21f220343eb85972b5b55ec65855a9867a56a42d380eb03460bdc14e55aba14a072c97f951cab530e9c47e91472b4f0e04ad2ccc12b4755f465355a18e3a183aacfc6f12b3b099c155559ba3ea072aaccc7b10c1d559e3619566ab2f21148d7559581960492ac9c275270d55ce2af9572ab231e9c95948978712225aac7c5b503615636378872cab1703ac14c55898e221d0aac3c381285626844d8836b2b0b21ec1d2558391a651aaac0c1790b6a06ba8a4c6b9229255f2abfc16b01d6068aabec6b9287d55ee2af816b2ae555e60fa8264aaef030c0b381a2aaeb0f5431d557387a61402ab8c60f2ad2088c19a556f86ea0a6aab6c6bb21f155ae17f81dd050d55a63d087ab0c1d559e0658288aacb022c094556391b223eaab0c19d05fd1c16382870b0c1d557e0f68264aabb07e4aadc271052d55661f985388e0f1c1c386860ea0b30e5c82c554187324fa282fc7f720bd4cbe20c932ea9f310fca7c52878ca24a1a8c5c4152315536e32294daa93f0e04a4f54b780ca52daa5cc40f29714db6312936c9217104c485527f881249faa66c7812999521631a9484a8230e64a0855338b4654ca8b3c5ad22cd4c3e31f930ea7331854a60538980ce4e229a2c419268925ce1218972a5b701f496d419b80ca4e620a3c19b028d09be0e8826e90cf0744433485d83a22172224c3b50891232e1da88ca91e30ed447855138b6e55029ebc39527ad53fe2e29512a9cf01eca7f538d808e4e32a52c65b29cd52762d4949ca7c318dca5253198b2e4f82951c65725454a4e20a9292808b011498c542d870e50b298bc059262d25860388960aaaf225c8ff55378b8e54daa82c6332a09540617a9500a66f18d499b535380b64d4aaaac5a9102d4c4e21c9312a387021c8e1523180b6) (ReplayFast.packedGroup 6 0x304a4855ed89b2440aa1fd5ed06b657b419e811f05ae13b441783812c460e9c47e8901228e50faaf6c11f05ae13b441782712c4657b40f6829722da03ac07292010c4e1b943ff86070c121a6ca98915eabdb20bcaf689b110f65ae41d355ed905e57b4b5cd69914664584b3a87fb16cd57b6b11811f05ae13b44178381074e2404a1fc877198230a466295a519361fecaf6866b275f1aa4398482fa75e0d6c9d78381105e588c1c783a511fa451c47d88d9069e50faacecfcb1ace4292a1fcc57198230a463e943f0df6082cace562d8b6650429d7c11f2c460e04417838f074a23f48a3881d10b25ae4952cf3d2192072cb4c8a33059245dc1bd963904ea55a419b8187030258b40b3922c905f0b5c08f84ed254a07b49d782c9069a4fbc17f816b070220bc3aa880b101216342cc85970d523954075954ca75f4a940f696230702572cb5d833d074a23f48a393aead774a941ad95cb2c460e041cf88fd228e4a94b5cc1ed275d55fe08f81caa75f569407585a72afe32c42cb880d10161aa43aa960b05314a9608f82d709da588c9d7833d2d320b24b1c82c9023e02b46608c29198a326c3d380910cd64a9419a8fc10cbe1a3a9d7c11f2c465ae41a782c921923c9c42c81cb0f4e172441d8337066a197c0c393aead73588c1d38901118a047c16b84ed048f315c6608c2918fa326c10580910cd6091aa1fd5a5287e0bdcaf14fb3823e3ecab5bd25f264d5ad6138967caabb1b54aae5623823e588c13896afacfa072aaf3c295052e03ac35495e710195a860728294a87f0a5414b80eb0d5250fc6535623ac46330ab39c7ad2cd7062c19b562387025a840f6835b0d16588c1328079105e075cb3596252362059c0b08601006248b4b3956ab86ea0bfab35c34d03da0b2417f816b27de1d5440588090b32165c3548e5501d659aab50c3812d425abc1c783a511f623f48a09147299a0d3c62b95c7059228bc658859710161d54180830303ee05845198c0f2ab2171cb5556b3993602447e555b18b4656c2b58c07525a15abeb508cc52d5b1c3cb1356898b7e1ee4b4456ab8376061c0ce8031245a5102b50c3812b965a641cf88fb227a5a6cb5096a518514ae63c7879312ba4ae2b52c11f18ae31f410593d7197212940568c9b01225a947db96a9a5fe4ff48d6822728965a9e0419300ad4b1f8cb4f8fb0ad471324a9956a1ad36572c1c09699073e23ec89e811f18ae31f461493d7041632e4b5080ad193602447dc56a18ab64264b4fd451235a089c0418538ad3b3ebc11b8ff4ad373314b2cc84528713ece0e5811f015a315c63e8c29198a326c105965901223ecab3ac2c92c7245843fe9674ad3331f41a18c28ad2f024464d5695a44a1da24ccc5c913315a4e47e9030ad230b2c0a482fead1f1294056568d8702202ab45c7b910755a26387883aad0f1decb42c84d2aa95a0e46988aaa8771beca1d56818ade209ab3fd5e506f559f638991c6acf71b64426951aacf340440909032acef1bec396437186e22092b3ac2c922c21ffcab8567381ae45b2b38c5bf238557e6afc8282acdf196c3de556faade0bfab36c1211fa959ae0f6829cacd31aa414456678efe07d418356658db60a72b31c44b08f6126c9ce5645a8d60dfc4679644acc309e4af84315a28203d418a856d0361597e8b491e0acbb07cc17f565b83e60c1ab0fc1dd060126664cc961f2b6959662e493fd133256d2b2bc811060d50e63879438acab1b5c40c565384ee0dea1fcc3f90a7159461e18460aa630dd4a98564faa26593689f81aea78f544c9e381aeac974e74b24c5790b0a11eab23c68b0e85591647e83a4ac87076caf7564184e21c44a8395db0cc64602b1fc71123e958f61119180ac6b0e3cb1a543da88a50f4a6e563b8ffe09d41bd563983f21dfc18043158332450446c831511dd571e2db95c6ac6f54a41555635934a26c4482d539120958ce03a80a8ac4b07b4b1256318f4e5852b17c6bb04d20a12af1c0eb2bc558b61bd82ff03ee48b2b15c1f90efe0c1ab14c75527dd589e422924e90f3049443c88d4aab3045caac562585fe0c1ca8b87550d522022b11c68b03da09721b8c37105460c7ab10c39703614bbe08c92eeac3b0b2c8af561ba3561102b0bc6830efe1fb2b04c1152c11584e0b39482ac03097403c8264abf3077417f558f81ea0e5cac755eb8b4645a2af2c28d2ac1566e041822aaaeb05840b38030a3bf0b24344884523be493c3d395eb23e21c0c384951d066a0cdc9149221005e0642276c4a509d953168a183a49ac7561c653497f8d4e183a438c37505e20a521eac4050dd64614308863307aa189c438482f936221ec8188c5689db25fc1768c6b198a13b4acd94c52bca20bc3d287bf0f8e1e9c3e48cc10702572c1d28901112a23f48a3879d0ff6072c4cc91771ac6097413181f501160274aba95a70b4e45a4955844d0b1655ec18195bb82c2134aabac2cb05e2065493a80ef0246030c0d185a30b4e57726b1c7fb0f4e26641c095cb074a23f48a3957d1ac6169caba830126a657fc1bd85f50c6609ecaec80d908f555d63fd879d0f4a0b2caba83070896162c0b584d2aaeb0b2c9a982f10a0257e2a62d5e5105e1efc3e387c9298955660888030933308bc4cc807f24e95316af287a72ab20e04ae583a511fa451c660957d0ff645dca62555983da)))) (q (q (ReplayFast.packedGroup 6 0x50b61c3942d2492559a741c28f188138761c883991c3938de1cb914111b206c415785ab2da50c568a083152b8e3872687ce832d8e343a718cda319b65b8c6cf4ac7ac9e571c1048ac69c5b09048504cf3872e0e646884ac791ba0aa2417c5870afa13f2175c84b28710a3e175835b051e0bac1ad882f0b52559440d82eb03da5c649f783072c1657d40ed82cd05920b2c0b385a910361b3c36c86df0d5255548b787f9107a33ccae5957f1c5a2b1c5b58b6322d21bec2d591829c5b1aa4307867d1c6238b46604e3181ae58040184e2d98ae3314a8f85b32e125564ade8cb899e72bdc7168db91c4e38cc7048e370b2a0e4437d80dd19e6460c06185b31c625c24aac95bda8825242ab2c77b105d4b9e2e49168a54b194cb7c4a87877e0ee428145178b6a145a06ec3990df60372175d2a5067a5c6441787f9023e5bac0e585a92aca09c48b0837b2c3a45dc97395bd05de0bac3f087e301ca035c40d83a70dbe1b3c48096bd112a5ccc54395e92c125c4ab99c0c3059a4fd496997330772531ca98573388825a5c09457238e8a4b0aab2c82f2e661b8c36c86df0d525c6408f96eb0b52072c952833d0ff21dec1a79555107a1f843f183a7120221dcb918d2d2aca068cad8816707ce5ac49fa95cda35a570622084c0aacb5c64b9986a9105e1b6408f96eb0ef6555441e92a5067a0e9c48088771a5a1fe4b919177112a1f841a781cb01ca573416595649a5b34b46b696771add5596ab293f50452089c30080832e114fd6ae0907727ea3f02ae6c19d2b995cce41785a92e631dec40d572181de0492ae0d721047a090c8355565818655924bbc1b7030e0604ae0496d92ee25b2b97d4412e271c7c018822505855af613896bd2cff01d403c82ba851f5c6441787f9023e072c8af91770b520a3c17a82f3034659fcb5cc5c722d159fe3fc85a92cfe1b3c138971d2c3a5824b5c8775044a0aea952c82f051e1fe42d4967f10224a92b3fd7132cfe5ca61ba82f3052d5c4e14e82fd03450a3e2d487f910360a3c1ba97292e260c1ab94c2f12e510a3e1bd828f06014a96b75811f2e324a92b96c7f92a3a47d42e4865b2cbd5baeb8c8c8cab4b5bac62b4cf39b7238dc67995a51c65261637d898512015cae0908fb8ae530a4c0d155e5852e579414e5719ae320eacb8c92e7105d5c9e2469274a5cf1fe42d4955528da0bec17792e703455ac699396b101495c967e590a5046a4202b91c2eb2e215c867d482371f615c7e1f393a700aa0a52b8ec1f72d415c6e32f8722ae3320bc42883acae2f1decaaa564f8b6e0e6c16483352d3a1e2c0b8964eae2b035c06056fb8de25112b67c4cf0f3e1dc4b0256bb8d9657c4307564d8cb21fba82dd1f50f9656d270ac39b0b6e5934a22482fad9e0d6470a81d7105e09c482d81ed22da085c51996b8a0b720bc70a81d72df620bc0df8e1525a609c4b8a905b045a576c01287192d755c560fc962b2e27067414a56bbad76488282dc3ad10ae075c13886010e3e198c82d91a925de0b2c0b0961d0606161c2c187d502aa14cc0c94d6b85fa1fb2669ccd31a8635ac3ca93deadf728ccb3a56cb810654da82dc5fd0be6416a70ace152df60d2c41791810e425b2ab7dc82f1c2a0eb442496fb2d975b2c662513f873644fab65cc7d2d96303ab7dc2c9066a5becb4e56e1892e14e2b65c393227d5a7616483329c2b20bc13896ca905f20bcb708e152d3a3232b6cc57903455a761ab834b28965b6462b83ab2d3a40ca70ac82f1c2a3232acfc0772b3d3856b7083ab06960d5c6148c571c2a31f2b88c28f06f55c3eb3c8fcaae1b269489e93d6ae17012405256e1905e5b846465709aab24b42810c5770af612627d0cfa12042408ab83ce971e4e09147975705ad2e30a2b81c44b09315c062c48498adff09049b65021848a40aa7ffcfb1204204847ff56fd9e4e3c4411c8e96adf70b24b1c87ab0f5a1e843df8303247e58ec91456e1adf6315a6e0d6e11b815bee0df83ad10ae21246628c0f2dc63302b7cc65510755bde8fc923705315a7607a8c0e9f6f5a747db56f59e9e3e341228eaeade70dec2c480c0acdb59b480956f1ab4a303ab77c075014a5bb600b811cadcb5b946d856eb9982303cad28cc4add3134c2c5550d8b8a53fca868838adcf16d41cd93d702f25932b72ce1919d63874b71c3972b495b866e594fb1b8d5b7e178837aadbb07dc18356dba1523edc11f906cadb3089ca25808325a15b5e0fb816705fd5b5616487a706695b4e3788838ad730394b5c56d180ee0652b67c82f19195b360248294ad7b5af405256cb82360aeab64c07d23f1416e0fb829720b60a5289fc2710576460407786f1227e5372b63d5a51cfd5b1603b93272d8700640ca56c184460af2b5fc07904595af696394bead771ff4af456b9833a035caf782feac4b401c7df81212051588e2028672abcf099412e923380f248ca8e2c0792389569637d95c7227f44fca225405830e5012417c39d105e330aa1fc7a72a3920bea1f838f0702579c19e83a32c4620bc08f834f145e56940e555e7a87e0e3c41783812d72579cac2d5851361579e0f682712c4a05acaf356b9905e5ae4b4c8a33145e59d2b5cc381287e0e3cb1183a5103a2164417811f1e9e072c8b091772b4b23f48a388fb227a09c45198c7d2b4a4f5caf180eb023654dc2258cb902ce) (q (ReplayFast.packedGroup 6 0x14e437390e3218243dc9909060861b0e7416b8cf3252a1b9c7988f332016430487b90ed06f6031c1338285048218640f488b311da0d1c185830d11ed587e70c8e812b923432b0cd61906ea0b2c15f92ef02ce596ab0ccdb9252a0c0c180816103ea4bbc307961384320b02b01c11b048d5806164877f0ee255c294ac7ff2529262646b8988abab1c6438f860eab970ddca7d55c9a27a5bec3fb83930332450489e94dd274603bc4778267057d56ee2f995daab4b061c0c08030ab3b0dd4ab5c11b2a6e558e8b880830575554e160954da91a088401854cf842a593aa37d53f036a51ba9d1c3950b6e544c18c81aea6671ff4ae4405180a2014c1835171a2e20afa8e9c277291a45c615d865f045938763bd94ce85db167c8e942a9823e330c1769704817b02f49d14247848e50bc154834f18ae091c14793330ef655544268c411c3a45c466254e58cd21cc2a29c5a928da5cb434d91f4a85f1dec41e9554a667091c3fc82a9051e0eac2d4946d2aaa0bec17793330345091e154834f048d35360df8c8c932f01240d148c5ab3e029a3a6c5a72c25091e661811f0e9a06fc154835b132e207419e82d705da32341c095cb073e2404462969b048d265e3a681bf132e2164661828f05520d6ca178d4d093e5752a17c28f05520d6c62b8c41070e387419e8c8d198a0e7c47d913d2d49265e154835b1852265c63e53c78a0a5c2c0d14997851e1d340df82a906b6315c620820b1c3a33148b8959d094a5a5a3a6c2a9023e0d640e542a98552265c41e874c9f67132428184ff0aaa4ada713c4d10b1536e60b3965c932f0aa42d4877b10361d34426828f1c4e1fe47d982c92e7a0c04b99837b22ee07d4366827b005602f4ab48db9066e0cd40db821d132d4ed61d48e309f67315c7418e1d198a0aa43a6884d1f6645c63fb8269191a330463e837f1c621becb1b88fa9f6706fc713c11f1c4e072a718c37f0749389e62b82a90e9a214c4218e309bab16fcb814db98d3e4a14a5292212501037606586bd0b2a03726c8c7872471265e22585a90932554c4cb4cf381860674ab549978936470a154ccc319e6315c1548e8319821aec1c382690fea36e4ad88ac71b22030c40689970ad2233446796932c0136e66798c5705523a0c66086bb070e364467eccfd101936464d8887b206232326bbc68d014d358e2d396630936553418042a9855221243a642a98e9a0aa467981bf10b134460ea81db0601343eb01961899e7330c62b8cf31d052c8e5918b27006133f62cb8cb099e709a44d094e499c345a42d38b26958f1e0491c43178f02168cb9f43159b1a4ed417f42a9851e358c6bb8ce119e60c541c382a90592533418b8d111d0239c435d8597101a26944d6914111a6514cb1787552c3d0c5e154838704d233cc5638d0d19fa1aec37d85972ac6269440642a985525b9218accf31a1d0aa61348cf3070e0aa46888e81062a1aec46689a5285e203406185972b6239c2154c3870fea09a41548d0d0df658dcb8942a9833203d4ae393df114e22ac44d88db062e0aa2670cd631baa33841cd95a49ac7047c6b181ca958f03d45634af38b6e0e6c5794d6390ae1d32579d141227a4f1a3a6cd910ff61d342d4946d2e8647d48bb869b2e591d366618d630b4e36441d6828f2afe47d4a8e865b0b921fec38a874d089617dc2c58af3059247c46c6816b2b752bce08f8d91103a0eb416b8af309da55fc8fa951d0cb636e40fa86852e6d358e1478af31ac631026dcd6991f65363617f863706052bce6c8828f075a36e4b6997431c4e47d4a8e85c91b1a2bcc57b87fb0b4e5d248c285f70c5e18cc22583070b16059c0b5816109a655648b857499c6a55b47194e279b1a38d471986bb070e09a43fa86eb1c4e3cc4065942d2ace402c3aa88cd033a580418156d3875a3644a8c957e9b235c5c6c855f98f1614f26c8ccc518ae0e643fb8d91051e0eb4ba68f3b2e923104134837f074a23ec47e88ef119e5b4c16295f9019648e4180830303ba067c14286a92e9e598c732574f86fe09a40ee82850d5258bcb3195faae9338d46c68e330df65d2491e90faae9b5d341478c411986561ca72574d875a3232ba5c08503295cd6a2080309b233314661828f075a315c6c8973519821aecba4862f21f157e6061819d2bf15d2635d86fb21f2461487d4d918eaa36346d08da3070240c447d88fd227a451c40585630b3250446c8849f1b3d5b4e46796d311355d1e1b995c6ae8b1e2c3f45743875a55faa06d6f90b2e5032ba0c30106f607741338284a87703d4a1d556399e61fd489e88d92c6e209415596e50f16558ab9fc16b229d50eea1d95c6a8a70e1c07a82692b8e06c40d58e810ac605c435d969d101e0824a2989a49c6333ccad24d779c6235da1b9c8ad06e55cf618086332bfd5cee06586c3050d5ce62b8845cae6f0974132807923615766aec837aae6b1d541478cc3188209a4a1694e5893e329a999d33306f54ede34d94e50e4515ce14493b711aa15cc47c8462ae670c041bd81f50d3e1ba2b8cc63323095c4e35d89810e5958de1cc88d92c6d5be61c783a4add701f40c74371872244f4472837111dd5b4e162961f0505453e2ab914e9b3758b4a7d8d9aad8f01d405256bd8b8606eab35c7a7066d580616282c911de0e4470455e98de2589aadec2c92cd555961cc86fb055d) (ReplayFast.packedGroup 6 0x323416093f51ffe0e9c3788d211ade350c47d837f0fee0e3ca94559d8b521dec40d811f039656740ce9598abbb048c426946ea81b046ca9b85c722d25754a0686e90d3a1d24acac49907e61302ab6c37f051151beb8b812299e733cc0d152018d3a12623c2d67d061a0864b0742ef8246091c900946f075655541779295024616a4aaa82fb034651b43c2828f2aa711d4374554d8936029aa6ed73d1035533e1818057060106e60dc91692c114f568bb811b0b8e45a49ea933aa8df0eb44288122a85b067418a5427803e0054076540daa6e171c22584990b1614ac3a453d5abaa584a9b2c5b7073606ba9aec7870b42206a954c39b2a7149261cd94dca403048c42983ad06ae047c14781232caa16a4aaa82fb0346065c7e584a52e09474e2cf847b0b0a140a8e3c347009a0bfa8bec46127aa50aa830c6c31cc50f2e13383ca9d07172408d95370e424acc721d7030936268a6b1c27701b249ca67ec0ed034509fe13f8808954f5a6464642a98cd61cc2091c123069e0aa24bfc6eb2ada398a186c11b06190aa6661812312fe0d6c19e82d719fa0aa440e8aa699fb048c67e87cb048e4acc0918cfd0fc21f2c3f1897f06b6047c0e582471ac62162553c28f048e047c0e58c8d188228cc5178c7d198a0e3ca9d958711f6329c89e874d27ae32e45538189292206d48e94d638236171c389968f05823efc7e48fc125a6129424c8fbd0b0a103428485331c8533f6147897f02460d6c08f81cb048e33f46618c412ad6099c4d08d0d9852329c24d969699fb048c4bf811f0396091c7e5953706b6047c05681b5036e01dc99392a922e2141400c804d06ea068c0ca83050af2156c3e284290a652a9e2e181bb022a043c3a68d6300620584a264a878de203bc160497f86b2048a186c7130581048e6618123061a091c164828f023e2a1c0e58da30eaa25fc3fd85c906f6099c67e8aa7285a338267ec11f03960b246d18cfd1a19368e67e82c907aa0c0c0b38161033e06745b585f92bfe54fc0da81b7278a0de48b44b6b8062582413b96f292ff0b2467e83810eaa368c5b5838f2df223ec47e913d228e202c2b1859710522d04378946f12fd368e1648d0da52a580267ec1d7292606d4b4e4a87824632321eac18728350c366618123048e047c18681cb07aa1c841ba91c7048d0f560918cfd061a047c0e58e83051e091c646837505ae2164543958721921bacb4c874d1a1a0afcb8c918507aa189c9004d0d8372358a186ccfd0246091c14782d7023e4a540e58c8d1a1a48e41818301033e0674620830d150e2074276939d28ee1302686c28f048e4a543aa8d6d1882368c1bd8267285a2a1c2e48ce120c21c743bf87711a1941868fa8f318f7e56d2543c859150e43e26d1ca871e6535b631786e699fb33f41ba8123048e047cb574d6385960ddc0ed84550e9a3384b0441fd82ce07f41834cfd9986048c67e8247023e54b40e54cfd8246091cabf8cfd0e2628cc18081d5060605840b382472c12523416096cb006133f6123877f0ee233f43868a331a1b4a54517860e99fb1dc43bf8755024655fc5638247252a0a3c67e87bf0faa1f4c62083871a1a2bdc5b5940d1681343612382b5252a047c3078cf31a1a577c6dc82190cce4d741314cf3856a059c6794d0d848e0a3c17f83470032005402981a30af215dcb0182c103764b4c299819499fb28cc15a87710efe183c33c87430dda11d4239874d034633ce0b09609291a0b0411280308247048c6614cdb84ee510215ac1d903ae0af2091c24702460b2494a83ad037e0a3c42b8849299a33cc181830102ce05840ce81d51a1a35b467e82b52e321aec1c38f331ac65d0492495dc856b091c1478cdb1b46593c9778221056a5cd267ec28f048e35b4164830103aa4a5467e86bb1e6200c413b933306f655c43198f329e630884a0d807d058135b616485f914be2daca6795fe9a1f4bbcaa94d0d83aa0b24123828f023e2d8c7408d0d2c9e088410a8505006235b49b297072ca533f6123828f154e336c6d192ef2a9a593a679c2c90f7e0cd40eb8a332c01048e0918cc2964711449b14a878d7633024bfd5b102d60c5247bc2431f710d1e17f8d8d04050bce97782bb2882509a091c3ad10ae3a0c09182f30de2330435d8387068e05ac8be8cfc868f1aec3788387060e0d1c0d1858d22950d1e0ee86f101860a1c46789830e590bce0918e83070e091c1d68857037e0a3c17981db06ea0ddc16682cb057e0af4077807f19ee330435d83472bb623dc0b3816b033e06744bf8597101a26b444a959502264bbc59183b9077a17e430386e708f525fe5a0961891ef1aec12382bf01de0e1c1d68857051e0c1cb3381dd03e625fc4d6880d11ee1634ad88a8727d525fe44a88d32b2a0a1c06181a30aee15ec2d38ce10dd625fa47bd5dd101a169c2cb81a316824faa1a3c5f30bfa198c37390f7218241841898c7c85e7048c7418247075a215c1478ac7252a0c0c180819f033a3304179830d8c661b9a179c6bb06020e1c799974111a626b4b3195dc82473a0c1c38247075a212442b87f5037e0a3c3bf87710f7e1f543e98d0f134a26b44d8889511a621dcb0f86bb061a0bd4179958d06ee0dd40ed8247051e0afc15e80ef00fe565467b834704ca086404581230186068c2bb85a719c21bacb30860e868f0af4aed92d30bfa))) (q (ReplayFast.packedGroup 6 0x451c6e8913d282216ac2b188ff0bce380c1c0957d09d637da2f3c3a711f644f4a0885630b561becb16890110ee23f48a387f706fa13acbb6963704ce179c354872c8bcf0a640ce81a10bce330a275cf3d0246169caf180eb0896162c27586a9101a330a275c14d2eb211ec275816e91ff1bec87d913d1e7a36148c290f91b3623fc35d8d991b05366e3fb8e1b1b4209a4b1b4d998d764c646cd8d989ba344f479e838f1c02374473f8e1906fa4c641638e811cde0dc42e185a30aae13249b1878b08fa14ca21ac6fb282220942b1878b101a202c354875508f61fac21a87e89cab5ec43c445e7a63255f44058e5b2dca39521b8d13d0fee5a041b8408983120ff404440dd9a9a179ca3686a92aaa1db43bb83550246047c660977701ba543c367898515b2183cab4867d043a1fbc131843d098126161c7837d074a261462b40ddae9a51c462b8a33188232c440c80dd194d179e1aa8d4d0bce1aa40918cc119860e04b7c95cb11f623f46d6913d228e50cca0845e79a9a0d5487c85e70246330466186bb2b96360a2f3c1231982330c1c096f911f623f489e91472afa572c56c8ad51b5a179c6fb962d0b4e578c075844b1bf611ec0c5967300b25d92ae5c38119825be447e91472afa23ec89e838f2632339462b8ca7196258b4ae58cb8af6b0e0440657b386f2162abd8c79f099e14cabd7cfbf1f8210347de57ad8f3e1ea436557ab8b464d8a908c66124215ea6134838311355e9e36d958a901f0e1440757a58be618ccb9b57a380a6068a6a6cd4d2e9255fabd0c3552a7d56562df9594af3f005c013816eaf3b112c290579b81ca068aba6c3550cfa0874131825d009a081ab78c0ef2e99339666296f118ad179e0918ce50bce36b2b17d14710120b6e467889b05b60a12afec6bb070e451cafe8569101946168c2869b2ea957f613483870fea233c44d82d92c5d41861aa95692d35367e6b194fb006247041ed882e91ff23fc35c95fc91ff41846cf431f858e0e24a1e88ff063d5e3e0f7978eaf331db440b5797a28650f2aeec3550669525619f94948efb1df4aee57958c661b92ae9c1dd2ba55e4e014802302395a96b52837aaea71e94ba949498f4e20ea157c59f072217243fd91f52a3a1bc43c5894902e249d407782af04ce0decb5292e2855b0ab419c57918b8a183c3db871b10755e3e0748294af1b2124ba4578b8ea2134416a5789867e50f2bc3c2d106695e1610a913eaf070b1c1735781842e0b4c018577f842a4602bbec7c92ef9525e1639496aefb1f543a9577b8c7e4cbabbcc11b292535de6bb825aa92f0cfca4b57779e7a45da169c7fd05a60deabbac60b005e0b52bb9d141227a4d52bb8c2c72d315dbe2ad84c0aedb384470c957d1c355dae3788822aed312343a1476b858e0cfc3b55767870a55f2bb2c2cf2e110ab607782ac92db25b4363576383aa075c12e5761891a4b42bafc8512ebb0d4c1d654718b4251c2badc8512e915d660f780e905395d5e42b9748aeab17cc39157538aae49da156c20905593a0674093d71ced38160918ce52e9e3812234c46909f54d0e2d29342aea30cfc70c546984ba51a4131574f871e16dc8a283a501de23ec8a0913d035e544ca22974d82e21e2c3789178ae930d741d6574384460b0a9a1c6dd10271ddc40948198b4a206440b86cd0dba4d0ab9fc351075950ee1cb943aae6b195c30757338ef2204ab96c83f2a315cae077952aae27450c8b5570b842a45e2b82c68d04c5515e10a83512e0a22b44de9513288a1e2c3789456ae0b0d441cd85b7249206bc07781712da75b4c9e256fb909220dab72c755229d33ae672833f19d55b4e1ba953ead971e9c424961493131d3c4c456b9908a50fab57c53f0a015a9626684cb05a954ee1c4953a817b0adc05e5469809a51a2b4dc215250251740da93c4ad33239447782672a6e046c0b882bb04120c72190c3950f2a0c849eb569786560aeab49c2cf06f55a3e029965d8c5a0812b2dc2d10c3f1dbc30f5653a0224934840564f909646bab0fd141227a2bcc1ba93548563012cb5842ad85620dac15655cbab9659cab0cc62d0539580e0c39448abbb0f6431d5495a92a2522ad0c77d0fe15606a9b91bd061950f61c483a2a6ab0e6ca1e516b87265602885c2432215368e02d93549a4319643f44b6b824631aa4c4c01905a91dae1cf916b05cd1d9e00c80210149179e0918e052dc63802179c77d0c1d0bbe14c829700a64dc2123c3bf077213ea0dcc3fb0ccd06de3b585e70ecd048e09187f9048e047c17785a9039645dc69081b905920d34a02953f06f636e40db818104ee45a4018428f86fe0a120dcc1231b460a3c17795dd1a42091c08f81cb037216a40d1816102ce206c3fc917713120dd42e3916905e526260d1816102ce1aa4646835b060207d48bb95370b8e4f548b496cf16d653dc10b82630cd22622811d0012e56408a4c4cc4119820dfc39889892e8106e609185a91b460bbc6908247023e072c0ce881b0ff245dc1ad9667060601441ba82cd059606e415f82bb2d72531aacec7172b4154a6a1396c301d9368e3bd81229adf00740dc4d218246091c08f82ef03960a3c690877b069e368a690c12328de20f412387f9023e0bbc0e591770b520a3cace81a302c2059c0dc877b154e54dc2e3956b2d6245a4133837516d6537404182f70fc2) (q (ReplayFast.packedGroup 6 0x382c5e98e07289e361a3b7d13d228209c49aa42a1872e066415042f38ede0bca6fcc5a12e650b661c585b705b137dea7f881885b31fdc1be8269282226dc4df88cf2f5221ec14782d90741179e2f381ba9bcb07145c84ddd8c5e1ba26e9c269055523962d08773102d0c760e28dd28543450447288ef03560a8418e4dd381ba2e42157d17b1019037606e82af0b8a20dc6e9946324ae37448314dd3ac6203726e8d60d18f937062d4965e9b5b4d1c90f93449b3f476c1964d89833a51da669d79319a6183a670c0752dda029a57bc355042a4a049e24751810646c22f3c32f06f513b668696ea86570d6cb3342af81ba06fca3782af287e0caa15cc1ef2d410abe06e91af037e51bc06e943f23ea13b493a82b9214a418c2f38cc10de22d8c6468cc318d631f462b8381287a0c8466788fb1962329c46c88e5055d179e1878c7c89db0374a31943f15ee51bc5b181bf2a3a47d432d86f10f1617243fd881d023e05c4197963b06f609c411785e70ea2367c0f8868504ba097c3e2959f29ee5b44af18019014e420487e90471b5a0b8c6c484ed1bc92bde06e91f515ee5c9a5b1c7fb22ee514a57bc0dd15ee51bca8e832f23ea1fec1bd86a3235e09ea57bc01f004e36c22f3cce116ca2d8c2f38af69b6350fca318194819f191406786729b5b382470d85e71c211d463a88e189b13380c6e98e3507160df4a4a47519c6639fc1c08d88865f0cbc3a84d9f8f3a4aac914802d03293666b3690349b1338cc7008d8387125252696c0912f5d2626b1d8989040934360138021023933968b495a90b15334e914802b02392dae16a837a92ff1b7c3bb88148ea3053c3a7c74f05a91d2e2d084fa8e5715e4929432187020cfc98c915d134d0b1633487ee856305e419041538cf6110206eccc516d6054c08f81cb12fe048c16287f90b525554a36862f0d9e0374138837b22ee1d2c2e39537023645a40a7860f2baa5d0c16a40dd858a51b435480dd02a625fcaaa85a90ff2047c2e3916919820ac47e58c8d18ae0e3c1be83a50df6240487d8877250a540c696872b09d708f4852432b86be2a9c86442b1ad620ac4bcd42c59982054c1628c8d19860e3c1be83a511fa451cad142c581ba1154686897f058a047c06e81230b4e578c22a82710b8e54dc08d844b05620524757837b22ee13ac670858b0ea21b8416a95d506560b0a162ccc101ba054c4bf82c5191a330c62b837d0df6333c65342c5823e1154af182b11a1a3f2a0eec5a301ca55120a9c97f03ba03740df946d2aaa18bc2d4950f0ff2048c08f947119ca09c41bd971f2ebe0eb46b793b10fba1f143ed80e50042053c0a99171014a03bc24a84410a725acc66941dd998225fc67283ad037e0cf466182711e7a0dec1628385181e5dcc46f89a503ba568a672c1bf1982315c1cc8ce49adf068c9d582949a9b0e64ae34ceba7a650d492692312792474a4bfc97f16d52b660ef908092ff03740918ad912fe51b4354943703be31024bfcad91882037409181df2ca6030c0658ceb12fe3992675c5a703464f248404ad981ba30a256ad3d3286a205252fc505009600840b748ff854e4292404c37d05d113ae07595e30b8e112c2c5847b029a13dc8e843cb81de565206eccc51a9a0e74091811f01ba23fc1e587f90b5255543bb876d039654dc9ea814f27610f2e47f80dd1a9a0e74091811f079613ac79e81cb04e25de41bd8cc32eea0e04b7c88fd228e54dc08d814f0576569c16a80eb2bc6358cbc0856380ae0a52275c38f1b0a0e9447d84eb19d654e463e44eb871e36141d288fd228e23ec89e84eb0ac60cfc63e43cb9a9a0e7447f80dd071e1fdc091811f074e3cf479d88fb11fa072c4709147079609c41bd82c51012380c6ee83812d312026138837d03ba5a64bb643cb873a20241c783a711f644f408f81cb11fa451c79d87f7024636142b197710796386a404c1231c0238641be943d058e23ec47e913d11c2451c4048e80930b16fcaa848098246380473f93191cde168c1be880904e207747318599101a202c354875522ea06748a741dd81d6578c14a815703ba0b92404ce7f2bf63cf4a7d456395b22b547018ddd1b0655f49eb953702361aec6fb8dfb0306062440685971bf2155c6cf43cba28e0e3c3fb8d890d76046c40688090ac615a416d83cb105123fe06e8d4d0246085447f87f90b525554a3691770eee1db46cc82712efe44fc9e2837b059e261452f95d4930b1fe46b789849b3336646d0c11f073a072a6cdc2cf2f413666a3695550eda1ddc3fc917728e216a408f940c930b1ddc10a83552d3641843e086cf28d123fe06e821506aa353409188ff1c060e04b7c8e0511f654dc89e818b1bf616cca0b878b2d3523fe6a680dd042a0e3c1be83a52e9e23ec89e8c0f06aa5a6c3c587ad104e16cc65c4435831654da06ecd4d0246037421a946d0d52366427588ff0df643ec34d87232e36196c85290ff062226146ee4d9998ae353421a8cc1074e240443b946d0d5259da47fcdad067e36c22f3c381199d13aeba88e00886b353406e812309d60cf46608cc307025be447d88fd228e569c2258c570b4e44f41c0838f11fe03ac21a95e289d7047c6a6839d03963cf406e8123074e23ec47e913d228e37442758dad1ba636c41be957d26324f5c6e044eb8246353406e811f073a072c1d388fb11fa) (ReplayFast.packedGroup 6 0x7f43074bed811e4b425d7c5c712c61ceca548741094a127c426885712e621145d795812cfa0b04a9b9661292652343f68bed06ea0de40419601032a599c00c8346975f0f7c72b85c7034a2ebc9c1849913521144229827b24465a7c1139451284e1fb480387552b9657ecaf795c6975f0f7c7018fb1185e16bc7d889ed0b8e52a472b85d3129e256c89e887b175e36fcb67952b1a7e1e2c3f687550efe35146fd942d06ea57c40dc860e9bf7408c1888ffe9a8b37ecaf78d449a7f505c4138d3f072234a26dfd5cb2d3257ea679d2d10106171ca548cd909321624228845304f63cea66cd1ad2a56470a5f6c5c72a564b4c5f2d2c109312f162d7838f06fe47a25dfc5af071e47a24b9c73b0fc61f2c1a7835b0fc21f5c4268857067a171c4b188450e4a0b5ca54849f1cae12945e284990b0a15ec2298533177e25cca9b952919e64eb24b9c22704525a0400a8083284e17cc7df90d721c23364b12820312e641445f24bbf9cae0b045df968126a6380a5e2c33d05ae11f496982c1177e2f1496885f307f60ffcb618202977f395c9fa8dbf17da2efa6dfd0e51f7e438c870907521ce00e430d863f269619ba5e2c2c11cae0cf42e382f726a64b4404284030a56380c5df8bed0582486ca4483790b1606847cf81211ffe3f147e18fa31f763f1c15384dd08b636fa5dfce01178a0e2c5df4e03858243947df90cd21c240a484f8417054e08f46954bed985e308c2d785d312b621ec1d38d511a52513c68d4bbf9cae380470183a723d223f42d7914719962efca158becadf316442c78ca2ad67175423283a6acef17544ad887b19b20e9c64255e5804e006407655a78f02140aab7c1d52df1528e2d4881a92c71cec4b15489a7ea56bc7978e97047a3c42a37c38f20bd258e4b190178b96405a98ed3db20321402984c07f2ced387eabb95b082cb00641658165068d258e08b81110b8e387c4b18781158e168cad8837506ee01448b48f3aa25307540ec82949c3f172c70f93089f4b133498e43f587ea199a70fc1170222258c24f84a50f021f8c89f953302d60c141df95b10a020154b21496390ae172c4b181ca93535c1cb594963893e213442b89a9094a211439f8741090e395c4b18117023606d4aaf967707be04442e5956f2912387cb2191292bc9387e0da8117023659dcb4e85c70c161804a5187bd0fda1d547d295cb1c3e57ea894c1b5022e0444ad396430f7e58ec333912892c706d408b811b06b6258a894c1f903aa045c0888e1b2ab251bc307511f8b5e174a889d113223e102c89456f983b20a5ab76d1131fb25bae2048fe0a227104420b9112add316442c78dbeadcb42f47df823f20e95ace7958e971e5e5a868ad8f28ad37164c2c78b46ad330e04b7c49a9893e26a2b29c547171955de0289234a01b15145c749a990ae12942e581cb0b8e046c0888117036a4034345835b07be1cfc243947f04c609940f992352912386c3008607294646c4adc82c906f6401c74b8ee913523caa70dd5752c86386aa44c1cb036a171c2b087c90faa14f41df9652a0bb16bc8f9500d90ae172c0e581b5022e046c4268e57094a03bc4228741090e258cb3b8fb1185e308c2d785d312aa256c44a887b175e04940658c169f4b172c0e581b50236045cb3b8fa51f62171c07785d5201a256c2b087c90faa21ec29e8baf077e15e4a4495772ca5258e19e834f0f961f8c11385392d02438486b8fbf20ba43a484f8cd9047a258ab40d5fb074e240c49785d30b5e16b45cb8c2f1a5a3922806d0e121ae43347df909f047a49fa7cfd009201a400c7cf977b201d59dea25933f26d52f9e2c8858f17cd59b61cd94aea00f433480390e319b2116c64a43dfa0320f7c4308635060d599e0cf91692ae9597e314862d0601594e0e581172b4d58361c791f29c3f57bc70f55fb9912150464555ef871e39baae5ccb50a8232f2ae3cccb2336387e70f83891cdd42862c9858f1969387e70f90a11b65474e02d91d2ab8b16442c78b1cab5b171c0e547758eea206aa91c5af2a4555be0b380e503ee0174ab787d723a556ae83a909f046a3efaad4c2cb06ee0b34b7455a7ab4604440e555a3ac860c0c18081d52ae9567e1cd8393190551fe0ea947eab0b4064183557f8b62473c0d6554587c6006c307531d85964c72a9cc5b1051606b289fc2f7227d540e2c9859117d5525600b801502392ebe5d58baf20622e9aa3fc1d704b551be14682d2a8d318c41ef543f8c6256b2a1bc04b06091ec63d89786a86701ec02680a888b311640d7540d8b620a2c0d753d5809a58ca9aac7fb2445495e2d685d0a43f06d40aa51d380aa0164ae250a1871639ba7d8d1d3213242841228fb0a3a7474c7e0823b1f71474e11e8239217d46162c9968ca2f713249b1847d0a6944fe80c82f90a0141862c985911c513cee8bb95ef06f53a0649785d29cff45741d34e6f87025614b464e65872e0e4c6d74cf5a28e50aa678c5b1071a542266cd0e11f7e104486b4a57872e52ba524ca57149250ac5334b9d99ea2e74678944f19b11816302827a9caf164c2c8858f1cad398e06f81ca9cb712940534e358b9638ce25681ca9c37068c018857902a938662d8838d28fd38462e5957e9c13161424c4e05925e1752701c37f07022ef2289c5ad0a25007e00f95aa9c0330dc6268c91170e513c6434dfb9b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x38fc824d5ed22213f4e05487c10f9e18b418387c70d061a0431586850f9a44248538c2b1966150c65d87ad21063f4c02590492205429e05487c10f9e18b40b58306a093101c20a910724c63f52054c681015231b26c9c59f08f502a6341868101523272679c5af19e6505a054c681287e323c82487c70f821f3c1a291110f8e1f343e786270d0618b4340862b0d0a41241a29109220644348428407082a429c0ef91071faa02a4a73829d1b2556fe315862d211e42248458415252e3eba824c6850d0230aa054cfd5210a441c171807b2092012c25080a8a14f116c7ea910729ce404a841d5bf082a4b4c8418235214d3f4e7e684d91fa542be85784072159571e2d885d32036544aa49d4931fbd56fe20a840f220208fc8435585ab0a3ebc1198fd4ab0b5b6c7ef91c3080e3fa2ac0c5850af613ea9fcd3f9227155ee6598cc10a8e3272aabc23f20f1549602382332a4a42dc45a84d92a63472c1e8552583d608cc16f90b6aa43422c8578233220d53862d78beca973167c27d520f808e136416f920ea927422411f9102a41f483c1e850b5a21a424c11990b4a9131eb4969547d8f9a1f1c8755449a212423c11f8ff2a87f1f1c3e783aca32f465c1e853f9a26613648925225a44a06da845d08b080e42229f5c37d0d76555a974d4a10dca1ffc97453bf8b5e0e041c785d3129e25444ad913d228e21eca0b880b07461e2c3aa93b3867a1fb29a5c2cd2baa54c2996c3810d76500c718531d90a2469a987c72d10ee25526fbc83d1bed4b064299654a4f73814481524b90a251c290dc6cd270d1e0e36e8783103547de1cc9522845308a411385f3276508060ff8201002a17cc11651df8a82302a8e9c34f2da944fe1a791dea1e71e04abd50f1807252e266dc11319b543be38c9660917301cc45c50ed873654920d3c199034d436615a93ea91eb0e0447a50cb8b6e51f2277c07d09dd430e33e91f6914701cc451505d8b265382828c0852891408eaba96430609405e6428547191140361ca8dae811312b404449738b5e25cc2e850078a4a34b20b6c781048e05b499693bf0a0136ce1c7838b071236ca7ffcc250a8e30827e4d15905fd3f161c3880a99af16bc2d88cd69f4358d4a154e498a8a151c59d4e099f76426c11c90b89c0716bc2d885ad1a15295e07a8a569bf716bc2d88ba49b7f020c91f4d6581ea58826b0c5bf0a6935162bf8e089a5b0214201445988b2174a688c6650c1d02260449016975f0e6c82f4b1788f250fa4b1d00d17111b16b298b8887bf46f429941b98b22163c6b040898e761cfc4b185c7011206e425296b50faa1f8c24f83df0aae36fc66c816b1a8a0c0c1658e4887bf258c2e3849f011206e425287d50fc64f6c80c81f90fbe557cb5a8d110f9214fc4268857295209f442287250b96395c1ef84990b0a58147cf863d0d8a2c5c55fcdfb157e104420b90ca962f34ac6af8d5d1a8e0e2c2d78ae9870247a2362c6c51bf62afc122841721712afe867840b21b11b168618fa10d8a3f047e28fc31f7a56fc98746c5848a43b487990cf21de43648788745076218743499389122e25d494f86c5157e2ba458b8805071641721efcd110b8e52a47ff856083730224252849f1a5a06e43c0873f02d64c720dccd2d0112258c2e387412abe129424f94a907be1cfcab78fa3200e12642c290231c0606e43f687711f3e18f4828955f1aca2ebc7d090c3227e3f047e28fc31f923ef4987806d0a1249ec1f8513f848a43cc92590d8a18742fc8608fb9218642e485d930f21cb49ec9c45051a0a243848668fbf2052435c030927ea0a343847df82452179380e7d88d651c05408eb6785330f523e7a803c08912c6171c3a0849f1a5a12941ef955f0e7e3e8cab796b5295233647d88fff200e35966b28d550a82355a6b2c5470a8a35926b4cd5f0a8e35a2803c9630112129469696b519b21d04aaf849f07be380a7ffd6cf07f63e7a7d1c77f1f4534b604484a5093e1f5c696913f0e7e05ac9ee4d2d8fc21f2c1ad87d7067a02244b184a5109a215c2e3849f108a395c39f8fd91a5a12642c285332d0259da7ecd1d307c134b64b180892d6a129466c873f2ade1f841ad87d7067a213442b85c7093e52a44228d2d2d9e0fec7cf8fa383f218ea7cfc60f04ea5aea696ce571c0657ecae583a7120624bc2e985af0b5a373c1c58d2c9d03444c0b24d458592580cb4e41659fb25bac7f540898e76351425280890b8e258c24f87810fc605946dfc49902d636fa0b2cd450fc61f7c044855712c612948e18263299a0594724d74b25a136fe2c2857b1b7d37ee7e08fbb08123ef26dfd5850a05351639d8089094a171c4b1849f1b7e351424c4dbf8f0205acad896a30a02509c9cb85f3080535162c295329a7f16142bd84fe81131cfc0444d2da3d639242a38e6c99e73a044de4bedaa42174a4b9d3f9129d1e162e891a10a29022639d897301121a2cabc84a50b8e258ca548bed0ee233ccb3e83790f0933ce13281f319e6098a5f6c5c7295209940f9826317da33ca5f7c5af282d2fb6aef948d2b452ebe69685470a8a2fba0dcd1bd25a102262528973093e0f7c3a0873b0b8e258c2e58baf0f921f542b080892cfa0b04a9b9493291a0dd41bc80832cce0c0a044d52b011246b4b53822681135b3c04481b90b8e52a45f684991352114422995a322ee) (q (ReplayFast.packedGroup 6 0x7540eb846f05363c3479282c31f220a041538a9483d7101401f8529270a07aa294c03f080a120c32a8015080614a423e858b08ee168c45b464ba7261f1c80841eb8906268c03787cf0f8219543e687c725960f8ca61846d08ce13dc8a791d7004612140f5403fa7261f1c80881e10f8e1f3432590a50d4e078412c87c710b600fc840485b880a1a9c02781e10f8e1f04054823110b643f4812830f20c629c603b937290b7078412c932a8d4f216c3e387cd14e5192e1298a7683c3101403787c10caa1f3434781e1003a005400d864b00b229c4115822d2ad21cf439c8279270e1a9c69f88b694e31f1c3e680a903c2192c02787cf00b6015420288f114e229de7e58a73a1be103c8754a7180de195434787c7090e216c256967916f923c6b6d823904663eba325c64b080a23c24c6d0eb21be101c86a48f180de195434784ad0159192e3e687c7111507863e387cd0c960784445c85b21aa1054875485da23a1054895485b8f8e3f2a3b2c7651fe6102c8904765880e103c7ef464b880a4dfa2bfca7314ee0cfc53841e1880a07820f5c59f25ca453c2bf8587099633949c38375066620e43de41e180de0f8c32a849f0d1d069e285854c81531f3c3e390c880df01bc31586270c5a1f3c3e087c7015223ac45881e1221a424c89281a72271078634281010f8e1f043e7862d0c562c34037947d015223ac458864b211643542038047220e4e2c89840a9a8fa2c3431586270f8e07ac0549125080e44ba054c1eb28fa01bc58680a90c5618b430887cf0f821f1c84590d5080e011c88391312716078426c88b50d7254c2325d08103ce539c80841eb8caa1a1408092970f5a5afc34189a300de18b43e787c10f8e429483190c9210243f418782df069106de3b485eb26ed069e023938a820318ac3e687c7020244843e387cd02023fcc3e387cd0f9e1a0c5868101221201bc342862d0f8200ec205908f226a40941848e3e820301bc58680a90d0a18ac313862d0d0618443e787c10f8e04040d381b71ff23ebc7ea81e1808e136416f9225271506de3e387c10f9e1844341862d0c561a140548b0d00de189c0808fdf034f103c20a9089224e440c01c82df03d2409445788b30612455c4c687650bd644744d192d3215a4ddc833410182023fdc20a9124820304042078415220644748939089134600e4833902506120c3c0a1d2d32159040635d86b91f5e3fe47ef84d9240a011c8cb406f961a1a14315862d0d061f3c32a87cd0f8e040403794932892105420395851f5e1eb411996db1fd2021c116406f8f8e1f34875862b0f8e43540db80a902861aec35c8101161a1a14315862d0d0618443e787c10caa1f343e38407034e1eb4b5f95212a4a41b44d194e7090e12146fc8ffd203e4154037909500820c3c153864b07a245cc10941a7880e184494b95bf241e44c20a1cb0d0d0a18ac313862d0f9e19543e39125216a101c03c822d225e1eb494b4101836e2c3431587cf0f9a1f1c8849103082a3f5458687c70f9a1f043e78627221218ac881840707621fd405486850c5a1a0c3089049220e42148869111090e268c94b94e7039a011c35c86ab0d762014401903520ca12143d6901307a201a4059910f25a6242442d90a9111623c40a28143054e040442e81a6836f06dc587943f192106de58781e1188a2c34342862b0c4e18b43e787cd053a06dca3a90b9217a539c20390ba836f189c3e0862d0f9e4f6c0f08b0f161a18ac30887cd0f8e0d141a18ddf0f5a37f484090fd21aa43ac11f84d9080e07ac2a28fcb036e22ca436d105220210547e741eb808e07aa0dbca4f131a152c0db8507252e44c20f0c62d0f8e354c8408b0d01521a1431586270c5a1a0c30887cf0f821f340f090e321a24304aab840704663f0c86d90a329124a5a0f0c1e103be1af41408e2328ea08fc7dd8fc707a221b40db4e23a0060f44711890f21ce26340db5003a172400c119813900924c0c84d4e23880e0f44487898d036e4374a73900e9bf3422484b84d9211d354e31587c10f9a1f1c87590fd09b2435268ed0c509b242e2587c6270f8e51b2586d43f0c4e1a0c3e087c7161a2c3c40a8e22961f2c3405486850c56189c34187c10f9a1f1c5878d5d1bf225fc9a18d551a3a42346a94b0f8f8e1f343e087cf0d06189c31580a9161a2c3c8418df11bf225fc9a18de91afa379c846c6bd27f1420ea8d8c9e961b02a4a1f86850c56189c31686830c221f3c3e087c7211a321458690a71a66420c1a18dd8a14f2c343e387cf0d0618b4313862b0d0a50fc0548c85214e350419f9103221a421435c86bb29d5429e3e387cf0d0650fc5878c84961b02a43e387c10f9e1a0c31686270c561a14a1f908d190a1e2c3d687a7214e2c346af8b0f868a4322586c78b0f8e1f043e786110d0618b4313862b0d0a02a4a1f908d190a1eb43d390a707020e3c9318d57161a2c3c1a2941322064444886908511f61d6435c86ab227a4e3441289090dee2572931c683287e32143c59068a14f37cc8348deaa11b321416b86112106429c8468c74a14f0d0c6105083a206443484286b90d76011ca585049a0924422834c38f0b663f4ea2a96989c7f44ac4d192d320d20c3c85840a98d0a1a046158681287e38fc647834318fe1f043e7862d211a02a271fcfd30f8e1f043e7862b0f9a1a0c3409109214e) (ReplayFast.packedGroup 6 0x12147c9491d9e520fb404c81d50c72220479548b39f123d647c58edb0e8a22ca440c7ff0ffa0eec68843ed82820fb474b48698a124822002c6af000a4a7a238c09904920ddc217847127390fb61f48099049209340a083771c7e0fb4202840f161e4e747bb847189e213cc1818f9887db02641268e3f00ce0fb45f586631f16220448e8887201e00d475b93b91eee21a426a847091030fb45f5863d25590fb604c824d1c7e019c7ac803b201e21fc903888100ce0fb43268b0b1f1522060338e3f013209347ac803b201e21fc9038881234a3ddc94992431f123e2c3df8f8ca01f08c404b4e3f8462190c208900f0c7238fc812d2830cea407e39287ff0ff253d4799501380ce49f2807c2312d41400e3fe87fb0cc60cc43de409981323c427fec0572741230620480448133050404c8e9684af185c20b92988133095c46080990832105c796835b1f323ca27fccf53090a3d727ccd231116b016c1bc8f9890bf184c30a8f8f29c63dba04cc2311182095c04c80958c8a01940e78f290076185c45a8f370ce6185c01d83b112d625c48d2888529d24a64022809509aa3b4402b82f702de04fc42f80c5033a3ac245ac6170ffa1fe417c86370f1213541e791891169026612b88c104621ffc2c485830afa07541dc863901323fe49088f3927323cdc3eb8f3c9ff302640328f2b25e63cdc90986390ffa1fe417c878909f213c476893451e5902664b8888512d23fe404c8eb09ff318e49cb8fc7a63e3caa7ccd3b9297a0a627b8c7e31f1911c623893a684af230412b8f2e9e3b1f2c7c64f178c723c5c9cb8eb69e2f0de406194e3053123060a088c104c53bbe42c87e8962310144d18b0e96171f247c648c18cfa2302573c4231ee923060ea862d1d923b7c79387ff0ffa2fac3078f2b0b061fec1bb85871182102c58583351e721a3458c8ae706221e547928b110fbe14ca585c8c1081615f42c387c70f821f3434684fb16163e0c26c8f9a918323047b087c71ecd230678a8231253a230448d92431eae1f7c7b34edf82823a5a764c7ff0ffa0eecb9a4e3f8822019c9754e2392e222146ef4e17890e3b12707cf151e2e538c78e4dfd80ca26d26fcc4851d51377e20b9270842301941dd87ff0ffa1fec0ea8beb0c1e184431b8ddf1bfa08443de85231bf108461088efa9bf3191403282110ce63bb477c8ef11bf225aa6fecddf0ffa1fec7c58f591f121ef401d80970a4622047bb8df9a34a4a4a6efc7fd0ff6377c7c58f590f7a10542918f769bbf1ff43fd8419082e3d847ab8ce58a461ef25f4c411082e3d4a4c8c6130e4e19ba21bcf7708223a8a211cf6708163aba106c20d1d463da42058f56841b083474d840f1ea5083620384151d3905061068ce50282108c21b866117d6228e79684131e5110de2118dfd1e55108e3e48f3c8283377c672820d080a095412582590462160c2c3842317d214f46fc8141086e228c79548bf89aa1582451c40508123bb478a8f3f122a0c3c28885df117e49642b089471daa1e6c27a87451ebd10de7b884091ec105062c185870a7a4e7421b84d509e605047a68f231df63b8492d8f9882830ddc1818be9066626447898eeb1e823b4c7a58141114526465f489911dce3c5c7678f21062614441708dda93230c447078ef91d963bbc30a82e10e8a26449484e0f922a22fc4a38e0f0a223dbc92d8ed69c1f0c443fc92591c2e376c3cd87591dbd37e65f484051bf237f47b4939d1e823c5c7778f710a1a496476b84f90fd9383631c93169bbf01346ef820c9bfb10347964df99bf210242068f569bf33da42098f529bbf10145384d53930e0a62672c2591e5d125e2c993be8847083403d840529a1083612c8f2f1aa60954125823104190bf62ad8532841b455c1bb8f111e4e191448a8ee919ca25ac8d28ddf066a3ce4188922b252208340358f2b1d7e0bf4215852522c50bf602687fb1e5a0bf479486390846125c1f18e0f1e6a1bec24f8e0c85fb000402692a120ae49e476884d51e6e0bf491d4ddfa2ae3c9c48a8ee9240e489c79584291345354e1258259046225a47978f1119cb191433992830c2e3ccca5d8f2897d71ffc3fe81d5077218e43074be98c86191478b4b0f9ed63d642058ea4961b185c30a8f5e952b215c53bc359075929ce35c905c931f263c5fb86c317d1263e35e86bb17d5263630b8409248d23ae329865f04bd23a6284864d0f3522d632286728e6f194c39b868e91670b84961420f8c8a083a150c38d06fa0b1c1cf82a111f5222e1ba969690bb54d4232943c90b71bec82f476981ea192a3b2c38d0b6247a2353c3870d764172325c5b10b2654222f5c5b120b917a658686550d1d14a62cd941e83c3112c4c741b7887a537a054d3510a1617ac2a687691316250201fc0a90f821f343e3840503c208c4345803f036e14a412c8253215a42dc858906d0c421364857804727164a5c45988b50a0e293c8e5854b07a2172c22a813d098114a63e387cd007e222a0f5c76510ba3fa20dbc7c7007e43543e387cd007e10140db89a3131906de3e387cd03c243ac20a81eb036e09647e541eb8f8e1f0487e41b78f8e1f3405481e121d61364118932b05be418c187834911d206dc8ab85e8836f23ac474898b22ae06da01fc3b9080a01bc32a87c7272600fc243864b03d61ff41bc87ff1d92121430795451f2e))) (q (ReplayFast.packedGroup 6 0x25a490388028fe7026442f90530fe5217e7548f4900ce091493f48219e7a3cb43ea8b0d0fc610f400580a9020a207c4108f49100a3c7a410c48d0fe71fccb83927e903f3c5479f880580e626d2057c04d1eae185c32681050afa161c05784fb1efa19b44b58969234a481c46089611db24e8477847f38132019c03887f29007041404c896125ea019c3f9c06d1d823a2c75d86ff809a10f4933400b80163cf2337cf9b1ece230477144f180ae4e3a005cf2d02da1e2c37880a907d2002c33385f30faa1f8c58684f10cde02643249707185519be3938f3289e302a408280990ffe1fe437284f10c93013421e936689e31154b83924712d646941e6ce97079a3ca20b6c0a91e5d002e796800b02da1f5479e416d813207543fe87ff0c1e0074102922901520fa4278816d135113c616b82f7020a3b4479497231e6d05b621e80aa801702a4319800b1e661c9c797400b815218dc31986110c9a041404c800b1f0a3d6c7c7866d12d625a48d29207118225843248edd1dea3b140a4807d026a4b6c9a4850729923a9a005cf2d020a002c2ad8c9c80171a4c31b85f90c223cb4326878b01520ecc08280990fe61fe40ea800b1d0e3e243a2816d103e20847c685dd0fc63d14459805709e2245c94f81d103a62db45ae8803100a53542e644f18f160ddc4b086491de63b0c03e8149247e0654b04822b066905b63fd8cc880171a4c32683b30ff619b44b4920712f22584324800b12ba1d1477c8ec700fa05b43c68e4f0dfe35cc21e829f1d5608ac11e8f2082db3914a64843d1d55002e326866d12d2481c00592f4815319bc21d80a90b060fa42c3878b0a6618b404c87ff0ffa15f40ea867b0c1e48a4015801d2cba05b47948f2d0a122cec26d84d91da24eac79b40a98cde10ec278862d020a02643ff87fd0afa075433d860f245200ac00e965d02da3ca416b808b1e721f043e780a9237a3cb479b96fd299502a67968f371dd2188426c80a88cdf13c433780990c5a10dc045810506f21fec42f8875057a22d4b7e88c38fc23cf245acd5f1ab61bec695485f8e823cf2337c0990c5a10dc79a44f19d2e04f404c8e97087e4f542c183e9013218b421b970088b70de427844378ca64eea082c43708b60414202866f273a08343ef8ae68cdf19bc21b809900ae59741bb9391275648e2337c43708b6041404c857d0b0e19bc6d1926f041919be2be83770b0e1e0427f87e5060510de337845b020a2c3c7528f6b081e066c21b46c797d23a742048e9a8cdf041422d866f1d3a10342048ea303363a6a337c105082e104420c8f5303363da2278c1390531116e20283ed81324dfa0cdc099116a4d4a09fc5832e0104162028105033604fa18ac09906f207fc10286330531066e04c9264820b0414446819b1eb2223404c8f1726a5066e082840508320c540cd823d1e52075431c88811e21066e1f4809906ee075479493530c72368c5f59019273a09f4440863d0cba11541f6819b1ef6383427883030fc63e5a0cdcbeb0c7a18e40cd866f1322407a0cdd01908aa02649a9827d12d625a44ba91570336116c238c6930e4e1b1a22dd4e31c2d0fb67078f1f0d261c9c4b68990862b04141f48405062a3d5c58687d51ecd0c5604c8da3273a1e0442f413f820a3a6c202809926a618e41bc94e31aa504161dd87ff0ffa075409f860f07fe04fc2388417080a3a5c0ea83bb01320de41bb8587009a50cc101926725ba055401880d3020904fe2388413082e101431b86330c2e0ec41bb8487027e017c042808700f63a3c74a8ea31d4e3aac7458645090a3aa434982a7062a3ab43e8833307d90c560e78745063617c44618212827f15f409f80572f4504fe2f98403090a121c31b86330c2e0eec04c83790b12075445e8ea31d4e3aac75490070a461c9c31f8e8f1d5a1d1409f83150182386c14c81fe862b17cc24390070b0606ec1dd81d508b612a404c83770b0e07540e5819d02aa00c406b81ff06b20c5222dc5df09820ddc2c3819d01b24ce209fce8b00d21a4c1dd84ad094204ec74583b106f2162474480c10082116c0598031165204fca0c48bd813202aa238c099111a11c4752840524c922360ea862d1d9111c620a83c1080a02647bb8471111a22f477987d11f164b4c78d831b06f212142438f8705863b0c1538c4a917b1f4404c837906ee0cec45dc865270522363e88f8b0fba3e243a2862107620f0404c8085011e14949cf926b0c7a121c78d8f871d86073c03282a7121a0c2410988bb117a4a7c44686931f0a06a475b8121261924362be8587121a140c9ca44718116101404c837906ee3d142388b11010a023c2928f8b24d6199482884871f0e3c6c1618ec304720c441538d2688e33d1404c83771de6050478d833304724df21f6c7fd0ff619846724141a5a652ac8e1409986f20ddc0a08099049a092448e840507da19948e18beb1c463b7c752841508e23dda76fc405238619941bc8377082e104c2388ea29c4710148e1866506f20ddc74d8f5908323d5c238c865200e148ca7743ed923a0fb404c824d02823a747b58419082e3da42388f52923b0fb4795891d1dbe0264126823103aa199444086330c6e3e64797900f0ce9377e0318dde8ceb3ba40318e230ce93e667978f99201f34447994f99807638fe79b808f0cea3cb4957896a9a231c9c2428f349617) (q (ReplayFast.packedGroup 6 0x1e2417c837703aa041405480031daa002c8e3804d14e24c9c3ff87f9097a12cc372845a801714fc1f484411d36019c978887f240e0fb49218f60801305b43218003000a14fc05483e9020a02643fe857d0ff21fec2c381d509f62c340048f5f0ce625a44b7920711da4bb477680af09ba3b5409c84411d36002c92194c905ae0bdc7b085071e7e0fb41a485f323d902be29f85870afa13ec08280991aaa110402680ae801305b4001800522b6190c082800909b23aac09c91fd1df225a490392ec801305b400181050c86415c93f4003800a14fc05483e90132000c22080091eb23a940af93ab105e462c76d415f815200247ac80031d4a00ec002810501323e2426c92931212243c4899207149e221c92181a71f163bcc8de8f1b296e3c747a240099e5202a4002853f000602643fe87f92e0e002431b93ab008b0be44178788801302a400280030a7e0fa42209707013215f42c384fb001218cc2788e9723163b42004c0050a7e161c2be84fb0152000c1f484410c865c1c1d981051e6e3ccc3fc84d91612390474b8617265e4a4c79e86ab12121f2c4ae87451e71000e04c800327563ca47688105013202a4002804d00064eac9b882d7008a241c4849207121e22740af800925e901167ac8edb09b604f49938ef30a164d442f291908007001429f80a90afa161c27d80031eb23e2402281391de5011626c853f07d2160c2c381710a1614d465740039e6e000c022817f04761f2c79e423b800a0414321823b1e2a13649a842579e2208ee11d8f2682ff3ba409cc04d013202be09e9326808b000c58680050a7e161c2be84fb020a011405784d909ba3d847768ed51ffa207a057c045000a14fc2c3857d09f602a40bf8f390a12160c1f4853f0b0e14cc057813882ff14fc3f64139809a14fc082809902fd02be03b8ee8808b001429f8b0d0c8602a408292ed123625c433687250fda0f343f34003800a190c29f85870afa13ec0548105013201e4001804525da24644a380af09b213747b08ed50e8a23a418483132d7e3cfc2f984f0815f142c2c183e90a7e161c299804d020a026471e81390fd901162c183e9000a14fc2c3857d09f6000c2998079009a02a4082809906f201140578efb1dda142426c817f9c7a04e63f380a5009a1fe43fd84bd097604e442c8359062902be03c9327064e04cc8b88d66808b001429f85870afa13ec00180a90fd9000e3218005020a02648de800325da3ba2001c0990cc65afc184858707d2160c002853f237a14d43c581050ff21fec48b8919234a227c52780af00e23ca426c927900060112057c099237a3ba2022c50b1cda1524735817f0b26571a002cf2d02da095c082866f087a00140228eaf0c864c6c4b492070c923d9a022c0050cde10f402280a92de90016337843d02da011400287c91ec202bc8ad8eac8cdf05b40228005020a02643fc87fb0cde177437f87c9015f3d34122823b1d5a02bc79146ff9aba357c6ac85930b5e17344a78951227a451ca0b88271046351c1b0880d0e4e215c6ad466f82da01140548f4f0cde08ecb7a80af1e4919be0b68257008a3d9c2ef86150c861d54002810501321fe43fd83770ce635746af8d5912d625a42c991f72a4646949038d2b072a0e6c33786491a82334402b8eaf027a0f5405343c9a342173a12bc00504ae0f2479b46498c864e221e4c00507910fb690387ff0ffa29f43078663244e3c521e4c7d50f863e7212bcf7f1efa1efc7c140af81321922022c045000a02bc3f18f9c815f1f44022c0051efe1f2c7c1400b9aba35543af8d32800b02a41f4800b0e4a0fb402280051eee02bc2204005808a0fb400587250c9a02a41d9810501321f7421e825707923a9475586170cda25ac4b491a5240e23044b08e8d1d1e13c47fe84d500090f2600583ed04ae02a47b880670c9a041430b92eb0fe501161f6800b1e5a011412bc7e31ecd01163ee87250c9a02a4082809910061bfc022861704ae13547fe87631d561fcc4b4920707911fce39281050cd90f2632683c88ec7135430b87250c9a137c3368969240e3a341e4d4c90a0e4e5212bc04501521c9440180990dfe1f7432683b3020a15f42c3800509e2140c64b40058c2e041404c85f30c664eb40028eab1f1e3c8494c918929b5001630b87450cda25ac8d2898b04ae0f3c1e48763000a3a9a022c0a90e4a200c04c86ff0fba19341d981050afa161c7c48ea50c421d1402289091042325c28184f10be618cc9d68f851e36073c4ae86930fe63e1a410c4d509be3ff476d40458c42041402292991db613547fe48039ee2160c082878b0b0e0fa429e864d0132185c336896b12d2469490389611006177c45f825690074dfc74743ed87da3cb23f9c73b1f190fb60b68f29001602a41f686170e4a19340828f27100a19b44b4920712c21fccb8343ed8e4a1934082809924da25a4903896107da3bac37f93891d310fb63268725020a49b44b4920712c2185c40287f307da3a5a3f9c0990dfe200a1f6c64d0e4a4394936400b9e523cf400583cd8ff21fec1d585e310b1002e0b687f31e7a002c054810501320fb479685dd0ff61fe4b838d5b131a357c6ae8d5912d6164c2d791a520be0d8453983cc9007192477347f381523cbc7968f3d0fc610f43ea800b0c9a02a40828099161a20843f98f5d1d363cfc82982450ce6) (ReplayFast.packedGroup 6 0x1da6164966a8a0716842814763870250223a5c7f90b5245a2394c19f20991bfe164834b060519d6164834b066519c61ad81ed060d06b607781ac8cdf0e644b944bba2d212ec1dc8f6700060ddc017801d0cea135426f866f1dc605bc18080031e1a0eec7ba83b91ece1804012834f0fca0d6c7c6822d0ce24db2355c38f2a4519d625d86750abe285c34ac3bb1eea0ee4012801d26e6108a33ac0031e1a0ddc30080250cde2b44180834f0fca0d6c7c68a81045a19c611b8f248cdf000c786802f003a0b5c171816f1dc512ee1dc8f67077e13ec25d8f828cdb0ef41df8f9b0b1519862d380eb08f519364a88623a28e4c62082c1050ba105b62d585af0b6216b40b643ed8f160fb22f2c78b17dd096612c8204815f167405745db966e50ac5594549894613760038a1688b3298c07a8aca869329ac07a8ace847708ec59586c3155508ee35c86bb1539057e2a28a2a800f001c09e801d080a0094053800782be001c11d840b0772433211dc3bb21ae057e1dc83bb000e059411d84050c0e18042fc840f082a0d24347854910da07ac01f87d3223644642ed83ed08b20fc40af86e509ba445a2edc7450462105420783bb077215142a389672156093484380390c464e2c16f96948a930ee41dd800702ca1f840f5434987720eec00381650e8207aa0b2d113081e106420a9114800f001c2a48741069205922a4c3b9077607aa22dc5c10b150d261dd83b9069210a6203840d1fb50fc63bc83f0826b04d4160416587760ee40b2400787760ee4003845b2dda10a47f5445b87760ee4003845b080e104c2148fe289bb181c30085f90c162d7c59386b916c9001e22d823b0c0e18042fc83bb0c16001c2838fbf080e151422c8b5f02be0fc459386e516ca1ae47f243f187720efc3a5420d821a2bda003c45b07720eec10684dd1fde176c2a48b3b07862c8400385c5075f169c8b4400788b6135c1e1823b169e163c5a989c107720eecb768feb0c423f8474f8ea1075e2d6c2d7803f23ce3fc44a789550c9a1d144908877000e1a5c34a8728800f4a7c4a289171196001c1f8454989ba0ee41dd96ed1fd60eec1df85bf0a91176e2fc84dd07720eecb768feb0c0e0efc0af84fb0aee16843728fed0a920f3a26ec45b0476181c2fc83bb07720efc20384dd08b2057c27d85a10dca0f3c7f244dd8776116c20384131fc63f9c1dc83bf09ba13ec2bb8549807e14ca26ec45b09771364512445b87723eea22cce49169e150c5a044298fa607aa1f6c3bb077e4d321e7cb2116a61ae45ab417f8b8a05fa1a4cfd70653104c7f1423b87720eec106823a862b16c41c9845884770ef41df85db0bb2162a108c53f0ba1073e012801d014d06a64a885d4834f07440e9889a83370e5c3b4417f87760efca69416d87760efc52e94d314d5057e2cf824682830e3c1d14139aafa287a082ca2b0a822892057c7fb0b7a45a2054c6410826185c99840998d361a7c15f40958be617f437440938242024a038cb17266e068a032c3870d76164c406405b88de18bc39f88110dca1bac34f9548808b1a6cbaa86e48013011c1e740038132000c6d180090c72016c3c091aa80831ea429940098132000c00480410c7213c42be858709fe016c8d54041800601042188f2f0006010421984312e0e2fac20e863d0c72041474b90251e56000c5f5863d020a404a020c099000618e49a9837925c2354a004c19b000500167958f390a123cb2001c0af111a3cbc00180411ff2010400280031e5601c46fc4005815e010400281050132011400484851f26019439283cd1f2d019601d83b10c261fe43fd80951e3e073c322823d00ca536c997896b12d23dec8d29157084a1f44a7492f91aba357c7ca86af25710256969830906523e5432087450cda4cbc4b48f7b132610943cd85072385011602080050c26011424284250cd2041404c83771e92091404a808f02820ccc77b8f1f1a820c4c10840958cca198478f8dfd1f2901161dd8041000a04143ff87fd03aa011431e860f0c6e19a404597070076344471f8674808b19a40459707000a184c0828045234a25ac6888670808b0eec3ff87fd03aa3cd4796865d2526183c31b8f36808300143098669020a026434987270c7e02a405780451e523a5c7939707076200ec04a8671234a25c44428ddf1dd204e4796932f120e52dc0208f3682731fec21285251abe29e44d18d57253e1e3479c40418132075431b93ab0081025631f87270d26184c082809912d625ec33894db048a02547894045815e02a40224095a57e4e0a004c0990ffa1fe431b93ab001101160828e97008a3c4411e8094815f000c79540a980063cac038c04d00f610a445e404191023b3a002c0031e562234797848501320de400288bb01323c4411e8e9708524992002cf29000a185c0828f350c7e19ca002c105013225ac8d28f3303523ac402094e908aa001439f8f3c808b0264005c379117500263ee8044800b1ffc3fc97948007041404c8005000605b432180092756002c8fe92a112d2481c9768ecb00e23b848de92271d9d01c632188688017002431b87fd0ff2001429f8099275620bc3c482f902da190c00183e9020a1ffc2c1858703aa3b5479f800b0a6a3bb4038850b25da4a1c54189191e2a183c44f866325760c4c7b0400b801218dc3fe87f9000a14fc04c93ab105e)))) (q (q (ReplayFast.packedGroup 6 0x73c58c461d8ff212f430385f90dce08ec79944bd894a127c0db80070ff22c5454d86070bf21bb458386c31e6512ee4ea89e10d8627320e7c5af0d4e2c4a0dbc5830afa06dc3ef87d9097506de0e787f90c0e17e40db849f0dcd06de0e78a830afa0eec1de83b908f604bc79986db08aa0ee479483bb1e5e3cac30e8003038600943218eff1e6a011c393937b0462090c0db8e96839f2a0c55286070ff217e43768f33155612f45568a7f087a073a53fc0030ff25c1c1328a7e955b2a940e186070ff217e43768aab07561d0a25ec7f907760ee409984bd077e2c1c54d86c316292aae3a087e507592a9630387f90bf21bb400183bb077208ec7b68f071eb63e443ef87e30faa3e147a38f8f05be5bfa541c583038652a253ac593070e1ce6439880c8cdb2a4c541879514e912ee25d866c8a93177c2a441c38e7228cc25481c2953b45a41bc800305292a0684c8237217d29fe53f8a8f0d8629ba53ec02f003a00ac2d49687110e2134a38816f19f929765418ad303be2a924e0c5a90ef226a60b781a28e73070c46083bb07721ce44d484a5095a270458c45db8bb651b45bc49a98de226a40e1873b0e6a297482f83990e2627e252ed46d117929662d7882294a71bc4a374a17872a417a4ecc1df1ff527060e78abe9353127c0e1488d9fbe22347f442af855e51124aec38d1c6122362048ff4847708ec5b88aad0d7a2cc2394c3bd0772364a34aca6f14fe2564547445988b22962306ca67111a27820e1c1c3015e0a2a281c5b10b9d13a61c583a489134c3c2ea4423873625ca0e1c60d0bbe108c0e1848909d20ebc26044e98846181c30084890e461834378849b09d2126c519853f0c0e17e42ea874b0dca06fc8b489a9034245d2274c4231466122430086070e46183429f86f10baa253c4a8913d228e1d2c51985030c0e17e437289d922d206848ba85db047616bc41483611019108e51981c30912181c30686f10bf21fe41bc800309d22164211895d0a061b9450b44e994660eec1dc86950fbe13a436dc405039e0efa274ca3309d2257426044e9893613a2211c3bb1eea0ee420281cf08451a56274849b0d2a2572274c7f90c0e17e437289c0877f1b1c58741c38c0e180424684890e46183437884a1094e12ac519853f0c0e17e409d84e9038617541df86e522ea26a21dfc3bb005e00941df87f922d216842b088512ebe0eb43e886da89d328cc2748503ac221fe445e44e98a7e28cc2ea8951228e13a45ba8b05166e1d2c4b08b7889d314fc51985d5129e0eec1de83b9077e16bc82f839521960d841c78a5315f62bb45728a732a562c042b087790ff213a4281460d8a9228cc00386f10c1a12243a5895d117a1ca40df89e9175e291a394c60d091229748b485a30a9228cc3a586f1000e181c4ae88bd0bf21b941dc885913b228441c08a7d047644cc394912509b62d2c2d7905c94fb1524519860d09121d2c00386070c021c8c4ae8a5d22d206842fc86e522e929e65a186b9163929762a48a330c1a12243a586f1000e181c4ae88bd0bf21b941bc80031382216450bcf9113b20a5c11d49d9960251bc5bc49c1917a06fc4ca89a90ba626d62d785b114d526a64a78951227a451c52494450bb62de24cac00306f20a5a4aec74b09360ebc5898b1516320de400185af0d4e2a6c0758294911b2d5cac78acc88b32b0c22c89d88c1b1524145445983362d1a145c1391465091e2d1824682ff11644ef4139805e009414585c90272212441c8db12ec104e6508817f12ba0a2c446858d0b921fec30683af0b4626544a8914714820e0409c4995820a16b4515460d8c1a20f4a29499395821ae45664961870255f20bfc8c1051605fc2ad85cb0ff617241d781bd098125764608a3a925b0e048f9428b805e0094496895d0516063c4b089e9142228245008a2b13170cfc1be979722d50a2e1459630923b0d54a2e40e1877a0ee407085a708f61aa482e428b8b960a2c48e896712da25e6253856092db1fec2e295ea92cf001c2538a16851720f43d3892d0ff60eec1df85c102fe14f429f8171075e22f4ac889e90b620a2c2d885d7035e0e5c55e495d925a23043fd895d107a28ec50889e9148216c41c085c514e60ebc50f495d925a00bc012895d06b60d3c0c78961142227a450489ef14565c4ca93496187760efc2e087a50a792576a318025005e06443b4802f004a06444f48a2b141205e4831492d838a24764f485c52a162124a31892d123a2712496d50b109246bc4fc491d8b621fec07a8397036245044a783af0e9645a445e85a30b9e066cae549199092072a48bc59307021d92489c83d2c61243e2c983810ddd24368fa87c92b691f363ef87cd2a39242641e950e918321142e288c0920f24b44aa48c1a8b60eec01283bd00562302476c465074523a641f943891831c3c24c84ad2a320472417c16b105d22fe4a7914122d522f62c98591166122ee45a946d0e9627e451d86a90b5655042e28a46916b214c1d688532aaa1f7400384a5142d22ce3bd88512aa9227e06f9174911b1fec97348878db2527236bc6d72939205636c881490ff1fec4ca46db831e14f2330c3bd07721b6c330487582de578a436c6a908f521a642993e690bf1c4415f482f87720efc2d195a69043169c07081a2903f16a409d81a290070d2c1d647f38b4a38723cdc77b0605) (q (ReplayFast.packedGroup 6 0x21f2145c3fb2601040632a81010d1d091e0ef8286845b30949918c28845757ec64641cf800e18cca6341c3803249720c8c7472f0d05fe1a283a682730e34a064105839a18940239418815f0df4a09402b85922bca00ec9351255001e00385491465001e00e853f000e091c09c8a470b5e064401585a9015e206c3548a3b020a174c2c78a24820b16bc4a7895512b644f443b887b282e1cc41d3878b0cd24eca015c1910272291c1c785af14825a6c5744007800e1d540c8801d0a7e04e43bd87811482291cb4d85af2d1a26944d7913d125e505c1f68104800f1d542fc860b000e1d2c0e18788800f1d5400e85cb0056001c0e18a250a8205fc51541c38322007429f813907e2291c52085af0b2646ccb46417f8b86072a00ec0071422007409c8a46803b00ac4e2838f003a27d4085d27b1c6102be01586d714f900761c785af003a02bc3fc89f90baa253c4ad913d10f6505c1d2837d0e9628042df916114561e5450440af948200be1c785af0b2624b200ec38f0b5e02bc085801d12e647cc37d837d110e2b7200ec02f003a16440bf88752b8905fe2d791e50d521b6437195411655042e1c785af0216164c45e969b0cc203ac3948b710d524fa2057c0af021622f4adb969a82170e3c2d791f307022902057c5af2cf617544a79141227a3534a08847314c500ae4b3810b13d2152405785a310fe28cc015874b0a7e12b42ea894f148e44f425086070bf2479437485ab147650443b789f88057042c057896d0055042e2e3810a805700ac29f89668057001c25088bd142226d4015817f148100ae25689b514ce00ac53140af895a02ba070c6a9293902be07080af051603862a480e10e9616fc4bc89668217070c1dd83bd02161262070c0e10323001c50840e1837a28cc0708a3a82ff0e3449640e1936a2904015c38114e6038450f40258b7a20ca003c1c5037e00940bf89c9039e277c003854914660ef41dc85a701d621fc23d89e30dc60e6c4f0859321da216c4e840258a9228cc0bf89d50b22272400380250056064408e822d21da278a0c8c549146605fc4ea8591039e277c00381c307760ef48d4849913a217141cb885b13c505fe0bf81910b4e21fa0c8c17f000e070c0c891a90b4e03ac2458a9c832305fc0df81cf0386181c30085f90776182c669902114761524519819114d62b3c0cd86db16f106460c889f8836f253c2ea41918a9228cc4da8007077a0ee4aa080eb10d905fe0df85491466073c37689b50386181c30085f9077a182c1dc81b719a61b6caca88bd0dca13042e9894f12a2450489e91470c1a20c426e882f06b211640bf880d100e0d843aa8191224a40ec9fc84d9069210ecba2952283231d542a48a33037e06dc36d81cf105e11641ac802f004a064430385f90dca18043058cd3000e4f6ca8a9349079e08acb4e43cf8c02009430583b923621ef487b866d1f6238243ef84df09b258940ce904a82ff152451981cf037e1bb44da88bd0ba6253c89e85db0c3a0f3c2a0817e90630e1498c880d101629e43aa855f048d13760e785491466137456e41b7839e001c0e186070c0217e40178025003a182c1389181036e21443728995052e0dec9ab977f2a2e0b52376c1bf0386181c30085f907760ef430585c5045a334c24c46db90a222ea30ec9931595176e5ba8b370d722de2239c5c70e9508b60e18007230209c48d481cf0c0200bc012860b0ff61714959837b22d21d2c6cf82d508e6545c11644738c0e17e423986e486970d2c8ea44dd956a2b8425ec5af282112ee1cc885a875f40cc47f90fa8477037c14a41cf895a009430088572eba06dc8d8801d039e0d743458e5b04c5073e42b83ad004a0074052860110ae5d740db91b10bf20d64102972513dd06de003975d0386180413897492bb505b6421883882bf0d2c9b54007800e16a445a86070bf2057c374931c82bf001c3a5854902be126c2df856109b9001e00381b7135e24bc2a48a3302be5a6c0df85d30baa14fc0b64007893e001a0dbc6070bf21bb400388570a9223040af81bf1492176c519969b0b62174c4a783bb077a129425d90ca800f1524519815f036e04e411d83af1466126c0e785bf0ac2001a11dc23b0c0e17e437384bd075643e225ec549146604e40e281bf098200741dd83b9075a12f4418861d0882156c53a8a8e897b152451981390476130430385f90dce12f4537868d1506187621e816d151d12f6012801d0462029486095571f8512ee519969b0b5616fc2e9856112a2001c8a386da82bf0714556924b036e168c8b4801d005603b40df95b10a9228cc55588bd0b56174c4a891471492152451988bd0b56174c4a89147129e44f48a088c1003a17e410386070dda0eec01284a50b7e1b6c053815f10ae2a942ed84bd0736544c0d7861d097602447f48faf0a22297230ec61d01223fda556d24b093e06dc2d191690a922aae51985ab151d2a961ae94229537164c7e24a939f6e08d412190b2951f27d451d86a714812a2e1d590771f8208fc85f4a8387560992540c24504823eba53fd1e3150208cc7164a6f94de2a2c66b86a7151d05fe1cc941114c605fca574a758b5e16b45ad49cd83321fdc1cd97468db72a6c583942b16291a562c9966c8c3b273453a89e0897b1a542d78a92836f1fe43fd8549097a06dc0038a330c3a073e24d8a9b162a) (ReplayFast.packedGroup 6 0x1844339863f16160b7c793406d8ebe327a000c0071e5a0024005805b03ae001433481cd00061ffc2c487fd0b0615f42c380011e06190c06881e905ae0984331860f12ca1844170924700b225a490392ed07de3b9402f806d045e0cc40a48ebd2c123372130c5870b12000c2c1857d1e0603443fe87f90fda18d43c484d5265215320f4c05b1e5a00042c385890006160c2be8f0301a207340028009001619a41bb81e90f1614cc6f58fc90fd907a6003805b1e5a00042c385890006160c2be8f0301a2001400581d70ffe1ff478586630c1e18441f540d18006141c284850b1e16400c7724001800e0734002805b0012002c0eb80030ffe1ff42c187fb06ee161c30c80010c6a456430782ff0c7a198c339853312d622c40688d331be637ac0f4821d008637643ca8ee081a3001c0028619039a016c00587fd0ffe075c00480010c6a183c8ac86631e5a0344130850907d509867a082dd1dad034621d8f4c8003001c00281cd00b600240eb86690ffe1ff400086310c1e198c3f64001839a001430c805b1e5a002c33480d11e8e3db47c78643248e0b7c4b589691162481c3f681e925da000477a83ef0a0e400a068c1cd000a186402d8f2d0012002c130847305c2190c923805912d625a44b888b1240e22140f392ed01a2067475940d1800e075c16f90f11d723be47558083029200c406880a684c3000c1bb81cd0602001400586690fda1e2c13089951af909863fd800b1be61fe46f88f3d0d7637bc42a88571bda37842d7838f276a505a004cf2d0016016c00281cd1e7a09841f88f291e4e09049e083cd0012456c79540098c321ff42c187f90b0e3a74755936d248e0b5c4b591a5116200249c6920509aa1e2431787bf1d4e14cc75686c30a12391a1e6c07904824d849b78ed084c3000c77f81cd04c23c9a199c37910c90986003805b2386199400581d7000a19a40e680030ffe160c3fc87fb0b0e0904130826525a64e0c6ae8d5f29361eb466887ed2aa2580417989a51a664c646aa4261800a090402d81d7110218448e186650016073479e82611e52011c1e681e9116225ac8fe863f16161dfc19943cd800a002c0e6805b03ae220433482611e52470c3328f3d0006160c3fc87fb0b0e0b5c199863b0d521fb44d187ad235a54dc6508c07193e55444d291fe866709049b080070ffe160c2c387bf05e614dc768804b2475098600183770eaa0b7c1808c62801700144518f3d000a016c796840d1e5610640058087090a0984754400b83ae220431880870832002c1308ea6801710640058e9684c304f496c400b86f218fc03c8487001621941188cd9132225ac4ba813d04c2184c354954708aa11c496284dc84c312a4bab81ca80b7001433481cd1e7a000c1bc837704ae152413085ab079a116419985f91d263a8c75584131d3618d48ac805b130e0bfc7468ea71d120a6c26f45f980060de42c485830afa0ddc2c38419082e3c147be8f570c6a456402d898705fe3b647bc829b1d6a137e16e82811a3111667a184191d310f3674a84191e310cce00183770eaa0c04334826104ae0f347498ea305be103422c8e9d13460ccc747830f1a5d0f3600183770eaa0c0412b841908223c147b4803909be4e2c1e688af1346455c48a8ef08bb749a433945ab839a001412b866900061524945457f90f65e222a4c1cd00060014334825d26fd137e7a182df1ef911ce7b782df1e810f361bb83351e863c641e68f7e88b33ab40018e931d320ddc74a8335079b08cca5940059e5e3cf41e687df1e7a073422c87d30afa161c002862b09f63cb479b82e31d2e3ca426c84151bd100163fe87ff08e61f1c22c8377000a075c30183350d1e215c0eb8f272dfa15fa002c0070ffa1ffc23987c708b21f4c2c185871d92183c299865905c60014b7e8d3488e7001ca3f847285c7000c7938eff05be3cda170c00305c63c0478482e11d990b8e90b82df05c63b4a26ec0031dfe3ac41408f32879b0f34797448b8cb2094cb5f43cd839a3cf41e6857d0346012c9b9813d00461ffc3fe80ad000e11ce33e92d688b3000c1bb83ed8fa60c021e6c5830b0e012409b9303015a029c118802300be01ec03b8075079a14d43e3819d0b0606ec1bb833300060fb422c8eeb1dca0b74765445980063c9c21d93211db20b74782443b80063c2c16e8ee087db000c1bb82ff06660fb47a68f431e263bac286831b1bb50fb61f68c5f180205e463443ed9dce47ec77d43cd800e1ffc1bb8587218507360e688c31e5d083e033840f264907364618f3d039a3c441078e97049e4dfa107c7cb07e20fb412187e31e720de42c185871e5a1064a608969240e490c79591c30a6e219419391ac839b0fc40e683ed00061fec1048645046e083c74b825f0fae1f2c3f18f371e723cb43a2841914f6357c339896b12d24a7c8ab83cd268e1bf479a420f87e208dc32283ed0fc610ec3398969041e0f362428fc6841f0fb41f882370c8a1f8c21d867312d622c479a820f1e661cfc1e6420f846e1c9c0f3820f1d623afc03a92c4887708dc3228f2d081a104c7958f2900f61214a5d8f351e6626444b588b103ce4b1475843f180063bfa1f6c0030c323bfa107c2a700d6083a1e7d7a911f90ef60018379052a4adc4ca43bb80063c4477f82351d2d0ee60259202869340c48a18d4c8173001c14c82970172))) (q (ReplayFast.packedGroup 6 0x21544fac1c113c9215642a838503ae0e344fa8a430b6e5a6447d9141227a4d9441381710f160ce4502833f063642a24fac38d10aa1ce4502833f073e23ec8a0916b24a2289a4f7c38907162ada4f4c1d70036008c0ea8d772ec5278e053825e93c30d5434687ec93bf51cc427946d0b36006c016816f03462c5c510884f093a128c50d8a1313ab0f0c86a49d18ef2453a42ec58f10b927262e09752938b2b7c35d8ada936b13dc23d49978f724aca4c9c6c9107215dc8d347b58f6a20ba0e7c271057e0dec16782d1039e035c072803090771c4441d498f842a4752376c98f17722eec35c8bbc89bb0afc1e682ba88b3265c4c983ad08b21374149965689bb116426e915f2e52528a22cc99709ba457c8bb827108b20a5c0fc80530dd911664cb84751326265c14983070c5e26d426e82712c3a1b9434d8458936b265c138933309ba45dcb0e955d066211660728458932f13748b0915f04e245b414a81f7132e19b40899170932f09c414a84dd22ea18cc99991770c0246a403f9180932709c426e819d10e20dea4b6c4291fad23de545896d048223da4b6cfa9048a41ba26ec3770ff20de43ff8003060213744ca82950c5e2a54a7644dd86ee000c17f819d06ee000c18082ff0ffe1fe41d689790fa635b43bf84dd1322059c0b0899303ae25b24c9c3791326153415d49938ffe1ff41bc813f0a9a0afa4c8c0030ffe1ff412e97630432021a4bcc857075925d615f82b509e525be12e896d94fe29b2399c00306f2265414a873308b125aea6c81ae92d31b8cac54967871a53146b2495784f2486a496c4650e5124563fc94fa91ff1e1cafa935c91cb15142ea48c38b221d92460c6c311451d1e3a38836917b16b439448bb89a2060c29b48b5804e008436d47af8f6a1ebc04348b1890a14e2457c5b11ac9228e1c09403074922062d48169290521fe22586e322de03ac24d9485232921f62d788758b1e21cc98c486d87e63582432c7a50eda1dd441744e58a8213142e792fb09c9073e13881ce90b709c48d481cf857645d40e78294906709c406b8113288120c6483845c905f170441948198b5251b4aaa874b1bb91ede2de859b106e1d1c41c47758e361c5404347738b8a47ba199c5fd069e0b242ff85f306651d2ebcc897f234e1b3c04347478cb6469c34d81308e731e9ca9e409380c200d4049426f919609ba394c58f0ba11c1e8849137062242c2382c4c50b5a145237ec3770ff2000c17f8788825f04bc91a405580aa2c5c1f386351035001e00391508ddb001c9a546db800e568a365c00720451b1e00395c28d2b001c7cf4673800e1dd2336c0072c85198e0038e1a8cc3001c79d4655800e2392325c0072ae919160038df685e7001c1794625800e569230ec0072f21183e00397ac8c1b001c40c460b800e343a303c0072c01180600395d48bf3001cace45e1800e5cba2eec0070e0916ae003950c8b07001cb84454d800e4bba2a4c0072ab113ce003960889df001c99d44df800e583a239c0072ce911c600387b688b3001c86c443b800e4aaa1e6c007298d0efe00386ca8667001cab84331800e1c1a170c0072ad10986003949084b3001ca4c4257800e522a0f4c0072381034e00380d283cf001c27741cd800e48b209fc007244104ce00387728263001c8f04087800e183a018c0070061016e2e087a5106500260999632800b013412c4001839a00140048257000219a479e800306ee1f2419a825d1e223c9c60e83111e7100e62c985af0e7100260028669039a000c02d8265026205c404397070ff2357479e80010a7e002407785dd1ab2164ca9c81b519a100260028669039a000c02d8265007204c4acd865f0002002409f4131800a19a40e6800300b6099401c8f3d000200243ff85890b061fec1bb800b00fe126439d971a81a304c40da8ce0810f016c01c8f3d039a001400080090a7e19a400187f90ff60ddcb838265077e17743ea8301010e0b8c69d8d3d1a6200bc69b408780060ddc3ea83010f92160c2c3885701a2021c17040d18ff21fec6928d391a7634f469b806d8732164c42d405b80f2016a01cc06d00020734004803926fe1bc40008f3d0bc2000c1bb81cd0faa0c0429f80050cd21fe43fd970701a234cc69d8d3d1a6e0efc2d785930ba21cec1de905f12a234e468c914712ad03463ea82e2810f13cc8e88561029214f201cc0050cd207342c3857d0b06000479e80090f921f542f08379057e01fc01c970701de01b400183770602075c29f87f90ff6044c08d80d105c2021c3638d5d1abe3564668839b0c95034669d8d3d199a1a5469b4087800e13cc02c856122a214f201cc131007101b60028669039a000c132821700b715f409e8039a6e64b544cb400986ee470c2918665200e0cdc19991ac80030004004805b000a19a40e682312e0e01e496f400ba67e0cdc11340018012073402d81d70002220431a80050cd21fb400281cd0012016c0eb8001110218d40018377060218c48e18f2d0016160c3fc87fb0b0e268c01c8df11be61eb48d695372ab6338c6be9551070e2694a158de707b2127c6f495b31bdd00e64d191c30a0e075c44086350c62021c170805907e203444b5896f12e222c4527888500723be416f8eea8073153401c806d05be3e3c75581e7014e04dc75c406d8ff201b47a5403980724ad2068c1d71102) (q (ReplayFast.packedGroup 6 0xafc9d6888b06f20af2305c4c90aae16fc1fd8040857b09e430f84ef05e61a043f642b58992155c15a87ad24a6000430542b580de1c4c2df82b50c160de415e460b8492044c08c84c90aae16fc2d183dd03d24d8c24a84fd08a214cc0208964856b13242ab92d30082575a124c7130569063e10b8119058101be037835d09520924719406f8e26182c16082170d165d8c0c787ad0f52092403790ef094a0bcc00085570b7e168c8a78cdd22f501be345818f0aae1c4cbb1860b0e7e01bc4c882c1042e1eb43d482490b7e2b2c2d1917a959713242df853119ba126481084fd08a2259469f460b8d16063c26485570b7e182c03789910902168c2c5460b8232044c3459763031e1efc1eec5a303d2453a0c7c68b049213242ab85bf031e1ffc8778451095a162c1ee873f0fdd0f761ae919c831f09242df855724ee132429983fd07ba1c4c016801b0c16063a1eec4c90b7e155c29983fb07fa49dc345824905e61fb41aa8cdd0b46453a124c7130992155ca9b811b094a5ad40c48183159a1a2c09b830d057e5234018821906ea09e41798acb0ea61fb43f3808704920f7439f863a95970bcc2ab85bf13461e7c24c8acb010d2b36a9b84350992155c2df83df06192b2e1ee958087bf4b4c1ef4ac390a21832560c5a510352af608a810f006218946cd4abb8d16098c026825c81ff01a405980fe85f30be4a824ab7859e513255ac63909e11e863d082d1066d132e26581e080df01bcad04ab38d8645f201fc7eb007e1fc2557c7792d092ab600c801503292aae1c38e7f10192a8639d8858953b1894a9b485b84e20aec11087f910b65a4c069485b8ff209c48ec885a95370fcc9664a278b821e9441e883688cb1194718431f86fa0c7a3b5c37d0ed5181e1a786068b03160451346fd8ffa1bf2382c5410e092a5e00197108853103c2144993907e264a4e8c5a113a12a4602593269177170c45d48b5803222d23b4c34f0ed11e0e2d287828e73211c39c40058c5a0012547c6d12b250b6e1c182da8c071fe46e0437187220dc22f0c6030bc12a363fb963685b3066416c431f867e0c7a3b5c3890ed5182e15a860a9517007ca944a8987165912543d4691fb11a562ee8694950b0df46c14a7d86fa525a53dc6272f4929e61c3956694eb032ca434473869e11ca537c0032b5d137e1bc84de8e8f17040b6455589921554436416d90861d1c0b64a6d907a51c2535c58f184a047c0d28a4d14cf172c531d24b0395297628092b7141129362c98c2c94932124a314a1fa8f6287a523c2712f4d23b647685d08f6f21043db4a438dc64f8a520c7f906f525ee4bd94a6947b18242fd81d903aa0a54a78956e94774554a234809867e0b1c4044a378ff245da519c5af2a8128ae1be91e8944f1614247853294430dfc2c78bbe943716c482c4a1195c60e4455d43bb8a520eea500c541281927f63ae87590be1270eb7095b493831f443e18306931f0d344c7497b91f6450489e8a1a912f25ec38046e7867e0a061c08897101504de0eb81d514020cf43738755050206f40e3835b06aa1f6c12f8137138228bc50889fd13860e8c47e9147230a28f250dd249150e5112153c2a720f527f61c68389149927962c985d08dcf0b8c506828114020d6c1dd8355067a18242fd801b004600b4373818f145e270c4fe8a0513ca0e24a1e85b111f623f44b5914702f2289c50d816f14424c6451e95550b52206c42688210dd1286e26485571392261452149c386fa0dfc54b46e7837a0a064e182e3141a047c500823103ae006c01181d505021b9c3eb87c50fb61f7412f80a70866411c87590f521fe435432092a08dcf284c500835b077628bc52186e714020d6c6c28a3d0b5e0e3c500833d0746240c49789f18b26174a373c2810c1217ecaaa85a9109a206caa981a2850328041aa8a0514020d6c1dd819d067a0a043aa89c11b0a50f447e914713e228bc54d8a3c850328041ad83bb14260cf45158d85146650f447d88fd227a451c9eb8a1b14020d6c1dd8a13033a006c016816f023e18242fd81d70036008c0ea8281146e1b9a140c11f05c6075451d88592022420487c8f3d050253ec5504a3b83ae006c01181d5146f1a2c12f84b1014d28ce1c48aaf16ce2ddc2c99587265a2ccc24f8b729457047c500835b003600b40b786090bf6075c01181d523ca555442687e10dd2553412f4a1b93e228f4a158a1a944b164c7374a1f800253ea509c7fb22ed28461718a0c94032804a3f9763087e284a504c5a903452806a3f801b004610149b949c1803600b44e049c58b6225be1c38a7287db0d744f443af8de20eba171d1771e7a0eac1f683bb22ee1fe43fd83ad10ae0b8c504976312de2a345488a85151216bc35342e38c1217ec3fc86e70fa628043fc82e3138a3cca500c2e3152d0fb60ed81d514020d641f683ac940345dc5048a110ff22a3450086090bf60d641d688570dce2a2435d8f3294230d5cbb14a0983ae07547978eff046e3c42500c35912dd27e6219843d0a0125be0eb81d512dd27d68378fb9046a42624efc6e52add21568da8be48777215419e83bb13be0e044fa94a711fa451c1c084a913f228da4efc9df14790eee42a81c7141a075c00d802306ba27b405283bb22ed21560e489fd13be28f4506838510aa27d451b838d074a23f48a389f9aafa127450d485593fa) (ReplayFast.packedGroup 6 0x745a447058c5e17722f7c70900b5144e2d885128bdb23d428a8b3f0b2a2c9228ac58f0b222c6a289c199076a0edc3fa859311e625444f2441f8b2e2972006c8f5146200342c785910b26288c50e8a3f14da1de49258a4522de283c4f9810b871e042a1e4c16b002320840e5400d91ea28c41d983b7001a1e2c008400d91ea28c41d983b7001a0046289893d12a6495a006c00d147e0044522883d2c29004647a8a310b5a141c1db83b50fee00444288a0f071e05ee8f483672681004647a8a3128e2107a006c00d140e23d451885ad076e0ecc1e4851502f20c4c4f381bf15f6283a006c7050fea23d451885ad076e0ed41848785160a17bc008800d0bda06940bd88a113361e621e4c8f5079228c23c2c8f50f0a28c2382c8f514620ec41db83b30f2a281c5838a2314ba27fc1a7936b02e21c1449d893309c613840ab8755281d2c1e47a8a310b5a53344ff8385160e58345074b01876e0ed45804b0791ea28c43fa85ad076e0ed40df8b0593ce2c060cc934095f7164c1c08afa95db2bb40f04afd87620edc1da8f651ec64d0257dc3b7076a23b41b6836f26812bb626681e893a706f44e94ae99c622a7a3c2c3b3076e16b43c2416d8b8a05b2573c85901b918c62d480551412016499b83e70c62528a572c7dd0fc6205a571c34f281d107e47a83b1076e0ecc1da93411ec63e047b9841f0ac123d60e488f495c306fc52d4aa996de50ac5544adfa58a4b545044add87fa029a47ac8f5141d154e2dc855295b71434a894a0d8f5a219247ac8f51419275ea7d89d6958721849d4919294bb0ec41db93190ebe485247ac8f5095228e247acadb0b2a288c5618a5d033216dc47a9473147d2b6e1d88ac30fee0ed41db8a5d0b6e0664490892708ba1aa447a8a3f0b36213c8d348f5876e0ed447a4ac3957a28fc2d58a44803b117400e84e0957b0e042cc8a92953b0b24b394a9387620ed435c93ff2af929760e089e6947b1aa4a514a3790f62572517c381294d284e35c88a294231e9492948f58b321ae447a4a0d893a2872502c5c327d9158e0ce856302dd27c60f381ba93df1d347d282568f0f4d743c3959893db09c4167829722ea014c014440b93da448c205912c93db105c208911c92af112c3c188810b421fe42c584cb05c6255c266802d0466358cb8183ff005127a6a7d844b0b8e046ca9b858b0996358c26682e30c0e5d2cb8149df8ef2528cab98a5c9367119c92091d085df09c409b964705dd21e62cc911e90b7182c2d183f310b5219630585bf0b46155c264853324a6216e1fe800126c61144229801a90330ed41db88f28f6f0b8c0c747af8e5e26cca22477586a251623a5c5af0b62340a3a3c591223d1cf6065826910f229e2399c5a502d91b2e7e5823921491a767268e4b293e388234ac0572cb919ce481892f0b5e27c2331c8491069009642380248cab1e54355464ba75e528a322c6b91525189634d92008c3f18bc15ac69d0059006e00d82b487bb006c1ee461d80362b0a30cc01b1579183e00d885a82db006c0b6460d80361d1a303c01b1539180e00d87748c03006c3d745fb80361d2a2fcc01b1031177600d88648b57006c3db41cf8036073a199c01b066502e600d80b8800f006c003458380361b2a2a6c01b0d29152600d867289e7006c331447380361952238c01b0c9510ee00d86028873006c32242f380360bca216c01b0c490fb600d861c877f006c30743bb80361832198c01b0c0d0b8e00d860085c3006c2fc42618036177212cc01b0b55095e00d85828467006c2a641e9803615220f3c01b09e5076e00d847283b3006c23841d7803610ea0eac01b077d04de00d83308267006c170413180360982069c01b04b1033e00d82568157006c0f440a58036034a043c01b03cd010e00d81328063006c098402d8036021a014c01b0061008e95388168037006c01180290462010c0529777005a07540eb87e127e9010e02197770fc200b2021c02903aa075c09e93f4805b033cbbb80290462075c00d802303b60cd4016804305c645dc42b88512dfa28f4052402d83ae00a40ea8a7f2eee1f4c3ef80cf0462006c011861f217a41bc84c90c7015610e42168d1d080a42e401694fd00e64a2494740cf83ae00a40ea8a7f0f8e5dda021c029140a2832016c02903ae0754839909d046642ea014ca3713da04dc0ec81d504760a540ce827d03ae006c01185fb0d16097c05384050052411c84090a521ea010c30c80ce805327b409b81d503b20a542fd823b07da284c4f4835501d655bc354801b005a00a41dd89ef0e6645da014c029145d0eee4f6835b07762cb45bb8afd15be18262c884b986fa2efa1ddc991141900a61dd802913da04dc25c85fb8c1217ec07589de897327b48948136805327b409b81d903aa071c0148294896b1e94ada402983ae006c0ec802303aa00a425c84b5014e03b412f873d052d27be4f78a1091e309a4ab2423591e242a484282351fa92a4e2cc88a2847b2a4c7db906d047a4242569c5b10d4d2b4635d914a940b0d0c5024acf8b62259a566c5bb2b592b2e2a091f293eb05c4afc49918b26228a4b2d141227a4d94a0395128aa713242a985368c3f075c0ea89f4857b07c4aad42b585e60f72124d35300ae1402037c06f0e26182c2df8249056a13242ab82c1057a4b4c1ef93ec857b0b042ab87ad24ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4202100c29f0b5e215c49e8a952e9232f46068c3f18f631a46138593070e077c16395c92102237c4a78201269e4f0c17285d1214a3f2c6d690f486332e3c42b893d032632f46068c3f18aa31ec07a838704d24f7c4e6831920c5273e0af8dbf069517760ea89ec8adf16a4434456d8eaa1aa417485dd28d509662e2825885cf15bc2b688ef2ba60b9a12cc8370f3a09624e5c38f227650424e1c14f138519ce3399030938f0e2c8f449c38106065222cc35908b126aea7f85fa89f316a4371916f089621fc07595e309f211ea124c39b0fee06648a0913d274623ba0ffc1ff27a609224cdd77311f525a613889689287172c4a14985929e552a4a9c6732d3124f642b975c927753ec49bc49b0001245617987e90d02596c01648f58f521e7c016483b84ee10b2418c4c91309207e1c793b52821206642188168f331c0c4c947058dbe206a2f6c3d907b6180c57682571c8656d22eec0c302ae28222e6c83d16c5145606f81a288d71a341af410b8b8604c40dd400d91ea0034518401d938649d2006c00d003a16bc3fb8a230b1e042c4f381bf141e0e3c8f485d306ce11aa085c1a50b5e1fdc51189e70b1e042a00eca45003a003400c8a3e8a0720f402d83bb01a61a6c2fc446b9032254221cc46b290a1e6450443b581b2039c01443b18c52189ca5140198b8a16a43fc883d08725554a3694ff0bf61db43bb861f0bba162c269802700320534504881f01d9003600e800d147e29b4522400d803a003451f85af0a7e0ad48f286a91452151450a849b143a0ec41da85911062552a15ad1e50ff2168c26488650c164d8ca50879f056911e6264886510b651e46b043b78d762aaa00ec01d001a11e42c987f5076e0ed452289e7037e283c1c085030b5a174c4a7892106da47a2281ca290a06288c2a38a1524a228e455e849b1439140e51483810ff6164ca7d8a1d1526596451c44798b621fd42c9810b83320ed41db8921239900762d785930fea0edc1da85d3129e256c490887b0332279c0df9699141d003600e8705001a164c1db83b50fee16bc9a0836d06ce140c4f381bf23d2283a006c00d021628a20bdd2c10395042e00e8705021605ec0df89e70fee11e448a85030b1e288a23cca1d0fee1644281417b8216007438281bf14ca05ec59787f70a06287c2c78b4482f700740cc87050b5e1fdc1db83b50b224d02085ca3f003a1c140858a0f02f61fe4a7d85d5071e055c4a8895b126621ec23c887f15d111e61d883b70b1e138a235c05922b2502ca5143b3a8da1f54a51417b8b5e1fdc1d883b7076a28742c885cd129e2544490892908ba1aa4a3694a3266e1f547aa410b941e1fe4382801d02f653ecaf1838f141216a43fc85af0fee0ec41db83b5021617449a0895112b624cc43d83b329461d542708ae887670ec41d9847908d63d5428f8f5082f700741c787050b5e1fdc1db83b513a214540bd410b8b1e17b4af1810b153d20863dd80428f332c5ca514785892a14f2289ca090b523ecca51441f8b5205b20d4c7b92b79007600688f5003a291420f851303522d345248af483531fd42c981a915e2140c57041a9949206a49288af8835329242c987f5076e0ed43c281a914a11e163d295b50de229242e087fb09121aa435c86bb15d6208454c451396aa292457f441f947e107c289870591ea28c2289c5130f0a2af438287a50f32547442281bd13b91e669288a608f0b144c3828785138e128452a478593a61e94ada951d108a17042c987fb037a27743c289cb2bc6055c3cc97b50d52208607595e30b4e219422596630b1611ecbb0829b09a201640c481cc8f330ec41db89ab126a138c4eb47858b264cb41c592b3139d1c1652d81bd13b5107e382841f0f0a1e64b2c8b508f33144c52d85d512a2256c8a3887b00ca40c455191b915891e163d287852b6a4acc93d838120620e941c48ab9091a54aa3c2c11f073a23d40e5441f91ea2c945a688f502462b5c3fd841f29f62cfa399c1890cba0bcc22783dc8e0b2af447a8705169a2d4428988450baa296c4ad963f10f640c45624705957a23d4382925116c11c1655e85130baa25444ad914710f640c43828a61159246e455447058f4a170441d88452a3a292a281c3b7076a06a60cc85b1268101c6268818302c24c1200ec8f507620edc2d4801d0a0620f40388b69166a2d643998a690b8611a45a4858f035223d45b4858f07620edca51916f0d522ac4382895112b6233c499887b09c6055c50480c31c620dacab644698ff213243bc91e50aae11a2399c7f90e6653ec5a4473391ea2da41c685b10b1e2c041b491e88a0723d41d883b72aaa51c43aa850316d22d242c784e112662544382c8f50baa2da2281d5550eaa51c400e88f507620edc5b185030e0a2d3459c8b1f14b6163c270950f126e28dc5514503a8e2007447a87850a06163c2f68b4d0e662bd2281d55528da18bc2ee95550eaa0edc1d894710f0a1384499895116c623d42818b4c8e0b5554382946c8f0b2c6c59c8aef0e67170439945038a06296a038c851107a2c0a00ec8f507620ed400e883d16d216443c28b4923ca1aa4038845c8f0b16441d883b7076a01c422e86a9294606a63aa84e125f61752038c9290351007622a85a911ea51b4aaa94710d521d5403885ed003a2d8c3828a5b169a16c457e401d88aa17b41d883b7076a) (q (ReplayFast.packedGroup 6 0x492cbab975f15ca1f6c52f8291984e4fd49698abf08823262116c021002a05ba0b6c1d70e12198a0a5ca2312f255543aa81e50b52469c0e488df02962824925816d075a2b943ed822d08ea065a0b6ca2312f255543b681e5249616a48d3862f171e072406e814b1412030c40980eb0bf60a44a7f8e030ec205b426e88c712a925e6511885103c9237e511975b03c920563788d448777194c160414b83ca052c0ce81c9144616a4428924b11665d24aaa87550776297c1d68ae50fb608b687590f511be3f2c121822c877709c46b741c38b520eea0b6cacf0ba5052e0f281c91026288c4bf816d0b521fe4428924b11664c7430e93432aaa1b34013816f002e070c13d849b06f615849d883531029009e013814b274905b65c781e51026072451185a902da25e24bfcb8f1026288c0f285a902da13e40e4897993261d864bc8e0312fe1d824bcccf90b2225e24c9ce791cee372cb718d048ec31d842e985911cc125fe4a79141115e315240ac1332c9a0ce2409c1bf03cb079424e8a2303ca213ca3986310946329464c89d5195d0066a3880188db3270c15d42ef909a1b6440a897f0eda0bba0f2c1e519711e8eb418d4c8f3b1c444c9945b0aee541c3d1879d106a033c409490792fe075a2f6c5910a8e0f0c2e7890708c107962f6849f03c920d60eb88348ed70dfc8f941e58ed6322c0f28761071e256c43d8e31187d2b3e2c785911ca51dae51188870bd91d863a38ca483cb17b45118cbf2e5a072a0f1c37d071e0e9447d913d2a2645049b288fd11c2078c3b081e50ed51ade072802883c744f4a2286470f1e05cc0f185f102b621ba172c6b703ca0a1a0f1c383227a511432391410f1e4aa49d1817305ca078c0f28a54958b19a43e9864a92f325e468543bb95561fe4a17883d07765554a36876d0eee025417084ef249e54044eec2d52bca28221ddc83d2aaa4d0c1dd876d13b92aae41e897f0bf65e644eec2e10f4620d24d5c5a9107a26aa2f6ccb9039632ec5c78a230bda322c5558ac50b521fe465f8c3f0b5e2f141bf89cb0b1e31544ee8cae958b2b146ce8e7d1cba2b262c88bc4958b30fc5588ca4957b49d455ccd6308592ac61bf859101961af455c954b0ad6118c498887b11ae2ac255cc37f12a2256c467887b1563181c1b58e3093bb22043c189e88c0f032c35e82888bdb32e451185ed12d22ac40e58c8b04e21fe46528cbf0b222efca37837d0de2046ca9b89dd18d10ec613880ff0ff220cc08d95370c0e47740ee80e5058618c450482e300ae0ec43bb86df0c752776161808313b92ac60e591b90bd92a8e36f86cf005917b665c8aab191632ec2f68c5514462ac427c8aa306fa0e9447d913d097a32fa558ca230b525cc43548a33197d2aae5118aa98b9a072a549c34d03da0b245499222954737fc6fa8a9f8b2212ea54cd7612b692a4eb5594052dae09cc0b080288d5b1bd4356872c94f3256c2bfc37d0afd29a6aa787110d162114ac488350f3a0752532c8af2282253c4bac5b12a9517a62fb9310807f1fac01f85e90fe11ebe37d87ae8bdb0e3c4ba41e18ff617240f084cd099617b2530c6b91465212e425945a94bb1fec22592b30b8a20ac2c54a5b9196251252ac86b128929462c985d3233e50aa525cda308f529163e386850c0656d251fc5b1239e22ba511ca23197928e6494845e946f1af45444a238402288c51b849d19491afe2db838d0c8a16641c088a31cde0e9435f86af11f644f4a0b94450c8e1d143804a37838230341c6859911461ae42548cba92fb1a2c3f447018e0225f449140ff8ffa4762006c00d01fd27f600689fc820b00340824863801a218a009c00d002521be006886e801f00340074923801a248a4a2c00d128928c6006929e8be300342f84925801a2492435c00d10d528a6139842c944708040e48c8a943f1ae4667872d06ca0d848a94a1d84d229e250ac7710efe0982507cfb52491281e42391ae912703d409288911126450449493d91ac908061008cb885b7451c3fa97b505b648324edc38107160e7c47e87f5265a1aec13493eb05b715a416d420193b608045c78cbd1916281c65d83810b2659645df8cbe940f254c65f85c9140e31548dc8e83187e561c6524a0792a632fc3fd8593071640c44c8932d12061aa435c8c3f125e329407595e30baa169c225849b08f613dc64c8547195d25de9688977085a16241bc971492eb0e2c6e742cb84e25574999971d026e0afc4ba81612c3a0b2c2c3921e93ff1d34164834f281e0f5445a847103ce358a4f9c0eb2cc925de216897713cf114cb8a49e581962a224eed61d22c206524edc1bf0401275e1c28a72840308040e5495f801a0e1c1cd85930ba6417c4a78951227a451ca898fc5101a1d14323861b0d62257a18cc381159d080665c8201063246ec65f487985a22a5a18ccb8f197a30340cd8c54840332e41008b8f0b5e21e418c8271197a164c60689d3aee6473218cc3190b2625e462a96e3197525e666f84bb1a0d21e6100897904e2291c4e98c0d2ee6253c43c49d3948e09c46848e5f2ee6253c3a34979971e25e46068c551a9a45044a7849f10f321e46524979971e34246e68d4d2282253c3a3849f1cbd08061008cb891bf0eac46f4201840216bc65e8c3f0d4e32ea18ccd091b9a5b8c73d420184020cf44bc420184020c6246fd0fd27c2) (ReplayFast.packedGroup 6 0x6940c58183036a055420091d12336012c02b86290d9636641af81531b66112c589847b000246d435481eb293e3942365cc83067e31c234ec93b00b915360c481830ec1017601885cb039624dc34e805d0a7e17544a89147199631c498c8cb6877f0cf41d3405d8062172c0e589370d3a06948cd805d2a6e153407286cb034615e41df46cb81ca015c14a837506421eb4966833706760d549c1454d8b96072c02e9537034a00c449b869d233615340d086cb00021254a958320892b07a426884951ac11b2ea9b83f3259a0c822a6c5cb03960174a9b81a5006224dc34e919b03f60efea4d8321864231c20fdc57909a226a202ec5cb0396069401889370d3a466c0c581b51606264c589805d015a054c6d984c10d162bec35483bf0fde0cf4a4f8cca80bb172c0e58937036a2c0c0728b15034615e4589869d1326062c01885c315ea5ad402e97b1008207542a681fb0539017607289a3235a0174345835f2c4a36643658d6880bb03943f387ef290a0d7c0f7805c962b172c0e589371626000434e89930062067c43083b9236a07ac6504b13836a2c0c07281830316170c1f984a52f620b54b1d8aa11602068c4f385790afa01049174b01a3a2012c2204aa18cf61a0c01649938b96072c49b81b5160603940c585c310b25ad42528993034615ec55087410e7e126457d91ad06be02b47d88fff2c49264e2e5885900ae2c4a34ec5cb110e5dbc2d485cb039624dc4c9869d0bf621a61fd87a90a711a762e1869d07fa0fec4f988bb0a6e2c1c2678aa329461ddc01680e504ea21a450449f38f3e1efc58249938b96072c49b8631110e16a40c18189160e2c344c985fb07f6130433d95c09327172c0e58183126e06245838b0d0c62221c2e18af507e61104bd887d30cf62c1249bc1dd0aae21945778183031206d4098832f039a035cb79488d89920efc974469d8a725ec43df87a9160900c62e581cb0b8600c42d380eb2bc613e4225849f10b21b8ca9b897f0d3a134449b858a8d3b14fc49d844b02de4744025805708f6126c35486e10da21754000895112aa162c28f88f5228e21dc2678789005a1a7433487e50cfa196411a8a4d111a352c6a893191a612236bda87311ae11a763f4833d0816461c34e440b8816223234ec5cb0d3a28ccb598db492ff112c2e1897f09a2162c436800092ff170c4bf893b0896474423d84870dc21b4447a853892ff24ec225849b0002162c26784d123a211ec37086d1005a0fecb81865b0a711b8e49d844b0b86060c0da816f23a2126c025847b000246d437085210b165c0c0f584cf0de20b8c8c3905f0b26163c720462993e6216227ac4c905e623d41ec94b8880306240da813106ef07349394155abc6072c0aa86e301d6169c0c191d128ed05568b787f92bc6169c2e184c903ba13d42c5844f089a04c4055804308022812018c1550b2616446558031056b155c15a4155806207742e581cb02aa060c3ed41558b96072c2e181bb006207742d184c90b96072c2e195370222045c0f480ab02aa0ddc5808785092a1e2c502853f23ee3132018d6f90b96072c0188993036a18a44bf4b138e7e0a72581c1890306073458149e78b86126481084530346208e07281308c53060c0c585af0b86172c13896b5160621640a9835f0c521e2c8db8b150de2279c80d88228c532c4c29283f307f61fac3f786290d1d2c5652991b696270bf41bd82d5276217dc2ff97b10fd2156c34742fd8b0e0bf40004b11899e5df429b49938b96072ca9b8031102600c44c9497f9326204e4bf8c8718c2204c6484b03830604c40b780d7034615ec060415384e20ae2018c5cb0396170c3fc85a90c62221c018818303122c1c0728b0d1412015c14e86df0d9e46d42608b110ab6054a018c5cb039600c49684afd95fa294c6a24031910e172c0e585a90b8600c426784d103d20394504856300ae09d414e86df160500c63fc84950b1614d43c2845100612c46588802c96072c0c0164b11aede5ec2587c75300592c360728b0b80962822584c401043e199a583c16f0052035c5044b059546528a581c5cb0f520fecbb785389603125457e4aff84ea0a6a530c4810b15264e53089928ea7133c3a94afd9ac214f429f878b0d552bee07281ef05392be66a28d6095eb172c26047b784e20a540f887b695e30df4bc44aef8992216c6b04aeda88200a235bc0d70d6d27562c789d495d70b3c5204ae98b7e3584a3c853295c35b3c56b87a90e160a2a56bc1d50a9a1a047d149c39cae332c63889c3196d11e62ab84788c371e2c432400fa27a544c8a085d7230a5ed451787450c364aa4007497f9cae36ec6d5897f1b6d2b3e7148e252632378a51cc3810b220e2c81891e911fa15ac51c432198ba32dc64183211995264e4c98c6e80631ea43e4803094c3395c25c49e78e8e321a4eac5911cb1270e32685d293270e045df497fa632467c88f4281867e1d7c14049798e2257ca46fc3f30881231e14a829d0c4e4f32434c0570535204e6448a61191e16bc43a84a5202d1f6e0f481890ec304c4331c1cd13cd0be65e18be317be2f742d784bd2036479a148c78b2ed60b020cbc5af197d052e51181e5029616a443492c10cc6237c0cb88532aaa16a48d383ad05f2492cbaf8ae50fb62c5c1484663944607940a588532aaa28241d682fb0b5221a4a4792c1266e))) (q (ReplayFast.packedGroup 6 0x1b943f6937905391d468d687df0f8e19643a885389537097454cc68d09811d2e3a585d3129e45044578d03097633fa4f9c1bf0015279eb90952a93831704a2d49a387020a6a4c9ce27046525fe0c6818501b524de1c7838919dd24161c48c4a8a9316942a447db8aae13242d0877913a247948b793ca89eb155c3d484f48ec3592c14e473f97ea2fc425d8bc88e573fcc09090148e0b07a406d43778eee1c1206dc37701b600a2276c4ed091a56d2247c37d138d0be613a82988017002c3d2886505f10e8e2d8950885f3002c395873f07460be42e592510ec10be63d285c10b960be429581cb0ff656d424791c885f349443d285c12f6214cc17c80eb09810be60a481cb2b6a0be438d80590982148cb24473f80161cac1d192510b961cfc3b0d5e309811cfe395800b033a0e8c2e581cb0292147492887a50b96518cada82f90e36015c14e829506ea5df429184c08747172c1f981cb0ab61e942e083a28e57002c3d285cb1532072a1d1c18b0d3a22ec29992c90af2068c0da882302ce5ec458082d512fd0be63ed82568103414c19d40318d721cb2005c00b00622e5a005c081056a00c4005808105f20e8ca8546e38b521ea44f985fa87472f9c1d1946e88d72c3499343a38de2221c5c986fb236e2e0217cc031170d02060188b970b9602040e5429b871e253c482895a81030be449b8031172a0e8c17c829b0062002ca8183810dc611ac3d6952b2936062c96688bb0d8a15e404080390d6e1aa40fd829d0a9b015c0d1446b8062002ca8182f907460a6c1c0838f0b5e1b14476846b0a991b8e1c0838f0b5e14fc355803911da1e2c354833d08d61534a95818b2ce60ce403f8375059e1adc14c454d97aa21f45e7446b867e2e0a1d1c5cb039600c417c85af0016540c2e98951228e24dc39542f980622e5ca85829b00160c5c01895030a4a0be43628b952a6a256c43d8951228e0e3c1c0968d2f6a0e8c3aa86a92a2a1d8217cc5250536002c18b8a150062540c2e58bdd17b22f6c1e18547134611ac3c5912105f22164044873f14e22bec0564525869e2a72235c03100160a6c18b8a1517b22f742a3950317a6268c50b878b0de20be429281b50a9a059c4f342f980e2170cb6783172a6e0be456b8ae107f604440f481170a7a11c407296d885eb2e7c98c8b9a853700c42e58b970396156c17a829b00622e1c1c78b950ab6172c371846b10b2125e344849688d70e044c988fd228e46143aa87e708d61faa4c9c3a3067a1fbc3468b7d068a2e0a371c031170e0e3c2d78b950f163f4a14dc031170e002ca81829b13261b8a14dc031170e002ca8185cb0536264e1c785af0f162fb23b0cb8506862df2395cbdd17c24c645e846e38ab65af434e87610e56068a17ac18b15350a6e03885c30ab606d429c86e30a6e02042c386b70346059c14d81cd10b2264c1bd82f50fd5268ea9186ab072a2f4a371c57926d118a61f3844086770b2419d400b89f2172c00581ca8a471b84368802c86ef0ddc01444018b4e112c28f400babc6148c00585cb01d6169c0188b972d7a052420080570c521b8a4bfd63b1541148e00585c32bc603ac3a68161080206ea28cc5930b1e2fca005c4f90b96072c4d1800b0b96578c4e080eb0b4e25fa005c5cb00160fcc00085c31382169c29185190f09292e9f88a4a8017172c0e5849b0002172caf189c1134603ac2d385c30016015c50281fb25c5002e2e589c12a6e002c24f8858801700c424d85cb2bc6270450286c5134608b42e1800101d6169c225858b25aa26ccbb084cf09a21754a3b8a8f12b61b8443d802d1606158c1ba8b7d0082002ca5683bf08162f62581c67d08162e22502c55714092bfeb2e8a879b4611024e0c1b50395268eaf185cb03961d340b081e8808308f411a87e50f9e14e2018c5cb0396170c02080eb006201c43a68401037600c4020874d0b96072c03881e885e31dec8b74155ab6e578c07581f905e22a5cb1d88f50a7214f42ad964a8083172c0e5803100e201040aa80e504ad0a6e0b3808107ee0734999851b03aa0a6a0aac0410b96072c01880710b8605540d1857913465af40f481f71382121c29e4a15a90a2a1a4d1c155034615e42e581cb0082170c29a84872d79264e53782948e6b1efc3e5830282ab172c0e5803100e2059c0f481548d8f1dfc17a963b0dc9146e00196de82ab172c0e585c30376010602085250b96072c34e81b5006201c42ad8155034615ec41181f713ce130450a873527b905562e58031039606d43b0404182aa172c01881cb00e206240da869d0a361d840d1857b10460104138971c808301c40da869d034615ec41181f70af25b3c2e186c713ce01040228a1515ae129454340458e46011457f46c783ee068c2be96cf07f65c741ba83050efe1b1a43fc3992019208e0c48131039a03023b0c1670a991a7606b88228a3716a4b9886cf0dbe23d4b678aa30ef61fe4504816708e2073406092bd2592195c3f64155862e00c202ec5930b2232aa018c5cb0396170c0d2803100ba169c07595e30d3a21fc8cd81550ec2127ca9b85cb10b2112c29f855b0002162c26784d10a364744a3b86e10da200b43c485d512b621ec19083bf1a424b3a3b0c1550b96072c02e85a70b86149429382fd2f39055602e95e301d6169c2e581cb12fe1a7402e95e301d6169c01885cb0396) (q (ReplayFast.packedGroup 6 0x2a235d23d0e6d0f9e14e82950a460dd43a943e1a79e0a721d7c7c90b15001e005800710a2492ca8795550b5218c4a3686e30eda17ec36783af0ab62a848c683f7088211ac29c43af8016001c428950f110e2bd2022c399075d001e0058007094a2a54003800b10ae01141d64227a35a512c9fe822728a25a9a1d7c3af20bd0d8660d8c25185e30b47ff887c808b002c1ae85bf000e215c49e81bf00020d8402282710e260dec3e491a92302046494d92d319ee14f21b0c49f0b7e155c2d18865111a4d8c3e7828d88fe1d0a022c007093e395c005835d127a5aa40008857015a06fc02283610fca08f4146970f292a4fc4bb4428d8b7e068414695050f921d0c23f858a86c343ac1b0970f292a15ec1f0819086c306749d481919f9643548c5904682ab314c2a38c4e8083087c14c86250dc9001e005804114ee16fc005804106b20c5cb67819101d6169caf1874d0896058443896392c7623d401683fb05fa0dec13981cd000e1f5429081550601001e1fd85bf10d2001c03b808309365c0cb1286532ba23ec47ff41918b965dbc00581bf00820c5c72b835908b229242e5819101ca035c0ce962b07ce13041f9865d0f161eb43df87c711ea1b6c220845100ea56543788361147e571c62e465d87e6002c0df8041062e395c22c8a490afa494c41684d11a8a05c435b86f1031a0d8451f8e1518b915f691b807d07fa14e20c8c00b037e01041ac96cf0b960644260857d10e258e4b1d86e511ea2a846b5829c8afb0fcc18b962b034615e4929886d0f5a1f1c92f93272c3506460f6916d053a5aac363960a808b306451f8bfa8083002c0c8804501d6578c0208271075a5d24278c295043e13c2020c0452bc6169c075800b037e064452485bf089624ec116857b093600042c589b3099e07eca3b80570da2148c9b783fb2eba126466e971b11d6010432e457b9a1a52540b740458322011411485cb2edd08a6005975d037e5d241d6827115321ea43cf87c50f9e576c171821f01ca06840ce82d3229e08a2169d67f258d08a657a83f308822bfc58b8296843f0a643198294808b0644005975d0b965dbc0c8800b075a16fc005835d008a13242d1886525d21f1427d84ff156a573a022c00b06ba5aa40c889f314920b4c02280e50af61f3c2be92c7264e01ec03a82291536087a2bec5cb047a000c14687c906f60cbc43684c08af7002c524835d05a65aa454c828d2e4a4c9c41680ac808b002c524819113e60d7416996a9008a068c1168a5f19ba15ec3e7823d00ae07ec4368af48af720b457a42d39cae0b4a022c00b1492172c2bc857b0afa2a743d4879f008a5654686899f05aa35841bd83fd23f10116022923d13121c8a54ec5cb24a6130232eca4d05a72c3460c4191801606441d585a701d606fc52485bf089624ec1698a9d0cba09c48ba871f01fe148a54ec7ad1276112c2df95e30b4e126c5478001030a14842b196c910a919763d6923d250a1e243b0865d0ca6197c17e87ed0a424b3a3b0d2850e46148c17c42d380160644af180eb127608b40df8cdd151e1d8438f827122ea158c16985228ec3002c0c881bf2bc603ac49d822d19ba2a3c1d58a49247a4a149de963b2e361c8c47a8653105a4b547d88263149a306451f8760951f578c075893b045a112c2df85a709362a3c00089b31c4e162ca3b8563099e1b8429191f911ea0a2a3b0c00b149224ec60a822d19ba16fc91e9285277a58ecb8d872311ea1974329882d0c464b543b08fb104c61aa466a8a3318312a663e485bf24a62a74000837a938708840c692ce8ecf16bc60a436186c230520c8c00b032218e472b827113e629243b385b10ba6253cbb989c28ecf002c5248c150b5e1d9a3e4c5872f160dea3b3cc11182630244eb8c0086c316bc82f8a1706c231fc6748a7319d9064631c81908e9700a435b80c08d2b164c2c88dc28c73168c2ab84c90b7e2bbc43292e90f7e0cbc27f84fb2c76067447a86390539188e29e87c90a69087e4368add1ac1064610f87ad00160eac31185cb0b7e064460c874b0ece1f7c34a968f034615e426084270a651d9e3d6876727065dbc31bc7ed0c6e2c3a3b3d2cf26be3ec23a5c7ad07562c4c58d88f7015a297c3b380792702494c35b96d8832316fc005821f0756172c58c8a9903de07c400185cb2ede16fc3d687ed161e1e241fe8191162a1e82126c4cf2f1658ec0164229804201dc03d853911ea1d3cb1d421f80160eac31189f31492172c10f8c19049a08a43a58fb1015a01349a493270ab60fcc102807510da2a6e91e8d448e971f1c581965c849b0eac12687511ace23da126c5bf14fe1f7c3e987c7153a58ec3a98aa10981087e2df800b0756172c10f93a715f6092c126976f2b99087e54d8751043d188e72b89f30016292451f8e570e96305488f84bb12a2339c3118d1296374e0c3ef86592b364b3258cc3ab16261eb410d8b191636029c1f9882d05fa2c5258dc0a109812c6654c8a82962b06140e691dc96271eb494092cf052a2c460c681850d6d2c3e72a87ec961b30ac25d8c2e9607497c580c82d09812bee0f881ef15f61f1c3e488f504c658ecbc5874f065e008443680a695f72b5c131976f0fda2a743c484cf1622494c9014ad78fbe1f4c33e8a9d2c762c3a54ed78b0a6614dc1fe8cf6843f5cdcaf382650bfe17cc2fe821f0f12) (ReplayFast.packedGroup 6 0x21c005800504e2001c4288519172e16bc4f980bf8ba601164a789512ee6451c0744005800a02fc0228077894a182c2df85570992168c0ee849f01720bcc27d84ff077a49841f2862b051a13da022c04500162a54002404593e60014005856f017e0eb4005835d017e5d74003851900ee37ec5cb8b81073204742e88951228e03a4a5780ef2d52011208ec005000e129436240e985ea2e8a05fc00b10ae001203bc00b05d60012020c243210100160058041075a002c0028077044e16fc9c1804125fe0c9c192853d2c7606fc2c389932616476c6a2405380a6015c50440778016001c02080772a1e01fc524872280ef03a42df8041001600140c684c90aae02fc2aa9253023a01dc54889f90f8a2a6a08ec3f30aae5d7408e8235062e077457f418d801601041d680070a32002c5248359172e16bc2e9873f12a2451c5ca9319170504762ad83f306b219ec543823c81d3001c0028b7c80830104068c00b10a2155c26495330b46219431c80b909e901f637d866e8083002c03e855b07e6001c4288519149200140df8dfb01d25bbc02085d3129e44f40688b9681d3001c002800b037e2df41d5807d0ab60fcc2df80e9044e1eb458d92cd05fa23dc4d9818c81d3001c002800b1492214428c8b7d075601f42ad83f31f625bf43e3882d02e226cc0208815172d01f6003800500162924428851901d21b142e58001015a0eac0df811d00fa07bc7d8905326122a3c26041ef8f8e1f7c2be88690c4e1a3a08ec3ab0002292408e822727061eb458d88f7031a1e849808337247a0f341ba958b098106369c18227031a566c32f9020823b16fc7d8846b0f8e1f7cb72862d0d1e0fec5f240e9975a2e9c25d8bb081a320540b88a58817f172c00094fb098102e63ff8b22800b002c002974880ff2f9c925950280832e845cc84bb17490016020849b000901060208005001602fc000835101723434068807f043a5bdc56e88790a4503463d69281069653ec2b195e281731eb40da967306721e841ba82cf00fe0874bc780b8817f02fc020800b037e338205fc00b0002010405f807f235a1d445418ab703de1cdc06885770b862232068c99f0c4502fe00583ab04b6098c0f881ed0f8e06fc2df8ad68083001424d80050016010405f821b01a2029c02595e281a30d4410e87ad10e203a40f782650fa60f9a05fc087008246b40028dd50cbe03ac3b040879492002a020c005001601041a880870f5a0f82043c25b04c607bc3e3897f067101d65fb8ba3288e2fe2020c5bf08fe0004002804100ea01340f6808707f65c0c32d8a710a7a53ec2bc84d101d626a2043c00b000a11fc0208075009a292422580eb014e1d84a3340758b7e097403a87d30f8e03ac1f340418b7e098c020807587f6194cb81404184c6096c0f887c703da07bc2df824d0fbe14dc299808501b6060c56b4005801627cc129835100825254043800500fe2b740018d9f162a20b2002c3f30b7e3434a4a970500ea487491b811d15ba45b405f8003000a5eac583855b0f5a18da043c9f30082094c0038001010e087403f91db2dee48dc10f80ff065a0f3455193072a0637ec2e9894f228203bc0038b9724922dea043c0410016094c1a8808701a24b3a043c00113e60104a4a80ef0016094c1a8800704c61f1c19c8171010e02fcbd58be72afe2dea020c00b04a60d4417c8af5014202743a9804104960a541ba8379162a1eb419b404186a202743a980a1065e15ec0f883f300821eec19a9281059e2bb2020c5bf065e0b540168275008115ee12e829d118e19fc55143e1a5020ce44759202865f1eccbc342f98016094c57a868d06a2156c32e42d585aa1ecc0168aa305f10b56bc392811531094e4f982531a1a0cbc03f91db2dee48dc56e91b122da17fc16a8a9684a711fc2e5857b065e46b48e2824b04a648ccb9b85f307c216fc8109595260210f42c4885487c301e40538049009628241f0443f8f52199a197c57b15ea11fc04e80a1087a10fc12e81f103da1cdc929886d065e58ec47a4b0da032552414b457b95ea002c58687510ab615ec5414b0d88fe5c1457a472397262e5c25d8b8089e3578c07584f085a709c4b3f827105a61c8a011c7f928da16a4011435786ae0eb2581d027205a40ac30983ea832306448754afb95023fd2011c02315452b768fc923705292ade1ab955e956b3ef40909004953b40ac7e081212011264e11391f12e35124e2df84931325177611085dd06f5073e90c8221039d177616882230bb915363fc85a126c5116e3fd845a831b2c440c6854d1629296629c8af90f161bc452c4a9b887e4d2453f4a9995460a62411d2d10306042c22988228c4f189cb0c4a5f8b825a2a4d9c1b500fb52544cf96c900fa488cb7b923727e526266158c19097a30ba475c1ef2d991d3e4cf87c90e9d02e629180b88e9f1d3c29e488d8b7e04748fc80bf075d13f626484fd00ee029a27ec04f009613f203bc07700f64fb2438c97f10e1197632e8a82902b2ba440a8e1490e30ce419b82cf0436036a3cfc5e70f9214ca3a9c6b7033a061455b40b9839a02e23a1c25f11d646c239bc4d1039a1f2211bd075213e08dc870467b8f9e19ea314d6b724be18a233dc6830cf609349294723a6920a52363d041207e22e4821465d84c615ee2df83f3093611049d384c927da08bc929447f8756)))) (q (q (ReplayFast.packedGroup 6 0x3714ac38d7a81372ecc5e3821b1799021e2e18229002e06f404d4017837a0014117824d002e021c818895311fa311c65688cf1439021e4a98b96802f170c114824d045e0e2c0de8005004e005c04395190dda2642126c1bd000a08bc013805d172a31146558087178a2ac46659689198d092e99689910d7230ea120c4a7193908be1178c4c847b2944a1586c30ad64f4211acc871922294461b422f804e06f4002822f2a5603bc6438c91170e1cf461b422f810e2e1a04dc0871701009e013822f046a170c0de800518ba2e04043818b2a56044408b823d2dd20812013c7f90b9606f4002809b031654ac29287ad004e16a415a86311602213406985f307f619e4434804915ca418c7e590d521be43d484090c900c6090493f40bb8816328204dc1bd000a08d42e58017010e092c2d780bb155e2f9c04d424b837a021c1178b9681370e2c04d422f837a170c1174235846a313211ec5a90ff2132405580b90f0a20842894235846a289c6438c93186e16442d785d312aa22540de8b87010e032c4f34235944e002c6438c930b2212ec2568c8e845f2d8c00b822983165d84b45421b8b5e2942108c6c31321081e62d8c5318920a046254205978a30c20f8c38b1c6107be5f08a51176d06861bf89a682335ce4271411387060a22043c08724a2046400b8005186e324c3fb887f0342321c6398c4d0b22032c134968728da31843548112834302fc61b411d92a6311a08cc08724a236cc002811924a204742c8812b178a063625c9687186504ae2c88c4706fe032c71891e911fa15ac49480e108c504769288cad18762f142c78aaf194504660439251000a04642c8811d12a62f14622411da4a20474ac38cca823b49440028c46810f001400b85cb0176021a089c2c7070615ca05dc7f90b7e1304a3695550b520fcc04a877b0eda17e430f86250d3e389c3a7837a810f172c00280170226518c83080bb010e285c260887f29c21bc41f9855b0f164b2429c899f2b29046665689531955044e2e58005002e518c6d985bf1e7a13041f9855b2f62044ca3695550b5202543bd861f0bf2162c34f87c882271bac87c81130b2204645589587178a3a1208cc59102322efca3783811b4a1bec6bc41199b4e1ae46d44113822638c447d88fd227a451c08c8bc517de186c72b41199cce019473441139b2e36543398d74817f321c626944f192102ee6c38e0b1c0e513c6d7409ba3d20dfc5bf4089ad9e1dfc01640879c7636f46c7944f1c55008e01194f280ff0e8c6788e6480a711c450440278b5216fc011812b03d228247138451004d01260298206804701245854017804612942e581cb0046005c03f811702220fcc2df899f00e211c431180bf105a095c2bc87bf00a2068a03fc0230b9601fc1f9855b0b7e188c416927515f215e43df8859294a206a03fc017062e008c2ad83f32d9e16fc002807f0ef6528c04386310c4a1ba455081fd14f65ac4220407f8312005c2e583170046156c1f984052d9e001428388590dd6395c3d28a11096a266430185790c221a0cb0b833d06b64f1c22083c126a64fd45818b7d00fe067455a83eb153901fe0d180c300fe026c04483a6813735246a8944f1a51022647e8903125224bc2e9856b08be308a03fcd1f1a2e346c51c8d228047172c0e5801700fe026c08b8af50112008c05680a72a22093c125804b060e1f544cf8538813701fc00b85bf15ea026c311873b1a89026e04480ad0b7e062401180a707720134127822f238a0c1c24c87d5259101fe00b91ad07fa2bd4011c089015a1a2c1ad8044802f008c2df80050b96072c03f884d0982005c4cf8623105a1f243df95b90d3e528a00bc84d0982156c15a883d0b7e005c57c882d247a026c3df94a2802f1fe40c181890f3e02ec00b827b0d4a1a8caca40bb805205bc05d8a08810f16a441e884d0ff216fc3e587d710aa4edca51407f8b96072c011800500fe156c25288590f4a007427685bf0ab65ec420281cb0a0e49443d284b51332007430186eb10ca26e438d81890c221a0c04386370fda29fcb9b86352b822c0c28286c7022604648c890d721c2427c40290e88233426c867867721a5044e84c90bf117242ea043c68306be1f5c043843304aa18ea043c7432462110203fc5cb0396008c2df800515ea49443a08087133e045c5028623017e01fc8d885fd2b721f22043c02315ea1d0439d92510002172c0e585bf000a12646a2845308a2021c311827b0306062400d807f236217fc5b540bf8f961f8c29c40878f961f8c964402387e6172c0e58485096a1304426802280ff01140568fb106c1011612e935904c5006e305801a8047172c0e581a5000a216c01188132335008e72b83211b0a2efa002c00b000a021c01183ad04e25d2427840238046002c003856f2a06021c005800504e25ad42b78007138237ec54a806f017e2e5a011c00b010e5d740058005010e047408d8119022616fc1d6827106b25d243e4818d00464604aed929b25a617cc2fe853d0dca33dc52040238016001c03f8005010e0eb41ac91af1bf609c438f87190046006c5cb8229008a08420c6c27122ea265414b80e50342124cadd8204823b021c00285bf00160eb413891a924321c7c1ac97490f924eb4969853d0fa214d2074c2710bb9021e0058857010d03463e4845a810f0344005800508b2) (q (ReplayFast.packedGroup 6 0x307c25382a91909139661b8c17015e30ca265c95b10f60e6c6218e31191d033e4ba894f227a51143789141249203bc8d4800a817702e42d885910b96071400285d3017625444aa8cc9172e311c494889510ee139205dc0b9038a16c42c885cb0ba6132c4a740b99c6a16c42c884ad152a215cbae97570a262abc1d685a928da034c3188ae50da619e43d480b90ba602b44a780cf07f602ea289c0050b62144c00285b10b22002c29a85d314a2253c6378c810706572229acc45186630d43a383852b92253a289cccb14a2311a282c70d2c2513ee04a87770eda13bc9de89dc89eb29240e544ed871e38c2272c0cb0d7a133e23181250e5a110c07786f12b29132e1a584c0835b0854a2e833502e206b4445449381be45d422f86e488ff5b3c02982e3154611ae11282c088bf09c406f821e88b709c411d443fa842282208cc0df22ea28243548157023110ee4c794dc826b034c3868223026910ce13880df22ea087c07f81d5026e58f2051c355042a028cb8240cd8d7a091c006c0cd00190fde00180e887d754bc28d823a87cf0d3c9b543e5871238c21f0c83f13810f3667a88a6877b043430743618b82212a1aec27128c1082e1c8820b1ba50bd6713802881730fdc3148538801702e462882f50172002c1ae858d0b1e01745c58ca30c1a06fc2648cad1812010c1b0853f15d10d866a681b7a28206da1aec0b905ea2e2c0058a3f037e302205cc0b906ba0d841de80cb047a316a1e2c6f108c6110caca423d8b2208f21dec36106ba0bd405c800b077a2f2a1b0c35d05ea0014618435d801602e417a836106ba0f121e3c1bf18250d762c88a3f037e0d721e2c361000a164451f81bf17f90d861b08b95077b29442d883b9837e2dea1b0c00516fd0d76a278c1286970fcc16a432f982650ac5fe432dad2200a2192c65f2b350c86621942b198d0bf639882278d721af4622412f90a629da05cc00b017204bc25680051166527406986d300921c2c17e867907f610fcbaf822685fb034c3d48679154a2c2456f40cf8b7e0b54aa883fb099e033a17ccca10a8e32da07cc5cb2af502e609782f515e9010e3fc97ab08a6168405c83fb07fa010c07c42f5838a002a150cca1078632da097c4a50ab60fcc2df97b10016214492587f90542129c00288b30b5251b4aaa809501ee187c312858b292a04bc0fd42d5a27a45042df90cb26ca0b54a8942ef8ba6253c8a085bf2196571c9b282d58b0a27d2167ca3f18210a860df800a851b0a1c08284608037168c14097ab01720624229801a839b07343a542818aae2bba102c5ad0409093641e8906838709340e1416d8bfa05b213dc541117909563fe84ca84a70e3449b4007823e001a127d67b05dd093641e879c845f00140a54229908a17ba10dc271278908462df8854840f0cfc15042058b1e13920f7c38d12d5057611985e081ef034c2fc40178b1e1daa009c593070223b2007d42b186d002e00b85070026002c0ae80f70d2a003a0c6c6b92f69003e62d8c5d17fe0e3c2d7946f19e2174c4a7895112b645048a3887b035e01a400740f782ba002c009818d071a16c46288c5d0b22174c678946f19e6253c4ad80ef0de21e2c8a0887b035e05c407b84b9189103de2d496cf2e6238c407b8c30831b002c00b8bfe82bb002c62640f98156144a07bc28b1545009e1e383c514a9002e0098017004e002c2c8858f00ba00f615a8ca280170e2c01e85b119e228fc48b85d301de253c4ad914110f606bc0f881710016332c5ca8c450976331c25c84a718de0c5c50a8ae0801700f42d885d312b621ec0f8800b110e0634623400b871616c42e9894f228206bc0b8895b10f607c407b800b02ba03e4656415d8b7e0e2c2d885d3129e45040d7817119e203bc25d8afd09720fec63696cf0ef62c1207cc5d312b621ec0f880f712a224cc49489c70b521b8c06f82b506fa20b45048cb718e232840ab83c30a8e5cc427186a92e7100f601e8c1481ef310c25d8c46810f32dc25383c3194100f62d784bb0ba630444ad887b03e200f45fe40278026005c6438c93180a164425d8a3f191e12b45c340138026021c01380f7071a16c434a85d3129e45040d7817112b621ec4a8914718a2316c1c0880b145e55f43aa833d18b21e944e488450bde47c441787e9040e1c0c34096cf005903de0138087002603dc48b8caa81ef009c0098087071a16c42c885d3129e45040d7817101ee245c6408769091e31ba07bc38d0b6216442e9894f228206bc0b889c90f4a256c43d891703e231140b8882d15e231bc65a8c9f142a0f0c1d3831321a500f6256800a804f00f441e802729fe1c542fc4087802e302400b8bff0026005c5139251010d026e1c58210810f0e2c6098c1100ff1ae44c8403d8e1e1e6441f85c1010e20ba009cc4d144e418400b8013000a2e742d88a3f03de2f6a009ca2720c2005c0099689180a0e5c2d885d3129e25448a09147035e05c43b489c9159e324464789d718c1004e513906101360e5c2d8807f0ba603e407b894f228206bc643803d095a004a01ec5b10469004e83081710b62174c4a889331252282c6488c73191e05cc35c89d718c2037cad88c890f4a20b46429017078617b422e857109c600f40ae889d0025026e00b8c04810f1ed421d4027907a016a00bc027045e06f400280170d2a316c043809b040a) (ReplayFast.packedGroup 6 0x26844d282672ee509be5c396e3189a0c244d2976704dd0c265c396e30ede3132137c1db18c1051627284cb08fe329c5c5969911f644f40a28c7727ae052c0be969911f644f41c085bb071e1fdc0cc85b7228a0d24124944505aa03c434c885b0ab2328caa8859709864cb41378920828b05140bec1c1181105161848b8b2d3223ec89e9141070228640cc85b7228a0d249b29513288a03bc07980f118a205c43c586470de21bcc8bc8221028a328c2a98ca50a1a15740be8c3b0dd61aec871417d906605f20a2c5972bde1d6c0a2417d83ba02ac9fb8028828b5a6447d87f72bde1d144a288a111962484287814502f9139627281c719191396265847f038e329a265cca91982071c5c984cb099f070460844cb998e323c51a83490d7d11fe35c8599071e228a235ccbd08c7332cb738c8088bf5b9c6458cbb0b320e04b1a818c87db33046618961191909d68fa87352b6900f6422803c81030d3c164808126aa09d4b1c877107d900f616487a72c4e44fc1a795070e061c2448a8561007911460e2814a887f1deca8d834f05921b4c364973d026625f2186c2190619035e13880d6866b0d3c164940f299e0c04b1d96390a3604cc19a43258ff61e9c549876923a60c94ada43e5951628221f0c37f0ec90f7e73195b084e71b6493a4081a6aa0d3c040960a83f321143888a692c4e59020fbc1672db90766164816b2b6236441a6878682db210ca3685a9103218bc0b680d2814b1fecb0e827110be4fec08180a5297e1982040c1ed0ff6488c13982c92c7607e40fb81d9085a56d4040927480870b2452082732c76010a1ebc44326810f2e426894c866b28a49b5429b8186115c21f429185920d346dc842d2a7d086e1aa8215157618649e2883b2da5045e0a986190435035e06b80ff0daa075409b96c081d30d3c164936b2dae061c0c0842d03d2198a06bc27122ea265406b80e906f60aec08a89ec822307742d18977036a045c08881e901564fda095c77b15c504664a78951227a451c9eb8bb528562f5a05ccc7f097a2f02050c21505222bda021c34f0ef658e4a678133085a4daa01ec7ef066e0cd434586792b35002e08c80a10256321c65685af071e0f2c005800518760dfc1d288fb120644f44978bef0f1647a42ea858f0a7e16fc65184c9008614ca005c0a1195a0f2c005858f0079002e05083cb0256321c005810d01720dfc1be8c3b18ca037c22f88330b5211fcb9840b9801602840958c8707ae31dc14d8c0901722f1461d429b814204ac64385af05350f5e00580a10256321c21a876518110a6e14d85d287970284655812b12a6321a1e2cc950146308a1b0c38f0712384a11ec593265907f61c7838d19f506163d6834f06660b24b6783e713864a540168185066236340fe8029060209dc28d4053ad9e014c01682e308d506261bf837d1afd04ae09580a10b9632a45248cad0b5e07140028c3b0d4e32ac428924b037e5554a368ca318121ddc3b680950c3e163c1cd86e907461a6c1e5418390a25072095c85700162a541b0872501420a7c0e281bf000a5d5c50c8cad18ca302461d8c230b5e077c4af908115aa32aa05dc58f29c102e608496bd0312060ca958271014a208c8df956a81430f5c05c800b0b9602ec92880a08177002c05c843507ae069405d812b047a0f146648ab123350f1605c800b037e04ac1eb8435017608f4065811b0b22172c5e28747191e31cc4a889290d7a0f1450b423d8b222e5c2d785d312b621ec0df83df170d04ae05d80b9001654dc0c4843502360f5c00285910b96310c61a8c47072a285c3a386f112b6565443d8453021606fc61b864515e20e9c6228c33067a1dec02880528177002c05c843502360f5c0028591094a02ec1f080cb047a06fc1f28bc51996320c1c4812a87cb032c11e8c93190a32443a38955112a29d40698505183d0f862c88b97037e2f145c340bb8e2610d408d8005186a311c3a3895b10f606fc61b8af12a4e30cc60b835b01750f7e1f28b8487af06f405c423587121912050c5c32a6e265c9598721023656540c181890a62149c29684c108a2114c014860101420f7ca3240a187ae02843438440819f170c08d83fb093102ee15f948d06ea36e408540b9817202ec60285910016033c0028b7b17fa561c5e28ab1182630541f08c10819f033c08cd45f0015033e05c800b0176033c6028c15071e16bc2c885d312a2256c494893310f6129c7188c0717fa1f6c605854707860462067cc151826254c60240bb949202e460a85af038a00145bd8bfd017602e40028bfd18221af45bd80cb0b5e16442e585d312a22554494889510ee133a05dc0cb0b222944609885328da174c35489511252118c23084430a9a302c1e184a5180d02e605d85cb0396292405c40bb817202ec06781c5144e16442d885d312b621ec4a89147046a0c844ae818d1889033e06780b888f3294461640cfa82a002a05dc00b12f202e62e580bb039602ec05c85b10b22002c0678c931992552c678895112b603bc8a3887b031a25746658c470c1e09c46418af118e2037c8b69527185d033e05c8975129e44f4a89878b22824924077936502e2256c43d895510ee0e6c08f80bb0b62002c14f80cf0996139428986bd1c62282c639817308f2129c6448c85001a17b2289cc37186a4aa41d344e595ee0f9c27286bd1c62))) (q (ReplayFast.packedGroup 6 0x5004a3681c31812328c3bb876d0d52025465681fd0dd2137c2db86910d3625748a288fb120203bc07880f3227a21dc0f188270bbe31dc3c587311f4e0b12046c12908321cc2011c1c70045015616e82868047213ca3686a90b5651cc0e08023188e30545cb895d019623f4494810508c1008e427946d28021ddc374869b0d2202543b684df0c3e1aa4a398631038214a42cd87f9071e01545bf8bfd186630f42db837d0b76128c8a283a50b1630e407788fd1a8a0f0c494802308c204847ef4055871e0dfc71888fb11fa2404467892910ee01545bd8c0b0196128c23083c3180d015689e95130f16450492480ef109e0a7c3fc84a30bbe1cc433487ef1f4e00345c28c7918ea032cb28400da27a544ca22864722824d9492480690f1e05cc12481d104d60a34065800c808b0094022808d00aa323c6158c59071614a4636834506fa0e7c47d9141038e07044d58b9318223534664408d808a00942cd87f900aa32a46478c59071614a4427837728021de463691a70bf632cc1be86a90d9e19f42ca81c703822e4c60889ab199235344539141125223ec1cf833d067e16ec2518c7f193a04cc10e83c30fde0ce422e855908861d2202ac045004a213c0468c51038e07045c58c0913565b8c6564045804a166c3fc85ab04e212ac02280551952323c6648c2b17260e3c294884f06ee5004bcc877918da32cc1a2837d073e23ec8a081c10c62304492480ef09460b8c64e80ad01220f0c0d58fcc80ab011401285ab0b3614a442791a7011a1aa46438cad184631941c780af120221dc25182a9192901162558271004a166c0c88ca928021de402a82710572166c42785fb0cfa0864a0087791966469cbcc80c509460b8c64e817d031e0f0c149804515ca054a0c8c0250b56166c0e08529109e02342fd8c87195a302463282192f0a0df463b833f12f50156b8f8055043d031636f82bc811b023401284a30189054e0c88271141235bc3db867d26de0512062c59b0382469c3548153018906ae7d3835e82a751c4318859b0bf61c7c2dd827128e214a40e388170ff2177c0a9819d0ac635bc0a682190b1612041604153a8e2054a0c8c71f0cca121c160417d8e3e19f410c818f13c503160bb81c70382166c2ef85d921d6031431890d505420f0c2098c530f5e302a062d1a70d9e11cc0ee80c524c243520bbcc85189e328460385b72a3d054e86a90eb208e064426d8023192e101c86f414784e22baa0a2ce8102ca25b2082c4a3054103168758415080e104c7e590df21ea13f41ff9164811b26ac012c025011a33046538cc30d72041406286eb188250ac4d688d3038a0eac5c88123019631ac80582872182067416e9044818b02346618ca7198200940628b91024631acbb389a5028a33140df8c0f2dc61dbc62b4145804a21240824143894e326a082c08d01ba2e44062c1c5004902360e48025820a02346618739192212ac0a18c81140e316c5ca80f50712031447d914122d606ac0128cbc818b316c4238b95094603d40d284e915e20d9463780c50186049471b8890818b327c2ce8cab034656c44308cb5078640dc67085df090e07aa046c105011a03146608ca707da26c443d903118ae564411a8c7c81930e2c46040c5820a02342558739018a2e2c0be838118ee0e241d288fb228245ac6528a0718a203d406440c5818a2e4c0a2873918fd051626783890702281c62c903101ea259c47d85b5228232ec064c1ab004b15643d2802502e222c2062c0c50e72070411a8c02818b0e34322408d820a32340e38c870e72252c6398c8f170e1ae42cc8a07189a03d44498a1f01861bc437a86f92326055c046914122d6322c012c7a50049023606280c901860e4c35c8599141622444c089a5024e1cc4abe9767100e023430a836318c256c46448757128a21ac26381730356051c4544105820a33146498cad1992332c322838d03823052082c4cb028a32ac6488cc3038e04140a18b95071e16dcb718c5b02a6311411380cb1c62460c50788fb11fa240437880ef228244f4467889510ee4d94a89828702520bf40b8878b04865c2c6164153972a5b8c62d838f2f0a09c4616899b015e076c6374105992204140a1c1c1182504165ca8cab19020e3c2db96e70296050c6228227019625748c18a0f11f623f437b86f301e603c48a0913d119e24a49b29513050e11840b9878f0209050e2dd96e318b632ac640883302ee450489e82d526ca544c1f983fd02e21e2c18d8c9f0aa632d4561855907865544268802902a6178c0a1417784e2224447d89812a4e2bc41d38c2d18de0cf40f6916d2ab6030c35481290e62022c334955e828b132c2728145191a09bc4a58c73190e2e1c22f8177186e032c1c3942b156645244d289ad05aa22541f98129082e32120bbcc8718e6117c5c396e3189a16dc1ca86b90b3220cc1848927134a5d9c4038c6108fe26f44569365249205c40b9817701de03c435c91830de21bdc379859d141615641408af919120ff43ab802708e25784230447f8b721674a8994450f161bc44328c890946000464283c308c2117406184432326389c0b384710466519a184c5b918e6321c8a0913d05aa4d94924951307e60ff40b8831b01de1e2c64285530ab23224561955129020f0c26881cd02a64b4caa390ac84df321c4a58b872dc631341378c372856) (q (ReplayFast.packedGroup 6 0x11c2b7835d1722048c6358c0f2c9e331442b975d2e920eb463e833d05a60b1c1588cb9185231ac6618271194e1c4c03784a52bb632c464d8b0d0bfe17cc3af83c301221e247ee4047804606fc6538047198616643fa8c57004600340128c0f03320e5c0298b91024603d4635838505d633146a688a7115622a48a3889511ce215cbae8c7d058e226c133806100ee32c43af880f0d520a64061812480c331f46078397197237443ca81b305460c8a029c4ad0019011e011800d0ade00960068053001a008c0128ca7008e06fc6208cc30d860e0c60784ad1722032c42b975d2eae31f461481df050e2334468914111c645ac65c806f19620d043af9782808f008c0068853075a0b5c6208ca70e4a492cbab893d18522b5463e81df038a034c2d4949d2d0a18c45c8867915ca1aa43e280cb20ee41d4a14907f015241c2012c025181e06fc01140259882315c0118ca7001a01841cb819904d20e0c0128cc30fea023463e82c7008e2322046c02519865ab40e28cc517223534b418a1c804b0e0c134802518fa0b1c0b68cc5139a3792030cc6b02463792023c8d3143a3792012c38310a609a4474973f198a30a40ef946d038a1aa45c887a30509008e653800d191a00940238c7d0046093c0fc8cc3198a0184b5a8c0e80c30e042cc827d145a58d4bda968d0d521abc0308c6b024645d406f8b9080c30e0414f833f15e225ec47d82092282092418f9249016a1e4c43389fc8047011c63e8025191a329c0068c410046014c0308cc3285645745784061867e06f45c880cb2a7623f446780d3293a1aa4123830d185101561bf8fa0808f00946468ca7001a011cb5a8c4100aa31ac09181bd1721015610d8c2906fe5094662838f068a077c1cf88fd037a233c5c880cb2e76091c0708cc2808f00340129425198a32346078047049e09c466181db070231acbc29773185223ec1a294a6808f303c6468ca7188201540238cc280ab0e342cc88c0808f00940068135039500966468ca7001a315c0128cc300aa011c62b8c7d2cb2331402983810b320cfc1638af10dce23ec3af913d06e232c49eb878b10ca32e2023c599191a5ae466280471882018463583350eaa57ba030cc8d2d7233140238c410b3257bc3af8111196101566468c5700aa0184029cc6b0246014a030cc7d181e0184662954315e25b9c98c88fb197232c42ab883080c31fd463e8c0f040e49446e8405f87160cfc16383cf034101566078c8d18ae5ab4662834900a712b45c840478b320322012cc8d194e0034011805318fa011c012837f067e0b1c0d088fd293a5a1446788e10ad9014e6468887109a0e2c21f8c4118d60dfc13480d3293a2abc0de85ff0be619e43d586a919622e44065956d11aa233c13088f911fa59441cf8c9b068a0fd410e8c28808f221c6204025ad0e31aa011ce33001b0094011800d10a20c72022c271028e03fc11182210d6e2a8c8ba400d8046329c6608025191a00345c881cb02460374635837d0b9a33141c783a511fa24044678929112a21dc0228c41008e315c08d82712a6e0ec45208171029e31f49d88a7d29460824354958d0585011e1be85cd198a0e3c1d2890110ee23f447088fb11b244f451686fb139658b435688250e5a1cbc65c878b0d521ad432082b529460ecc65887550fae22ec0238c7d067e0b1c546878f10120b9c13685f102b6056435b805f10dd011ea95818b0559011635e80cb0e5a1cc41238461050e0b9409281290dee011c20b80610bb500360118cc1004a00340de8c8d181e26ac66285a906ee037c28a804518ae20cc138810d077a116c8ba8c7d00ae1b3cb738cb90b7e1b8c15a80530ac631ac0fd923b067e14dc02a8ae5219101562df87f91c4e11f431140458b6e0ddc1c68a3b288e1bec4e5833d137638541b2837d11b605c41558c6b04120c3cb988c7d0d9e04cc19c400d837a00940118cc1194e32346208045181e51b404a80f70d2216a4a0e8c6b06fe1af400c8cc505b2257462b88fb11fa240408688cf125221dc006404586fe20f4662838f037a0e9460788fb11fa24042db9141227a233c4948877139620a40d886f301de00360a18c57227a16dc35e8731001a19ac63e80a11851008e0e48025008a008c64780550e7231fc2948c6d10820704a368c11012a140c4c58cba80ab008c6478cc90a5231b44278c431952166c3fc9473280251b465987550eda1aa404a861f00aa071c5c940558b2a0e3c1bf80cb0b76128c2c58c9d09860f0c230892b126224d443d88d709ce01541cf40238046023461b85ab189a09a464981c1180a50ec0e38b86811b008c0468c3b18a214a463280af195a1ce463b833f034223ec8a0873918ee213c0e0946d18120254281916b194902be134837f13961bec0f885b70b6623ec6048ca511b22a34478972b18ed0236011808d186207045fe81c716fe16acb718c46811b213c011859b0ff20704a39940128da18c43bb876d012a1ba430f869b011a16f4281858b09a6053450481c72bc902360e384a30d7a05dc35e808d21f6435437d83c318a5023662e89e5172d008e0118c3709562e1c64380cb0d7a166c3fc85bb109e51cca0084a328da32243aa876d190a02542ca83c30c3e11842c5892b126224a426189351132260c04684e08047008c2558b8b187614a40c48c651432213c3fc81c128e6) (ReplayFast.packedGroup 6 0x2c405e81e10f0243cc0b589ef099a1404462974b0f9a2afc64240bd8b92112c3fd85a70b161d34ad4837b01fa49d412b80bd02c209d207ec151003e181426940b18ff620740d28507001606a425a8071093653ec3d2874d0896169c4cc87150e3607a480b88c504ae1484044810b2052427c87490e701620364035864f0e8a1e5cb1280fd111e267213ec0ef0215081e68d8d4f0d4e354205fc1bd017d03a661b8399040e323a05fc007037e02fc64985a92e625a1c3548a33191d02fe0df8c91192601b464783991922164c5c381d31446127c05f8c3729c21e2c3ca80e918e509be35d8a3284db1624aec426b80ca31fa130d3d718e5093661b8065191d090e24d8ca0846b126c64e421d89361b12105c541196d081e2d786fb0d7a460a100cc530a8231520fec5470ba906a6a958a5f03521ee40c5833b069a414a0fdc5af2a3e310a003c1bd000d074e24f800a831b1e54a70408180ca45740f840538b5a288a021c8730319001e003808100a631240e9822f05e2010c2d68c511896552c4a7913d27ae173462e41d397020e742e58c3115520dfc5588c5d18a20e3c5df8e310b1e23ec2258c53227a1534a66806117dd014e029808113560204029800703a631c425d8a330b1e1aa48f28c6683a708bc2d680050e4a1dec178804303a632b464185c70b22552c4e3894f12b616a41b48367227a21ec1d39527067a262447f93ef196e56a42a084c507ad074e25d8a330b1a1aa4b9840538102001c1ce85cb1552074c0298c7083a70e743bd81d303f616b40f241fb947a0e2c5198c4706fe2a248f480c30b1e56c465b41d38ef6002c2e18a270b4a2b0423486a91466311c0f881cd920624bc24d82f90ba9020600381cd18b631244a98c5d03a630c41178081120a47aa0e9c39d12a631742c9932d0d4e0edc1c485ad067a312c0d481e4839b0e2c0e68c6f0b264cb48f5822f186507361c581cd045e00142d691eb0b8e074c02e84bb138e174c665836906ce256c040887b074e0cf401181ed03c632d4ae584c52682110c0fd82cd2b52067cb15830704b2180c79841fb83da0bfc9f781570eaa08120f1c78102d619c20e9c38b23d6171c2d6844b03a612ec2e98ccb12b6020443d85a72bc656dc1d38157196a56a419e80232c5208120e9c58f2b6e32d20e6c38b0b960734005805d040216b48f580f9138d07361c581cd03a6172c0f182010b5a47ac622837f03e247a4481858f125e32d42ea816b0f020784b5741e3871607340e987fb03c6311481894fb120630f449785d503d7151c24d8c3883c707c447e8903228e24bc03285d509360c5c64f85471969074e665823d188d07362d78673139603e61bf8c4480a716bc25d95411396163c354837f23ca3602003c00700a631b462c8cc707160e7407c8ca9001616440f285ad0b9a47a4664837f19e6310c3ca804318fd03e61c5877b073a16941788ac11c3a310c3548cc903e22a242d788fb1206030c89e892f0b8e068cad8874d1052058465986f103d209ec394970303ca0fcc07c405380a65a1c624838b073a1b5c0058c6503ca16442d691e906fe221c61940538b9631bc62d838b2cb2332c3fb85af00a60d3c16485250402533465a95cb0b1e1314a9191f30f160d9c1bf91d5066e4d0462281810106110cb6b81e90399014e24f800b00ba014c67941d18b4a5072003c0071002172c0e98c6d18b214941c581d083a75ae40e9895318b9074e1c596b90702164c0e98bbf18e1074e40085cb0a4a07468f58200800f07440038c5918fe0e448f58c59206223ec4a98cc911b220042e58201045e002cb6784b528c6310c3788603041630ac3a6849b06b62914462957883a359640e883810b262efc64141d1acb2164c0e88c5d0b5e174c1c483810ac907461c481d3067a0d0c0e881fb144a00bc3aa853f03c607aa0fdc22f0f2a41a20f5cc1720621a2c47d87ed227a17920f1c33d07120e0440087f50b9607c413488fb227a4f5c5f782010f160c4418587ed0fd623bc3a88f0e83a70e241c08593287a240c497911f03a3074462391eb045d07465cb944f093e32b2003cc5f03a220042e581e30d9631245c1903111f644f49eb81d3000e08020f1c381287a23ec89e81e3045e074a0f1d3d718e1074e2c98c71178a30ca0e8d65918d9053e63e8cc50f2a32e204fc21506aa1e9c3d88af728ba5164aee82e10206041c0a786850052027c13141c9858e0e0c47e81c911c25e0a0e4c7f511f623f4477914704fd05ce9268172838f0e143fa962e838357f447e41b385b623f20d5d1f50f8e56d20c8c05907c5063e8008595288642e41d3845709ae15d20c4c0ef085a49d20bec44910c50096012802c82ef170c2344153869e054a0b9d231286a11ea0b6c6a9051d054e3bd82c9026610ea0a1c8dd248904b62fe871d10690436250800c820b1b742a440498b5250c402440f786ea038616684dc8193213421f40c587020cfc16d94d6816b2044b9e40af804e138a054c83d0151006641e801881532aac2bb8839106e1c5c12640a184e2183c0969175043e03fc55182e12c790256452916a811b07440e988ee80ef1b0ca159583135901be37d82ae80c3312c3ca8c5480a732043ca8cbc808f327c0488c2c804b08541aa81332f0d008e61683431901003601184a90019008e0068025008e5ad40068023004a))))) (q (q (q (ReplayFast.packedGroup 6 0x8065569327032a020c7d84119971604645cb41fb88e20d1a035d0390e5601aa0f9d2b3237a51920ecc375059209ca0dbc2190cfe098a07dc3750db102ce17095b481330454087826504c60acc0f9866080eb02646b6406ba072405489b90b10e0e02cc035864f01f6084a038c0710e9a079c6b1810a802f005c54a8074810f17dc2f987bc80eb001c0158075002e0714043413f8a82328a09cc5ad195a082c4ac8c4681f345ac63f40b199425b9c63a408781620d64459813f010e0b2407c894f04f6533409c4087827e16b404384632282164c8e6413f9822304c0368c14827332cc5c696e3196d03e68a08af32b1e2e5a044c0b91815021e8b588af170901fe3fd85c525c501f60bc8314802f001c71a801680ef31ccb738c92802f01d40158007002e01dc04385cb07be022403e8cc700b632ca03ec38b0a0e01f42a095cb063201fc5c684a1194501f64878cb50b1e04e403e817102f2332c3b48c8081130e2c2d680891826302c1c08aca810f323c6028c910b260e5c28385cb07be08aca06807d02e205e4649876918e501de00b80750056001c03b4081980a45ac63940778b960f7c2d48077010232cc2c7827b0a82131452b8951172624cc27c85151952055c27183c3048102062e583df00ee02042d484f9285e5cc43548087196e2a7c6514087833216b42c7827b0a8213143778a5700fa25441b48b97195a24a449993410536021c23040818b52141c2e5822b1912163c13d84c514ae254427c8b871266321c28a8157094e138c1e18c8480ef172c1ef8c111816163c2a0807d285e305200bc0750056001c00b8081072e16b42e580e901f204ec1e495b1018604fc6218ca900ee331a09fc05d0496311451b8caa81f316b42c7854123e6243c07c413b996a32cc11e8c3c81d3323c61b86a7192102066028bfd182202046094017a85e01d42d6802b002e04ec0ec813f0a8203a209fccb7196630f440f8c8881d316a4b9883970d52163c13d940d12b605c443d813f01d238c40fd8c4681d3321c0748c92827f0d3c3bd82c9060218cc366813326d504ee0158017072e50bc2e58075000e036c05c95b10276072a097cc772dce32b206dc58f0a82036a05ccc792dce32da00bc0750056001c05c85ad23be005a07ed54b1945036e2d685d1281a256c0bc887b18e6257461a40b9a6ba56c435480c3180a2a245fe4017980a2ff4605838b002d01d606d8451040203f406d802b000e074c1148a49001624ec03a80b9147e164c2c7812f2dc639d205cc21d001501d60058229127601d40db851880eb2924114800b0b4e00141cb85b114ae52bc2e8940d129e05c424d913d000201d409f8b7f172e09a41c38249017108a6018800a836f16c40db8d648403036c015800703a607140058031149208041148005182a30441378bfc8453344c25d8d1484030c5c04441f7a582304a06dc1f701b612b40f241f78016127c06d41838782465206dc0db1976036c0158007030630340fb83971916017465e8a13194907de2d8877b285e528c6458cbf0d52547a0c1c0db0942079206dc0db001504be2c9858f1ce5036e00380af8942542a044c5930b1e3402037c6bb070e01ba02dc3810b261504377403d8b2616c4528839b03321fd42a084c50072548ca5793410d821ac43c6879101e2296a015cc49007a001c0158bff05d6317442b805b18aa5b9c4018c4a80b70bac62e800b025e316c25b85b113ee1c94002895f186100ae5ff802b0016314462a85b106b2552c4a7914122d6312c1648af301623172015c03117fe0d640588c5d0942316c2c985b104da0014ae385d300c200ac4a7403d800e2ffc62680af2d0e316c06d803d18ba127c0fb403d989a5a1c62d80db17fe172c01e8c4b00b60c5cad883c90396315462880df22d60f34618405b908a14fc10081550f4a08a402d86890e0602243f340db8702164c3778bfe815f001c5ff80af01b631740c181f78016315410096e7299a312a0c1c007015e172c1e481830966055206dc0af0a7e31645ff85b1189a0e342e5942f18b609d42c98381239e29cc2eb81b118a205c4077874d0792578c100815502c21e941fc80da815f31645ff85b1033231344fb827f285e31743fb81f70016314462a85912a965b9c09c84231c321aac4a88c4b00d205d437b86f30a1e1e34499812b299a4d040ab8c53088e02ba0fbcbff04fe16c462685cb07920bc4629892d03ed09fe626890f18b500f642291f1007909b662c8c310d4e316a0afc5930b1e372209fc0ef0592488c0af867504da1ecc2978dd5247a1a8c09f427598b2316c11e8c3083ef25746184183800e542a018c5a50305001e0df8031000e3132018c031000e06fc6304031837a00c20d4c66d068d03f6250800a806306fc01840bf8936327a05eca73187502c61ac8849075900c605f80070b9a59642e487fb0b9602c40028325045e26642d680bd00ba32446478c870ba61ae44a7895112aa24e48a38877100e00c43aa86f12b6a243482d878b116a07dc0f4825702e25d2c8b38d452a66322205ec74d0896169c07595e32b6e162c0b0822b2b5207a426982570bee1dc4b68849b2356158423d8a97060256acb12835b175502c62e68e0101621734b2c85c9017a169c22587fb0ed20d3c9aa8949299a1d24b0593352e32598a05ec5c908961fec2d3858b0e9a) (q (ReplayFast.packedGroup 6 0x16b42e9895b10f606fc07483bf002a56c4a13800b144616b402e878105ae005c563957700a21b6c0ec948d14a6007a014c023002a24ec16b80172a6e046c741859f0f02172c0df816b299a43cc3a6885901f600044f49239060a17cc1ec81f50c5a499c9d68d2d081602646104023802a0b5c00b95370b8e05ac4ab89d102560f92010c5a102ed007e0108c46802b06f416b8017003e0054b3e4021995a2944665401585ae005c00a801f04360d6c010800b06f209dc3899537061a577c55681952d0e1b6cb48877f0081007e00a835b0042002c16b8017023654dc00f827103b607b48b680fb2ac1007e16b80170042002c00a835b023601aca9b8023057e0aec9e28217003e06540a4832b05c61ff433040238b960b5c00b8021001600541ad811b00d654dc1ba8277085a008c18194f7029200a426082172e09008e010800b0ef6014c16b801704f200843aa877f0ef61dc4198805d09be174c4a7913d004602cc09640238042002c51180e1037e020a00ac02105ae005c0388015023659f4b58802306ea013200ac02105ae005c038952d002a0d3c165800b152a079404e968700ba021c03a401585ae005c08d8014813b06e460b8c2f178a307a043c5ad0ba6256c43d894f227a02d4a938bc51905020e00581e50b5a01742e98951228e3f146658bc5192101d6622811d186d008e0058a9500ea079200ac02100160b5c00b8071152a079403a80152cfa008400582d7002e2a540f285ad2a5a0dd41bc827104ee5a140fd805d0ba6253c4a8895b227a233c43d80e1016a0dfc1d383a52e82008c361836080f311e4611401580160b5c00b8a9503ca01d4a96821d00a2005415f81db0de21cec064970f00ba2e1ca378b9680eb16b416b8017152a54b43aa877f0ef61dc402e81370ba60afc4a7895112b609c413c913d228e21ec19880e1016a46141bf8ccb00460502038c021001601c41a782d7002e01d4b62953680eb0b5c00b811b00e9005600a8aad22e206ec1ba857702ce5e8c18240758042002c038835903ca0d3c19e82d7002e172ca9b81f32ad62ab400f827101da01d403c8241045615046518cb3171a2ac461e40798a7e1f8c2ea970f2aaa046203ac35903ca0d3c19e877b0fba04ec120407185ae005c08d802100160b5c00b85cb00e254dc03a807903b60b24216942d19b501e6a9b81f32ad603ec0df827104525cf41008303033e5cc47774075aa6e1dfc3b882e3236e0b04a46820301060cb2038c02100160b5c00b806baa6e2ab40ed82c9299e1dec03a90ef0661008624f802080831dc410c402185ae005c01091af05ae005c02082c913fe4a54198404185ae005c03881bd029601ac1ad835900420744043813b00821f94875404180420744035833d06b20d6c0de82d7002e01c40a58087027605743a680792d8e010404c82b314dd021e13884f080f301ac04e82d7002e358c03881bd02961d341ad8359067a00840e8813b010e01e42c1415d8b5a29340ae85d080f317540ae8041270201e411b4087804201ac16b801700e202743a6835b0b96080c04387e7093615820aec95b10f616b41d38206813b0b5c00b8071037a052c1ac802103a21f7417d95e3027643aa020d0f500823f2a026c04d286d02667e584eb21e901ae16b801700d6026413880eb22d90266035802103a20b5c00b85cb00e2169c3a68099013a1a3433e86850ac24b2c3f587bd059a17a46c48302813b01ac16b80170e9a026445a81e71ac61b6c10b802100e2172c3f88561013a098a04cc2d7002e01ac03885a70efe1dc404c868d0cfa000401684ef089a171cad440998ee21dfc01081d105ae005c035835700e206f40a5813b0e9a05740878115036a11c433684f30dfa0dec2778099056e0acc9ad81a921d504ee2e5822b041615041c7813a83531f0c215866682bb1dc416b801700e200840ae87ef0f7a59bcb09415d85ae005c03885cb0ac2057421e826482bb172c16b801700e2158401081d10ee21dfc001888909de10f40db406b85ae005c3a6806b04e203acaf193330a36058414e815d0a4501ae3a681bd05ae005c0388021035201ac10087e9045255aa100c0872bfe0dd4166966f057d01ae16b8017035206943bf877104021f043ec9537053e558cb6280fb04f2137ca168aa10cb25c3c4b1806a8353043c08a84710351080616b80170efe080ca9b82d7002e06d4b6280fb2d2250b4100970f16f908a61ba965f2bfd02ce3bf87710f7e02ca010c4a105ae005c2e5802104521da40da874d157908a60df89ff0ef6216207bd2a50ccd038661a93d7188d02d61308c9280430b5c00b8e8305ae005c2e582290a0e00842b081bf0b4e1d3442c877b2e620bc436e80e11ac603dc12480b506b61b6c45a879b2bbe0674378824b047a5892125cb97171a2e142c78a16816b0b5c00b80f7015a02d4101833d060a067412042498a82151464b4241ac4a2e1c5cb8b7f171a2e141bf885c847b5b44a9b402184520b5c00b85cb037e169c3a688590ef65cc417886dd0042038608781150db6160c1ad82028043172c0df88590b4e5cc436e82f10ef61d3428382d7002e358c07087e306b61f84101858300425ac4a9b974b2c0d03863bd86db016a085c04e9704816b080c05a960b01c108a616b801700e2052a10ec375299d086644484ee83f70a4416483d503f5) (ReplayFast.packedGroup 6 0x40e1c788ec81fb1d5416f816d294503ee1cd83971b79036e4db88a712a2036c2e840f9858e0dcc8b540ed8d86269406f803881c71fdc2a2808881bf450489e80db95b64d92028c33f00a1035610a97048193167c27f8501099a0f6c4f840c1919e59a4a4e40bda7ae0ea457840b78a8221d2059c6a90186060a058d1a304a21102057c94f12a244f48a380e127ae09ac64040a5870e2b4204cc4cd00fd022601c86c1005101d61718233057d01c61bf86ee80b7009c230405395421fb2028c17903dd013642983ac807f00fc57d8fd4807f00fc8859084807f08fc5409090804b019c9469388802b163c13d84c525f9004600882d7002e015400a827107d5005602a801105ae005c13880150b96016c038802527ca0294005805d1c060f7c44f86a9007e014403a846b293e0e0440689a5135e450489e892f0bae1744990951300f900fe0058c0d180a00f4029402580220b5c00b8055282a01c400882d7002e0154138802501be124c8b682990bfa1a6caed40258b9601c402d885900220b5c00b805504e2038c026916d0532087c36895b70b4e578c25984f11ade11c401f81070ac25b3c47a80250a4501c600882d7002e01541388a4300b600542e580a90ef6037cb8b83df047618c4a51916d14125be4354815705ee01c4044854104f613144a78951228224cc04084e300a601e41e184a7016101c60058e03181a32946458c7b197e32bc61381990fee0d0c0c7405b838a0156008801505ae005c2e584590395014e60a8655180500963f482250775004600882d7002e565c012400f801e321a012c053299a004402983cb152a0094005801500b614fc02a854500e211ac03c8075016202646238c83012a50aa04cc497002101c60358c152e1a300a02ac00b181a329465f8cbd00aa322a02dc0250022014c1e5805d0016005470180710ba2305465f88bf1905014e00882d7002e565c01280112df2002c00a8a9500a630546498cbf00fa32dc1c6805b281a332c0bc80c91905014e0088a95004a002c00a8e032df2172c038822b007a5a1cae58099001600f403c805300ab30fc02a8c7a80e3004454a80250016005470185d1129e254489e91472d0e01ac1cd940d2a2605c43c583e700ea01c44d1846a813b25cca9194af2de2503204cc2c9069e2bcc8e64087981a1514603407d841632fa029c541011100f66058541181900a60cc85d1129e45044a8839b12e6548c9249365034e1a4c323878d0a1e248c9a080b70891009624f80108047172c0bd4011802a0094008802900a600c40118ca91822323c190805b134a32cc8a094cd01f1008e00a8025002200a401880530b5a017401180e9071a0e0499680bc8063014c2d6805d18263114648837f071a47a2014c025002200540148ca91822310c66385b114a100a616b801723760094008801500a616b4011802900ba00f4a668099062a00c201ec0250022005402985ad004600a41ac81392dce00c41648af3129e09ec07e40318b5a04bc4b78c34805316b465580311309008e6048c1312de2ff2008c015015e004401281c500521144043859300462e4c621803d1966533403e8c7e807b0e1c51a827b007a253c66491412d9603e2011c025002200a4043859308a21d3400a82d7002e008c04c809d21e646ecacf80b10a8a5032011c2d7002e0d642d8801505925b2c94a83310dfe008c4e782770f161b6ca0d817124aa1a9c623409d8b2602648dd80892b3e280204cc5b102f21a9c61a408788a200c44a785d52b9615148798c9e80630d648a0916b19020b24b658af3199500a600885b10e9a009416b8017053e292418b8185005228d46218cc712be3322014d59f0062164c2d880290ba625448a3806503d630f2014c5930b4e1754a57894f12a203bc8a38d6300ca311c22585bf05aa126c1fe80288063169c65a8ccb1902163c1cd905f2b8e0c541d186f10f1605c4077844b0b7e20b4a338d630053000417a40118b960054014801102c20f242d3802505ae005c6028c1312a63054a2f8a5c805300546088025002a0b5c00b8c1317fa1a9c8dd8766804b0b5c00b8015116600a4a1780250016380c0438030804b1deca5182c9069e0c0494a86330049021e005807500f2552c4a7895b227a21ec4ae80e1187d01e6005812f194900c66048c0517fa2b2460a402586660d3c164877b004a57fa014c77b002a0b5c00b85cb0fe600c42d2802915821b340a983c900f2021c04c8075071a32fc06d8cb68133026461f96e71869026603a895d120624bc25081e504f60222043c5cb002a00440b0874d05ae005cb67802d0107112c11983fb0b7e0b8c24c40798b9600541e48c0517fa3054605825306fe16bc2c791e880ef126c63a407580ee322a038cc77186a50ac640406b865e3022029c00b181a329465d8c3f138a32f2028c38d072631ca026c2770206113c06a80c0805317cc2fa810480470b2491180030601005601182d7002e00540ed827103c655aa011c04d06b60d3c00a80230796014416b8017152a54b40de8028809b005402882d7002e1e0402681091c3d013600a94cd05ae005ca9b82d7002e0054028800b0f020132014c00b03ca16b402e8075005201e2028c49f0045013607d9238804706f401140419d0205140b28429065100a62e9894f227a021c07040238052008c02e800b1446))) (q (ReplayFast.packedGroup 6 0x47a42e981770712256c640887b022e0e9c1a28c2c800b596411785ad000a041c021801b0b260df416b89c70212314a021cca313ae32ca002d6590202173400295cb045e16b400d82d70b9603dc04095cb06fa395c65591e92d66271c1c483450086320408b8c2c81ef04042e68b94803700c407b800b0b4e040425a92510b920b5c04487fb0036126c225807f202e389c5c38c8f0b4e1bc42ea848912aa1aa444a81572c9247440d140f781125964647810101fa02240f285ad0b9a04e404c814d0d4e30da04cc1e11d06172412a80990896168c075811103ba11ec4cc870504ae1b843688523010a075c30180f682131fecaf18271205e158a07ec0890202172c11581e50b9a03f42d682d72cb2042409c8081029a041c3538d8a829b02242e68c908187169c0b586f10e5a1aa423d80e7018502062d3807f2bc603ac116814d0e0a20ac02595b5093612340404139990e275c64840fd97c2041c5ee40b38b1e0df42d6854104f613148f496b312a20dac1b6836f0272233c49980fd11e60a3c14184e1088602ca061c0c301b2062409241578186039c06c827d024904d6018810082331d5451e846082030224a8540fb802231bc6198c6d15a63002044d1bb083e022205fc011186631946008a1b170502260df8089038a001451185ad017e2ffc62d85930ba6253c424914122d658c462540bf811207140028a230b5a005c17587fb017e03e407d819b1802041c4eb83851816302482e85a32bc603ac35485c5089626d207dc2eb038a001451180f90b5a2e0c08389d710925e345c68b8b0b8a126c225877329fe09642d181dd01d65bec05681011496148c3be40f98b260b3c5c940bf811207140028a2318262e54ac78a3f228201744a7809591ca02fa044c1bf109258c4524801105d603ec0448c3318de30046368c69012a317a044c19305d602246098bfd182230341c286bb0b5a4172044c0f90112066c0e28b7e81130e143fa83970b620bac13486a7011103ee62c8bff18b6312c62a8c31012b025403240899976022463f40f9872e311465e8c8104d20e0c0bc8efd0111015602a8b8281db321c64480cb0bda129464240cd8d521d54005814b07061fe416b88cf11c203340ab8a09018657949d8837b04ce0a22066c20505d20b1c63c40a98b5a065a050d24d2792068a04fc5ad0a8a173a044c19901f102062b0962480e3164c3fa85ad011101463f190808063128400cc1c50032027c0d28165190e16c42568c8f2a96253c8a08081002231844eb8c91122600c200cc0110062027c2d8801900e201446328c6f070229ccacb8c6c80a301c400c809f006216c41be80a101460144054959118ed02a604f85b106fa01c405080a300a202a463f89d7190102a600c9591006102860189597003101c600c809f071a00442d8800b00e2319463485912a960f841d1894f186603bc8a0860f22d6317a038c019013e00c42d8800b06fa01c4652805118ee028461d895d120624bc13d8a6d194501c604f85b12a9629e42c8809f006200641be838d0b620e8c2e980ef129e256c8a0887b0bae529c0b8833d068a01c41f080a9186901c605096d312ba305a00cc09f0b620064038805d002200ac6378381138d01c62568019013e16c40bb85b106fa01744e34019803200c604f8011006232b4649811918e100c607d829f0022027c2d8811f073600c46438a0b02ca31842c896e718e601c4647954b074653844a789510f1645043b788cf041a06bc61b8c1f02ea0332038c011006231840b28c87013e01c4648838501da00c404f8c8702ce03ea038c031013e0594b738c73026a03ea018c0fb0022027c2d8800b00e201740188c65194a01e41be816111f6253ca5385d1068a15141e2417b92a631ba018c4ad00e203ec04f81a502f6254c018417b813e059e2d8876f1309058606f961f067a040a038c09f07360044005807118ca32941be83a511f6240c06f8e0480e3027c07d80110b62002c2c8816118d25b9caa58c5f129e0ef406f80711865058604f811986fa230a076cc3701da003a07dc09f002216c407d8cad18ba324c6388591091d03ee04f80fb002216c4256816d023231446328ca902570df44e541198022027c2c88119153e059c63641198b22027c2d88a2b0055027e0e2809e8147002c65d817b02c1027e008800b037a30246068c05180216b40c18bff014630444eb954b1826256c43d8af118060ef45fe811902fe305404f8bfa814706f40c18bff0146565c60a40a3837a060c5ff8011180230140058c0d181202f46018433026a2ff40358c13136204ac43d8c0702fe028c5fd4183802206f46008c0506fa002c60685ad181216444e3417d9912041c648417b93ae32f20bbcc5118b2275c62d416d990e313454f8c8e8087314c62a8c5918b615042d68042816f328c05b8caa82d717244a4416786fa1d92095c5ad025500562a080148087166402141658016322a0b0c00b1949033e38f80ce8133167c04c40fb871a03ea0aed6f90019017602e800c802f0b5c00b41538b6e257a0a4c4f9076105168a0936507d2144416a8a22825f151c097413b8696269209cc2df05ba081209bc6f302f904be048866b083504b60ef9074825715144ac4109821238ba08ec5b10d4e28fc4af41038b5e040a08cc38f08c9042671c81078c9a09ea082c93b03c9) (q (ReplayFast.packedGroup 6 0x3242017c0190b5e005c003816d06fa272c2478591195100ae0158017000e016c1c280190b5e06f45c389cb1726021c0a5800b12761294362802e810f005c0de80190b5e001c02d838513962e4c2838107171a02f45c2811116fe026c0178b8b00c312c44b1405b802e06fc00b81bd00c2016c0e9814a80c300641cc85af002e001c018805b172a127c5c3837d155e2e340ae8aca80b700642d78017000e2e1c0958b92805706fc00b4019802e001c015838500c2006402d81bd0b2600142748903125e24ec24d814b013e3282015c01700c2001400c8ccb037a1fe4003844b00b603dc1be849b005613a200cc005002e001c00c800b029616b46568591091e4662030c061002e001c002805b06fa0734274407d89360be2030c0050032002c0a585ad13aa005c003805b06fa0e2c002807d23e5016e0d280052335005e01880168057240c650801b925e239200bc01717fe021c00d80170056016c030849f1812513c5fe40878036005c015805b010e07dca85408780c2302405f8c1317fa1d1c036c26901960e0c060895080c30e6411780610b26127c604874729c2256c3ca887b180640c449e8c0480d3302c0838c0080c3221c609405b802e01b2015c01716f5008e2d880da802f016c00b801b00c201a4011802b0b621c9402f808708aa12c462d8593070a313c0718c3080d3006c03085cb045e01a4b7381cb127a312a043c39b00561a546288c5b0e8e00e61c287f70b6206644a78951227a037c04691471052209c01c880b0f221e3403cc6930eba1c02030c0170046006c002950b127a0184532849f00f1018600d950b127a127c03096e7170901a624f806080b7005c557801a8047052c49d800a802f006c0118017093e002c511805b020200aa02dc00b0186288a00bc0230036127c0058a23002e2e345c181071729008e02d80230035016e00585b10332006c0a5815d00c21fdc1cd80870186314462989f70e8e150426280d3293a417ca7083a3281a25449a0863d0d521a5c3c6806901e205d449489330536016a061c15d14ca04fc52b408782ba01841cd800b02961fdc00b85b103322e345c58b81170609ec2a084c5110e52743378951295e4d045bf86a9054a233c499829b022501860028cad18ba29945cb401b8036304404380f901860182043c061003603f45ff8507097a26f449785d50936021a07ec01b00d903e600d806d17fe12ec2c78c0a80db001460a4061800a006c60a8bff153e3022021c37d09d1006e0368c5901f201b4021801b00c203f4511893b0b620e6c0af85a70ba6253c82f86f1074603bc22585bf06960b54a33800102aa147c71383b503464dbcb1240fd81fa0184061801a81fb006c03080f900da03f41cd85b10ba653841d1905f129e1e2c378914126ca05c407785cb0296072c145861c80c303e43fb806d0056006c22a85b100c2316c2c983850bd6174c014c6b3129e037c014406194ce03e4036802b00c20406629810718b5018603080fd8b1e314a030c507073600ac2d894e114560184baf8c4c81f3017c036c04300da5b8c07c8593198e010c03696e301f2299c2c78cb281f328fc02140f7af56052a036c043147e066c2c7806c818724ec0a5406d800a172c0368a63199501b60028cb680872e04021801b00da2e4c5c785b1282226f4497893b0113126c36285d480db010c00d8089172a01b407c4089972616c4a0889bd137e24bc43d827b171a13e45bf81f124962e1a021c005172d006e2d881990016006c021802b01121fd44008593070a288c2e9894f12a2451c405880d0eba1d64061839b29c2417c06f81a70c8e1a4c0148a3113ae225a061c02b000a37144eb8dd68113017c628800b02961d1c4a7914126ca0e6c2c883a301e203cc82f94e10c8e00ac3fb85b103321e3406f81750a1e4d042228c5b13ee28ac2d4816d10a2492c40b8c530eaa009c00a405f800a3172021ca6500865b8c654404394ca0014656401b970200145cb8b93153e2e2a002c005026a001ca968011000a31b4018805f0086006c0028089014a3a0c07d4089803602242e595f680bf00c402f40a598662e0c5588c6480bf070c00d404381120014630401b806200140038100800b00c4b2c81010b9202243fd80a50b4600140f287a50016132417689c90aae12d435087330a65001608080050036017c02185ad0186310cac38ca901ee3a0c62c40f7871647aa061c101000a006c021859306fa275c35389c718763a0c61840a58202001400d80430b26022404081e5096a1bc406180a519661d7c3738e6f18fe0e2c0c5953718b102962c980a48187164c61e875f0dce39bc61a838b031654dc61840818b5a041c61e86a71965017e02180050036164c5bf8b93076e4cb419f838b170a56445c0404381ee001408085cd003602246228cc7156232ac021810501ee0404002801b0b9a331c6228ab1195616b404080f70202001400d85cd198e010c6228ab119560df427489c71202159c2b4889510ee0784225805f01863202021c1010b9a006c0028c45156232ac1be8cb5008602067418c5a808713a4481892f093607f464f4005acb2001408085cd0036010c04c822f0b2616b41be85d312b621ec57884e902ee020463f811702fe30aa040caf113ae31dc1d38117068a308a021c005045e16b408085cd003602641be805d138e) (ReplayFast.packedGroup 6 0x2c0a58019004e32a4647874710a2253c89e93d72eba31fa013c013023e002c0a58019006200f40df8005016a009c643403d8026047c005814b0b521fe400c8011000e01149258851263a0574aaa84fb10a2492c00385a900320eb48768ae5007a43aa022cc052dce31ca018c0130ff20064018803f037e001c0088c87186e1d1c06583830d7a254446782470c0e171c08d8c1f04ce179c57b403f8292001a00ac0190b5e05742e98951126624a44a791410026047c005814b0b521fdc0038199073625941d195c701be4d9411080f301e21e340ba850f278e4d0401f8c2513d600546114031aebe00be7088012803f06fc6084019800a00c400c802f000a01146658593003e30540088013023e001c02a822f1446311c1db84350d9501560178005008a332c2c9801f182a004463880070b5a47ac2e986a70712256c6238c8310f6045c1d38345185d01160028013023e00c40178011003e3054022814b00aa1b2cb59802100f90156009811f008a052c0028007003e10d460a4045800a001c0188969188e00bc0088c7107061fe42d680b3196e1de40228c830d960e2457882c72d6628ac47d853f0a8a159c2b48ca111de0f4c1338053ad4a52e2022c031000a001c4b48c47005e004463880b3196e479436687831102007c60a8133008a23941214045800a0044638800712b621ec0bf8c2f0c322bda018c005003e30548cc8005195a164400580a90ba6256c43d801f182a0044638800715e2320c0188cc902fe086c6174031800a32b42c88013001602a42e9895b10f600446388af11906007c60a800715620e9c6238345022e30ba017c0052336007e009811f0b9606940e585b1003e00bc0028ccb0b4e00446388031188e1a9c664975710ae30bc0508ad8806300140088c71005e332c1c2801f000e09c4ac586a90bd500be0d28013023e172c0e58011000e004c08f801f12d201240028c470b4e00bc641803102960114002801118e2320c163959f07061fe42d88199023e174c4a7844b0b7e126c2c58ca10f92099c477975b185e02b40ef80911d2100c6002817900620c52022c58f127632da017c005005e00c62c7924b196d00be0098005000e007c4b48c47258233240088c71070601242d385b10ba62544467802f06d600c461781df050a1aa498e403192aa21dc4a79141000e16c41a8821504ba06b433487c10c9500be00285b10ba6253c8a0801118e2047c00381b1035e03bc0b8802f185e077c24d8ca1015a02444288fae805f0d44b69401f8b6200140088c710026047c003800b195a052c2c885d3129e45048b58c83005e332c00f89d700563322017c0050026047c005814b195a16442d885d3129e45048b58c8312b621ec4aa8877112a25444678011000e1fe40178c470092257464980311992214cbae4031800a004463883830196001c35e8607024a04a439882470e5a099c077808b0cd230bc3788fa704c900be13880ff028e1fe402281cf23020b8c11980e5043d009e80d8746802b009c14d8119002900ae419871304e203fc8c0822307ee075414b4023802205f4630401b86fa30ca00cc49f1991004e018801300322e3c00581bf16f6006c5ca893b000a2e5c02a8b8d10fa4c6409d86c48037004c00c822f16fe0154008885100925d2456c8b7c8033004c1dc801916fe004c0028b972dce2e1400d8b8d24962e542c98023228e019449e8b928037015400c8b7f000e004c0028b972dce2e14a2b8b7d03be0d4c1cd80110b1e041c2a08b95013a16a442880490442555484793c70fb200fa00cc0130772004c00c8b8d24962e542c9800704e200145cb85af13a50066009800704e200145cb827b129e06fcbb98b7a802700145cb8b87071e006c5ca8593002608bc5bf932d00322e4a009c01b172a164c0028b97170e0e3c2d78055000e141c05e8b8500562dfc9968b93005e2dec10d8b7d068a004ca4f89630d8612c45c5402f80362e545c38593000a2e5c1c7802b16fe4cb45c9850700aa0df4011914728562e2c030807080572e1c0158b8d000a2e5c02a80bd170a006c5ca802f02222dea017c005172e015405e8b850b260df4003978516fa0d140b088fb0281006e0028b97170e0e3c00d822f171e2dfc0058e3112060ad44978088803700145cb8b87071e16bc003801b16fe250c5bd802b171a38c448185c7125e255caa58b8a805700145cb8055017a2e141c7837d000e163c2a081030d5625cc19e83450f161bc4a2c8b7c80372e1c02a8005172e001c4b48609171500660e98b8e802f157c02940078036005c0df8019002e06f40038c4d071e0df425c8953074a16442c78c5b1206314462987f9125e112c07b849b11ca313a00dc05f0033005c0df802f002e00ac08f80190b5e001c00d814b1276016c1be89cb09d2240c497849b093e32cc8f38c9c80b7322424f858f0976323a00dc02f002e00642d7800700360df44e584e9120624bc472849f0469006e24f8c8f093612f4642801b137900be00b802b023e00642d78007001607940178593020e016c0368111091e321ca278c3680db0e642d7848f023e002c0f2818d18e5016e0468c88805f005c0038019005600bc2d7808700da2abc02e805a80db16bc0ae808d1922321c2e9806d186d02360ae848e810f005c0178019000e021c443805c810f16bc443805b891e)))) (q (q (ReplayFast.packedGroup 6 0x428401840258032005c00a85af006603a40028024804316bc01080a28067005c00a80190022004c08f822f007e00cc6378c5f0b260e540c6403f8026047c11780170032323c63f96e7003d00ce009811f045e005400c85af000e00840758033070a45fc82e40338026047c1178015000a3244012c463078d00862d7805d0ba6253c89e93d71902275c63b4017802a006400b80210052009400dc01100320e3c00d8903125e00542d78013023e28ac4a9802fa14224ec04a814a805300440bd40258b9600841ce8013023e072c00c838f002a16bc51581112141008600a80190b5e00840748027002600642d78015004203a40128cc7146a310c2c9811d003d009600980190b5e005401080e9002e047c01281bf00522834511402988aa00642d787f7005e164c1c286a720ba174c0148bfc805f00546098015188a169c00c80110026047c0039457014230b40ef849b193e011c05685450cd63eac7d687df1f5d009600c85af002a008407480172142174c4a89147037e009435393191879009600c85af002a42842e98955123e253c89e8013023e001c65a8c1328ae544c616849b028a04bc64f4021802e001c001c27101fe578c0758295043e000c02b902f00e9005e00a80190b5e004402e85d312a2451c012801500ba00642d785d312a2451c0198017049a324200bc3530066008400a805d003216bc00985d312a2451c01786eb00ba16bc08f85d3129e44f400385cb2a262594579878b04460b4487784c105e6005a019c01500ba006400880070066318487680448067001c138801500ba00642d785d3129e00ccbb981bf1822304c4eb8c08806704e4647402f837e01aa010c01500ba00642d78013023e174c4a891470016052c00880210046009625c8c6f18da25846324021802a017400c85af0026047c2e9894f0016052c0108025004f06fc07d402586a601742e98955112a25448a388cf000e02dc0408321196a311411380cb0bda04a41238c9f011603546164021802a00640038271037e5dcc00880691825005601780150032001c009811f004e25a4012839d0b9600cc0a58021039500ce008838f0036240c49788fb227a23949eb8076805f00642d78015071e0044003802712d2006c481892f0ba6004400a8019071e001c009811f004e25a400d88fb004a16a43fc87f70ad2163c6338c7906fa02f4163814b11de112c2df8267075d0096003802712d2006400a838f0022009400dce3100360e92012c007004e00948f286cd0f061de4099933d005a088c4408013023e006400a838f073a16bc2e588fb120644f449788290baa1bc429f89df02c6072c0f382c0804b0054003802712d200640088025186628846334025802a001c009811f004e00641c7837d074a240c49785d5004a10d40a5849b0491009e00c8015004e0044003824f155e05745e284b91865009e009811f0016052c00a80190022009c017859118ca02f463b402f871e16bc00894e10f2a28ac62f40278026047c005814b003200541c785a90b5e00440038025005e0124013837d09720e942c8815d11f624044818ca928e21de489e8877125e2b14a0b85d511ca1e2c29f8c952a6e27843f68187064e308c9e393f4805f00fc0124027814a31b2012c015073a00ba00ac015093e005400c85af0022004c08f80050016052c012856f10a60134aaa946d067a2abc1a9815d0ba6253c4a8913d27ae03840668c5e804b005400c85af0026001c127949d155e30dc35480ec802b0044003801512d201240128c6d191e310c428974915b230aa012c0070026047c00a89690b521fe400c8011004e00940df8c6118e630dc1ca83830066052c0108c890b1e538482f878b0de2112c08d9537019e37540478210806700446308c73058e0e543fc87f7000a02d43ca89b7137a538449785690b1e23942ea889b1912321429f82670ef20f4c0294025804e004c00a85a9003216bc008811f005e492c428931d2e9218749a186a9004a317c6008c672dce163c02d814a804b55543aa80130022001c08f89690092115400c8055029600945fe8ad917f5009600c85af0736460c37880130032001c4b4805f0bfe18f400880490b521fe422585bf07f6126c71382d51baa10e40418891129e03bc01981270baa2b6486a90df082a009202fc5af187a163c02dc3fb05dd015602a8c0318160e543ca80ba80ab16bc3fb800503320e6cb7380b91406163c26282050a820e8c82f934102b6056407980f1026d00c6ae491cc804f0054008802718c200c4022c1bf180100c60088007003216bc92583530c3a319c111858f12ca4732013d75f000e004c008811f002a25a4024802f008a163c0188026808b25a461b84551002322444087830ef247943668133008a307c0ef907d20fe11d4237874513b241c4063862112220f42022c3550c322ae4a2e4031805e001c00a8031007b171c4ab40318a0e172c11580190b5e174c4aa8877005e001c00a8969186e004402485a90062307c09681df15ca0ecc83786a9270245347d440318026001c08f85a90ff208541aa844b159a54dc2c5818110565e1c2694027886a052a00ac0190022004c08f80070016052c0138c6118da31942c88747129e255489e887727ae317c0df8c0121da515cae39445009230cc3c886f3249621441a986bd29ca0052013c013023e) (q (ReplayFast.packedGroup 6 0x2494245894725ed028609e809520ee0284260409580f6121483d805120ea0254838804f297641e43938023095a029a054c48520f601ec02890750be6195c83b809520e2013ca5d83e320f21c9c01184b7014d02962139072813f10c483b403f89b24a4c8c7803e812f1a243e3805c811f019483f405180a2027c83b842f20e21094839808f012e246c4b8898c812f01442179071087a3ea404f9077084a1924839408fa102014421e8fa9013e41dc12287e320dd020e250801680a3014404f808304be4fd42ef801a8107027c83b80511f52025c838808f20e60fc48e1939b08da0032028c08300a241ba041c5df067a027c83b83f1001a02a4838808320e6029420091c28153177c19e809f009e4dd4052ca7f04ba006a051c48520f502863a09080813f1f7c840404b80d2005483b804b20e1011e2028046813b1014905403f880a00fa04dc40507dd005620a8014812f105c00a409588260052048c5430029023e2088014811b103c00a408b881a0052041c409002901f6203801480d3106400a405b87120312025c62b0321010e038800700d613d2020c089107a0172009c01d0056014c01c80270ebe004a01ec1c500ed00b625984af002d007e03994b4803b009c19f802a8003003424f802f001a0074026896900a601dc01585a90ff2007c012838f09da23ec00085c7023654dc225803d227a052c2c585b3017a0544414802709a61bc40c385ff2e06126c201401f801a0074741804c803b005c044805d005e01dc015804311f644f400e883d00490076011962d0002052a00ac071003d001e006849f000306fc043800700d21fec25a8001001a112c2d385212ec100060df8087000e01a43fd84b50f4a170c00e8581000214ac2c585a7001900060df8087000e01a43d2801d0106517c25a85810002170c2998579031603440d1869d2669001e0008a090b521fe4043805d0b86003422580d901ce389c09883b507fa11d41d994a30f7e14e2000c1bf010e170c03e804b00b2001c00083f3094a237cbd8805d0d062a843e987c7105a005442c8603035500562e1808a8003007c003807d00b2012c2028001005a0054020402d880a0224000807d009601640038015010e01743e387d30fc206fc2e197b10a72062c02d867d0d0a29140168069011706d431294a280b7022c02d8fcf1fa2101c7e6408b8122006a00ac48725a2067c8da40078ab6000400a92d10a3a067c003800c802b067c00a855b00fa01640258087011201743ef8abf003d022624f800c80fb020c044979f0b8601f4085819f011629842ad80008117020c03e8089247621b400084948113170c26485a302d2058c0ce81e90216114cbd99440810f01ac00b408380d601da040c38b04d206cc0d0407d899213440b7407988aa003203bc011002d01d61cb80f50286563a038c49d001901b6008802a800b00140a7406b800a0432034c00515cd0196002820e80c300146e8405f800a0c7202ec00501b9016e0028aa680af00144854055800a303a029c005188101360028c56809300142a54047800a153a022c005167900fe0028550807300146584033800a371a018c0051ce100be0028c8c805700146354029800a32e2013c00518f900960028cc4804700146604021800a330a00fc0051935006e0028c28803300146a14017800a2e42006c00500190056248851e80270e241c283a10ec615a40e44011800a048a007c405012d002e1c594d92b1d001e22592b0800b006400a8011000a31bc003895318c1001e00c80050022001c00b800b18ca291c619801518de27ec392829f02a60112005c017000e0054008800518de00642d7874714a2253c619827100365dcc62f80d71801001600b8019000e003c002801f0b26002c52385af0ba62f144ad857f1869002e00c8005003e164c1be800f002e1c94009811f000e0a7c005814b017a280c63b874728de33cc4a887910f1a451c40580791019007e0028019001e00546408013023e02f4511800b093e005a002c01f0b26005c00a80190b5e004c08f85d3000a074c5114005929e44f400f8593001e005c3928019000e0a7c00293d7016a06fc601839b0071007e00a8c91002a004c00781bf1826005c0038c81003216bc008801b188a0e0cae4894f0ba61754bab8857214229ac29f81ff15b1006e00c8395002e0054009811f000e08bc523879500ba5382007c0190036003c00f85930971007e00c838f002a31147188903125e005400980190e8e32ac2d7811f005e174a007c017127a006c61b8a0b0026047c00a800f1446007c1c28593002e1c9400c85af000e0a7c2e9815312a230148a3952b10164c6408a810f0eaa0f74644400f802e24f400d801f0b2600642d785d312a2451c00780170e4a00540088013023e001c14f8a0b186e008c0a984b1180a321410d8c1f19d602b40ef80911f51003e00b893d001d007e00b8015127a324200dc0070056005e00a80190b5e004c08f8017003e00a401080bd045e006c051402192a6320200fc015003216bc01980e9004e008400a8cc70066310c51a80190b5e03a4003829f02a6007a010c033002e005400c85af0026047c00280210b261a9c2e98c3512a202bc1ca91471446538498c878b10ca30f2010c019002a005c0098021000e16bc01980e9023e31146408383004a288c0df8c131276) (ReplayFast.packedGroup 5 0x8c35d80770056172448689492b6a009c009801d0f161efc02d89db150a0c7c133804d02e20824161810f022a02ac064400f801a12740124009803600ac006805302e6077c0048fa9003e41bc0079077048a014483a806904ca00b2007c0091f52014483a932b20fe0194839842700a241d40048fa9001e413c995907f00ca41cc00f906f062600548389393090e3fec80e8121006241ac12d833904724a8c00c84bf175100c6b3891c324ee22dc24e8082805b0034257801a803f01440048fa920ea007c03490770fc2420200fc01f20e6109c016903d003e41cc028907520ee015c20e9070805b007c83980091f52003c827805120ea00b483b8069083a41c401d861700624c540238941234a01e404e4031805a41dc028907500123ea400f907300d21074838803f0f8a41f2016c01f20e6014483a80091f520fc40168015009641c4315805908ce4b2c24184f6805b029400fc0091f52003c827806300a241d4046850b00ca011c83f893f240e026c32187cf20ed003e0048fa9006241cc0289075003e41c400a800f20ee0194006907f095e025c016403180a241d40048fa9003e41c400a800f084e41da00fc00f20ee00247d4805120ea0fc4315801f006202348398987090e02147fd901d0906475c283852b08ee024c45b888309aa293c0244031801e027a00fc00d0462003c83b80091f52014483a801f011a41cc24f92a2803f08c4007907700123ea42109073003e41ac11c906f00621f3c83f403180123ea4028806520e9007e0079077084241cc0048fa900a241d48de808e801f00247d4805120ea19a4007823127ea09148de906f20fe468c0329072801f00c44b8801f001d00c6018803300123ea4028907500d20034b11861308de41e2019c0091f52014483a80690c861074839401f80123ea401b8035003e40f2007c885006200247d4805120ea01a4007841d00ce41ca018c00d08aa00247d4805120ea01a48388031006600ec30b91fd23120272019c0091f52014483a80690cd208c49fa8245016241ba018c669001201447d4907500d2110431f80a2803f06747fd4009801a126c0289075006241cc0459077210200243f0906e8013014483a803120e6022c83b807d20e218ac84087c720fe4c4c02794f920d619440398311003e4a441098231001210dc153901c803f014483a803120e6022c83b807d20e218ac84087c720fe1424989804f29f241ac328801e806301c4242907b00f6014483a83f10152100c2438507000e407404a90770a7641c4050849f094253ec011801721021f4c83e84d90c42011460587c7008603d483f80310066191c3a286f30582))) (q (ReplayFast.packedGroup 4 0x142cf8071002e00a4225800b0112004c0df8055007a5b8cb738009009a515c013400580e2005c014800d0072169c0df80550016207400788572eba0184002800b0736131425280910a2d003e038800b103a014c006844b0026003c02e885100420e1c2cb86bb101a01bc4d2804d227a544c3c58005123a0f9c004400f80e2003c428805e801f00840df800d001e128402a81930026003400b8003009a5b8c008400f805201540c9800d0896004c02986bb00d6005c03b85a70056002400a804d28ae0854007807f28ca054496d401583320e5c134958f038e229a009c07100450046038800b8022003c0218055005200540298019009a01ac00b804100420e1c009801b005e01dc00580752bd2007200dc055009a01ac00b804100420e1c1758012803301ac8dd80430052015401780770056262cac88026802b003c008801503f2006400b891900b90066a0a8015801a1284026800d1212008402a801700ee00ac1c296590027010c01485b500ba259c424802e8023003c0068013121259648dc807100d60084026801700ba21240179031002223f401591472632026401c4013802601c4029401380e2596403580170082008403b802b0046017435d8849005e004c390804d206202041c581c080270034035801700ba212401780410042) (q (ReplayFast.packedGroup 2 0x112c02a839b0b6e169c49d80392632269489e9411104e20a4026878b0de21dbc00487752b92009a000c02f00ba0e740008859103a0042000c39d023e00046d0400380e200a40058003004e06fcb738054800701c400181bf00a9000e002893d002601c4006800b00d6005cb7180030099001600684a1001a) (ReplayFast.packedGroup 0 0x3880870112000403682d700ba008c4288021000600340088385000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41272 : (runProg 6 (evenMask 217) (s41272,get4 s41272 0) p41272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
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
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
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
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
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
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h88 h94 h95 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s41272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3158,(R (R Z6971 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z931,(R (R Z4072 u12 12) u76 76),Z931,Z931⟩,⟨Z1811,(R (R Z4924 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u113 Z2513 113),Z5643,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z127 65),Z3352,(R (R (R Z7511 u24 24) u64 64) u88 88),(R u65 Z127 65)⟩,⟨Z1114,Z4288,Z1114,Z1114⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5000 u12 12) u76 76),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u124 Z2665 124),Z5865,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z326 u39 39),Z3617,Z7688,(R Z326 u39 39)⟩,⟨(R Z1355 u94 94),Z4548,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2186,Z5296,Z2186,Z2186⟩,⟨(R Z2810 u39 39),Z6360,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z550,Z3826,Z550,Z550⟩,⟨(R u29 Z1504 29),(R (R Z4737 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2319 109),Z5436,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z2988 124),(R Z6649 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3229,(R (R Z7095 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z979,(R (R Z4094 u12 12) u76 76),Z979,Z979⟩,⟨Z1847,(R (R Z4942 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u49 Z2530 49),Z5713,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z183,Z3428,(R (R Z7572 u24 24) u88 88),Z183⟩,⟨Z1160,Z4346,Z1160,Z1160⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R Z5020 u12 12) u76 76),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u113 Z2719 113),Z6003,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,Z3661,(R Z7753 u64 64),Z354⟩,⟨Z1383,Z4600,Z1383,Z1383⟩,⟨Z2222,Z5322,Z2222,Z2222⟩,⟨(R u103 Z2833 103),Z6440,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3866,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z4780,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2361 109),Z5501,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 Z3029 124),(R (R Z6736 u24 24) u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3293,(R (R Z7229 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1004,(R (R Z4116 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1868,(R (R Z4961 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u49 Z2577 49),Z5772,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3505,(R (R Z7638 u24 24) u88 88),(R Z244 u77 77)⟩,⟨(R (R Z1199 u88 88) u95 95),Z4388,(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨(R u104 Z2082 104),(R (R Z5047 u12 12) u76 76),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2752,Z6144,Z2752,Z2752⟩⟩,⟨⟨(R u1 Z408 1),Z3726,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1415,Z4656,Z1415,Z1415⟩,⟨Z2243,Z5353,Z2243,Z2243⟩,⟨(R u104 Z2883 104),Z6500,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3950,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1712,Z4814,Z1712,Z1712⟩,⟨(R u109 Z2420 109),Z5554,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3080 124),(R (R Z6823 u24 24) u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3320,(R (R Z7338 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z1039,Z4239,Z1039,Z1039⟩,⟨(R Z1947 u40 40),(R (R Z4980 u12 12) u76 76),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u113 Z2615 113),Z5806,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3564,(R (R Z7667 u24 24) u88 88),(R u78 Z288 78)⟩,⟨Z1323,Z4468,Z1323,Z1323⟩,⟨Z2157,Z5230,Z2157,Z2157⟩,⟨Z2779,Z6228,Z2779,Z2779⟩⟩,⟨⟨(R u78 Z491 78),Z3769,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1468 29),Z4695,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2290 u76 76),Z5383,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2966,Z6564,Z2966,Z2966⟩⟩,⟨⟨Z895,Z4044,Z895,Z895⟩,⟨Z1760,Z4857,Z1760,Z1760⟩,⟨(R u80 Z2480 80),Z5598,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R u124 Z3096 124),Z6849,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3180 u64 64),(R (R Z6976 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z936,(R (R Z4076 u12 12) u76 76),Z936,Z936⟩,⟨Z1821,(R (R Z4928 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2517 113),Z5658,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z139,Z3375,(R Z7530 u64 64),Z139⟩,⟨(R Z1119 u24 24),Z4298,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z5005 u12 12) u76 76),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u124 Z2671 124),Z5956,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z334,Z3632,(R Z7717 u64 64),Z334⟩,⟨Z1360,Z4561,Z1360,Z1360⟩,⟨Z2197,Z5301,Z2197,Z2197⟩,⟨Z2818,Z6392,Z2818,Z2818⟩⟩,⟨⟨Z556,Z3832,Z556,Z556⟩,⟨(R u29 Z1554 29),(R (R Z4741 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z5449,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2997,Z6664,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3235 u64 64),(R (R Z7111 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z984,(R (R Z4099 u12 12) u76 76),Z984,Z984⟩,⟨(R u104 Z1851 104),(R (R Z4947 u12 12) u76 76),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2550 113),Z5723,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z190,Z3463,(R Z7587 u64 64),Z190⟩,⟨(R Z1169 u24 24),Z4355,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R (R Z5025 u12 12) u76 76),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2734,Z6016,Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3672,Z7776,(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1395,Z4605,Z1395,Z1395⟩,⟨Z2229,Z5329,Z2229,Z2229⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z6456 u24 24) u88 88),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z742,Z3875,Z742,Z742⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z4787,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5508,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u124 Z3033 124),(R (R Z6794 u24 24) u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3297 124),(R Z7247 u64 64),(R u65 Z62 65)⟩,⟨Z1017,Z4196,Z1017,Z1017⟩,⟨(R Z1894 u39 39),(R (R Z4966 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2587 49),Z5778,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z260,Z3524,(R (R (R Z7642 u24 24) u64 64) u88 88),Z260⟩,⟨(R u93 Z1281 93),Z4407,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R (R Z5053 u12 12) u76 76),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2762,(R Z6168 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z434 65),Z3739,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1437 u12 12) u60 60),Z4671,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R Z2263 u60 60),Z5364,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u113 Z2927 113),Z6520,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3984,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1733,Z4819,Z1733,Z1733⟩,⟨(R u109 Z2424 109),Z5570,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 Z3084 124),(R (R Z6827 u24 24) u88 88),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3324,(R Z7382 u64 64),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),Z4251,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1956,(R (R Z4985 u12 12) u76 76),Z1956,Z1956⟩,⟨Z2628,Z5816,Z2628,Z2628⟩⟩,⟨⟨Z292,Z3581,(R (R Z7671 u24 24) u88 88),Z292⟩,⟨Z1330,Z4513,Z1330,Z1330⟩,⟨Z2166,Z5249,Z2166,Z2166⟩,⟨Z2783,(R (R Z6248 u24 24) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z503 78),Z3793,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1472 29),Z4707,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2301 45),Z5402,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z2970 u60 60),Z6576,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z907,(R (R Z4056 u12 12) u76 76),Z907,Z907⟩,⟨Z1765,Z4872,Z1765,Z1765⟩,⟨(R u49 Z2494 49),Z5610,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u124 Z3100 124),(R Z6855 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3195,(R (R (R Z6981 u24 24) u64 64) u88 88),(R u1 Z16 1)⟩,⟨Z960,(R (R Z4080 u12 12) u76 76),Z960,Z960⟩,⟨Z1828,(R (R Z4933 u12 12) u76 76),Z1828,Z1828⟩,⟨Z2522,Z5675,Z2522,Z2522⟩⟩,⟨⟨Z160,Z3392,(R Z7556 u64 64),Z160⟩,⟨Z1131,Z4310,Z1131,Z1131⟩,⟨(R u103 Z2016 103),(R (R Z5010 u12 12) u76 76),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2681,Z5975,Z2681,Z2681⟩⟩,⟨⟨(R u103 Z341 103),Z3639,(R Z7731 u64 64),(R u103 Z341 103)⟩,⟨Z1369,Z4568,Z1369,Z1369⟩,⟨Z2209,Z5306,Z2209,Z2209⟩,⟨Z2822,(R (R Z6404 u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨(R Z560 u76 76),Z3849,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1564 29),(R (R Z4746 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z5476,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3016,(R Z6688 u64 64),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3245,(R (R Z7116 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z989,(R (R Z4103 u12 12) u76 76),Z989,Z989⟩,⟨(R u104 Z1856 104),(R (R Z4952 u12 12) u76 76),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2554 113),Z5738,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,Z3489,(R Z7617 u64 64),Z194⟩,⟨(R Z1173 u24 24),Z4367,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u104 Z2068 104),(R (R Z5037 u12 12) u76 76),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2743,(R (R Z6056 u24 24) u88 88),Z2743,Z2743⟩⟩,⟨⟨(R u80 Z384 80),Z3679,(R Z7795 u64 64),(R u80 Z384 80)⟩,⟨Z1406,Z4616,Z1406,Z1406⟩,⟨Z2235,Z5341,Z2235,Z2235⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z6473 u24 24) u88 88),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z3879,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4798,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2386 45),Z5527,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3038,(R (R Z6806 u24 24) u88 88),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z3303 124),Z7313,(R u65 Z66 65)⟩,⟨Z1024,Z4211,Z1024,Z1024⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z4970 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2591 49),Z5788,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 Z275 78),Z3530,(R (R Z7647 u24 24) u88 88),(R u78 Z275 78)⟩,⟨(R u93 Z1293 93),Z4444,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z5198,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2770,(R (R Z6188 u24 24) u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z447 65),Z3759,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1444,Z4679,Z1444,Z1444⟩,⟨(R (R Z2268 u12 12) u60 60),Z5371,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u113 Z2939 113),Z6533,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3996,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,Z4827,Z1737,Z1737⟩,⟨(R (R Z2458 u16 16) u64 64),Z5577,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u124 Z3088 124),Z6832,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3328,(R (R Z7502 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),Z4262,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1963 104),(R (R Z4990 u12 12) u76 76),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2651,Z5846,Z2651,Z2651⟩⟩,⟨⟨Z302,Z3591,(R (R Z7675 u24 24) u88 88),Z302⟩,⟨Z1341,Z4531,Z1341,Z1341⟩,⟨Z2176,Z5259,Z2176,Z2176⟩,⟨Z2787,Z6268,Z2787,Z2787⟩⟩,⟨⟨Z512,Z3799,Z512,Z512⟩,⟨(R u29 Z1477 29),Z4716,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z5413,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z2976 124),Z6596,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z922,(R (R Z4062 u12 12) u76 76),Z922,Z922⟩,⟨(R Z1791 u39 39),Z4885,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2505 49),Z5615,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u124 Z3104 124),Z6867,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3208 u94 94),Z7055,(R u65 Z21 65)⟩,⟨Z969,(R (R Z4085 u12 12) u76 76),Z969,Z969⟩,⟨Z1838,(R (R Z4938 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u49 Z2526 49),Z5698,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3399,(R (R Z7567 u24 24) u88 88),(R Z166 u12 12)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4327,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u103 Z2029 103),(R (R Z5015 u12 12) u76 76),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2694 49),Z5988,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3647,Z7738,(R u103 Z345 103)⟩,⟨Z1376,Z4588,Z1376,Z1376⟩,⟨Z2217,Z5314,Z2217,Z2217⟩,⟨(R u103 Z2829 103),Z6424,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3855,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),Z4770,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2337 45),Z5489,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3021 u60 60),Z6704,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3261 u95 95),(R Z7157 u64 64),(R u1 Z38 1)⟩,⟨Z997,(R (R Z4107 u12 12) u76 76),Z997,Z997⟩,⟨Z1860,(R (R Z4956 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u113 Z2558 113),Z5748,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3498,(R (R Z7633 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1193,Z4375,Z1193,Z1193⟩,⟨(R u104 Z2073 104),(R (R Z5042 u12 12) u76 76),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2748,Z6092,Z2748,Z2748⟩⟩,⟨⟨(R u104 Z392 104),Z3716,(R Z7847 u64 64),(R u104 Z392 104)⟩,⟨(R Z1411 u95 95),Z4651,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2239,Z5348,Z2239,Z2239⟩,⟨(R u104 Z2872 104),(R (R Z6488 u24 24) u88 88),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u80 Z759 80),Z3883,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4804,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2409 109),Z5537,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3044,(R (R Z6818 u24 24) u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3314,Z7323,(R u65 Z70 65)⟩,⟨Z1031,Z4228,Z1031,Z1031⟩,⟨Z1942,(R (R Z4975 u12 12) u76 76),Z1942,Z1942⟩,⟨(R u113 Z2605 113),Z5801,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3536,(R (R Z7654 u24 24) u88 88),(R u78 Z282 78)⟩,⟨Z1309,Z4452,Z1309,Z1309⟩,⟨Z2150,Z5211,Z2150,Z2150⟩,⟨Z2775,Z6208,Z2775,Z2775⟩⟩,⟨⟨Z469,Z3763,Z469,Z469⟩,⟨(R u124 Z1452 124),Z4691,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2274 124),Z5377,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2953,Z6548,Z2953,Z2953⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4024,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,Z4849,Z1755,Z1755⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5588,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R u124 Z3092 124),Z6841,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3337,(R (R Z7507 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z4273,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,(R (R Z4995 u12 12) u76 76),Z1969,Z1969⟩,⟨(R u124 Z2659 124),Z5856,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z317,Z3613,(R (R (R Z7681 u24 24) u64 64) u88 88),Z317⟩,⟨Z1348,Z4539,Z1348,Z1348⟩,⟨Z2182,Z5279,Z2182,Z2182⟩,⟨Z2794,Z6284,Z2794,Z2794⟩⟩,⟨⟨Z531,Z3818,Z531,Z531⟩,⟨(R u93 Z1497 93),Z4732,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z5429,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2984 124),Z6636,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z927,(R (R Z4068 u12 12) u76 76),Z927,Z927⟩,⟨Z1800,Z4903,Z1800,Z1800⟩,⟨(R u113 Z2509 113),Z5633,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6882 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3175,(R (R Z6972 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z932,(R (R Z4073 u12 12) u76 76),Z932,Z932⟩,⟨Z1815,(R (R Z4925 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u113 Z2514 113),Z5645,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z128 65),Z3355,Z7512,(R u65 Z128 65)⟩,⟨(R Z1116 u24 24),Z4292,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z5001 u12 12) u76 76),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u124 Z2668 124),Z5868,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z329,Z3618,(R Z7696 u64 64),Z329⟩,⟨(R Z1356 u94 94),Z4551,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2187,Z5297,Z2187,Z2187⟩,⟨Z2815,Z6368,Z2815,Z2815⟩⟩,⟨⟨Z551,Z3827,Z551,Z551⟩,⟨(R u29 Z1505 29),(R (R Z4738 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2320 109),Z5438,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2989,(R Z6652 u64 64),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3232 u64 64),(R (R Z7107 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z980,(R (R Z4095 u12 12) u76 76),Z980,Z980⟩,⟨Z1848,(R (R Z4943 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u49 Z2531 49),Z5715,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z186,Z3430,(R (R Z7573 u24 24) u88 88),Z186⟩,⟨Z1161,Z4347,Z1161,Z1161⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R Z5022 u12 12) u76 76),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u113 Z2720 113),Z6004,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3665,(R Z7758 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨Z1386,Z4602,Z1386,Z1386⟩,⟨Z2223,Z5325,Z2223,Z2223⟩,⟨Z2835,Z6444,Z2835,Z2835⟩⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z3868,(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R (R Z1629 u16 16) u64 64),Z4782,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5502,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 Z3030 124),(R (R Z6752 u24 24) u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3294,(R (R Z7232 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z1005,(R (R Z4118 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1871,(R (R Z4962 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u49 Z2578 49),Z5774,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z247,Z3506,(R (R Z7639 u24 24) u88 88),Z247⟩,⟨(R Z1200 u95 95),Z4396,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2083,(R (R Z5049 u12 12) u76 76),Z2083,Z2083⟩,⟨Z2754,Z6148,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z420 1),Z3729,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1418,Z4660,Z1418,Z1418⟩,⟨Z2244,Z5358,Z2244,Z2244⟩,⟨(R Z2888 u88 88),Z6508,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u80 Z811 80),(R (R Z3974 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1723,Z4815,Z1723,Z1723⟩,⟨(R u109 Z2421 109),Z5557,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 Z3081 124),(R (R Z6824 u24 24) u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3321,(R (R (R Z7342 u24 24) u64 64) u88 88),(R u1 Z90 1)⟩,⟨(R Z1040 u88 88),Z4240,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1948 u40 40),(R (R Z4981 u12 12) u76 76),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2616 113),Z5807,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z289,Z3566,(R (R Z7668 u24 24) u88 88),Z289⟩,⟨Z1327,Z4470,Z1327,Z1327⟩,⟨Z2158,Z5237,Z2158,Z2158⟩,⟨Z2780,(R Z6232 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u78 Z492 78),Z3771,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u29 Z1469 29),Z4696,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),Z5385,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2967 u60 60),(R Z6565 u64 64),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z900,Z4048,Z900,Z900⟩,⟨Z1761,Z4858,Z1761,Z1761⟩,⟨(R u104 (R u80 Z2481 80) 104),Z5599,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨(R u124 Z3097 124),Z6850,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3181 u64 64),(R (R Z6977 u24 24) u88 88),(R u1 Z10 1)⟩,⟨Z941,(R (R Z4077 u12 12) u76 76),Z941,Z941⟩,⟨Z1822,(R (R Z4930 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2518 113),Z5661,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z141,Z3382,(R Z7538 u64 64),Z141⟩,⟨(R Z1121 u24 24),Z4300,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R (R Z5006 u12 12) u76 76),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u124 Z2672 124),Z5960,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u103 Z335 103),Z3633,(R Z7722 u64 64),(R u103 Z335 103)⟩,⟨Z1364,Z4564,Z1364,Z1364⟩,⟨Z2198,Z5302,Z2198,Z2198⟩,⟨(R u103 Z2819 103),Z6396,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z557,Z3843,Z557,Z557⟩,⟨(R u29 Z1555 29),(R (R Z4742 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5457,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2999,Z6668,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3237,(R (R Z7112 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z985,(R (R Z4100 u12 12) u76 76),Z985,Z985⟩,⟨Z1853,(R (R Z4948 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u113 Z2551 113),Z5724,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3464,Z7588,(R Z191 u76 76)⟩,⟨(R Z1170 u24 24),Z4356,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R (R Z5027 u12 12) u76 76),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2736,Z6020,Z2736,Z2736⟩⟩,⟨⟨Z380,Z3674,(R Z7781 u64 64),Z380⟩,⟨Z1400,Z4608,Z1400,Z1400⟩,⟨Z2230,Z5330,Z2230,Z2230⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6460 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z745 u16 16),Z3876,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u80 Z1651 80),Z4788,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2382,Z5510,Z2382,Z2382⟩,⟨(R u124 Z3034 124),Z6799,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3299,Z7273,(R u65 Z63 65)⟩,⟨Z1018,Z4199,Z1018,Z1018⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z4967 u12 12) u76 76),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2588 49),Z5779,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z263,Z3525,(R (R Z7643 u24 24) u88 88),Z263⟩,⟨(R u93 Z1286 93),Z4408,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R (R Z5056 u12 12) u76 76),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2764,Z6172,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z440 65),Z3741,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1440,Z4672,Z1440,Z1440⟩,⟨(R (R Z2265 u12 12) u60 60),Z5366,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u113 Z2928 113),Z6524,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z3991,(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨Z1734,Z4824,Z1734,Z1734⟩,⟨Z2435,Z5572,Z2435,Z2435⟩,⟨(R u124 Z3085 124),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3325,(R (R Z7489 u24 24) u88 88),(R u1 Z100 1)⟩,⟨(R u29 Z1050 29),Z4252,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1960,(R (R Z4986 u12 12) u76 76),Z1960,Z1960⟩,⟨Z2647,Z5841,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z293 78),Z3582,(R (R (R Z7672 u24 24) u64 64) u88 88),(R u78 Z293 78)⟩,⟨Z1335,Z4519,Z1335,Z1335⟩,⟨Z2171,Z5253,Z2171,Z2171⟩,⟨Z2784,Z6252,Z2784,Z2784⟩⟩,⟨⟨(R u78 Z504 78),Z3794,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1474 29),Z4708,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),Z5403,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2972 u60 60),Z6580,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z908,(R (R Z4057 u12 12) u76 76),Z908,Z908⟩,⟨(R Z1786 u39 39),Z4874,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2496 49),Z5611,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u124 Z3101 124),Z6863,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3205,(R Z6991 u64 64),(R u1 Z18 1)⟩,⟨Z962,(R (R Z4082 u12 12) u76 76),Z962,Z962⟩,⟨Z1832,(R (R Z4935 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u49 Z2523 49),Z5679,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3393,(R Z7560 u64 64),(R Z162 u12 12)⟩,⟨Z1140,Z4312,Z1140,Z1140⟩,⟨(R u103 Z2019 103),(R (R Z5011 u12 12) u76 76),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2682 49),Z5976,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3641,Z7734,(R u103 Z342 103)⟩,⟨Z1370,Z4576,Z1370,Z1370⟩,⟨Z2210,Z5308,Z2210,Z2210⟩,⟨(R u103 Z2823 103),Z6408,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z561 u76 76),Z3850,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1565 29),(R (R Z4747 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2332 45),Z5477,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3017,Z6692,Z3017,Z3017⟩⟩⟩,⟨⟨⟨Z35,Z3258,(R (R (R Z7117 u24 24) u64 64) u88 88),Z35⟩,⟨Z991,(R (R Z4104 u12 12) u76 76),Z991,Z991⟩,⟨(R u104 Z1857 104),(R (R Z4953 u12 12) u76 76),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2555 113),Z5743,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3493,(R Z7622 u64 64),(R u1 Z195 1)⟩,⟨Z1186,Z4368,Z1186,Z1186⟩,⟨(R u104 Z2069 104),(R (R Z5038 u12 12) u76 76),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2745,Z6060,Z2745,Z2745⟩⟩,⟨⟨(R u104 Z386 104),Z3708,(R Z7826 u64 64),(R u104 Z386 104)⟩,⟨(R Z1407 u95 95),Z4618,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨Z2236,Z5342,Z2236,Z2236⟩,⟨Z2868,(R (R Z6476 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z750,Z3880,Z750,Z750⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4799,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2394 45),Z5531,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3041,Z6807,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3305,Z7318,(R u65 Z67 65)⟩,⟨Z1025,Z4212,Z1025,Z1025⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z4972 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2602 113),Z5796,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z276,Z3531,(R (R Z7650 u24 24) u88 88),Z276⟩,⟨(R u93 Z1299 93),Z4448,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,Z5203,Z2133,Z2133⟩,⟨Z2771,Z6192,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z452 65),Z3760,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u124 Z1446 124),Z4680,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2269,Z5373,Z2269,Z2269⟩,⟨Z2942,Z6536,Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4015,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1749,Z4838,Z1749,Z1749⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5579,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u124 Z3089 124),Z6836,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3331,(R (R Z7503 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),Z4266,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1964 104),(R (R Z4991 u12 12) u76 76),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R Z2652 u60 60),Z5848,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z305,Z3594,(R (R Z7676 u24 24) u88 88),Z305⟩,⟨Z1342,Z4534,Z1342,Z1342⟩,⟨Z2177,Z5263,Z2177,Z2177⟩,⟨Z2789,Z6272,Z2789,Z2789⟩⟩,⟨⟨Z524,Z3800,Z524,Z524⟩,⟨(R u29 Z1483 29),Z4718,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2310 45),Z5414,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2978,(R Z6597 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z923,(R (R Z4063 u12 12) u76 76),Z923,Z923⟩,⟨(R u103 Z1796 103),Z4887,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2506 113),Z5616,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3105,(R Z6868 u64 64),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3209 u94 94),(R (R Z7056 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z970,(R (R Z4086 u12 12) u76 76),Z970,Z970⟩,⟨(R Z1843 u40 40),(R (R Z4939 u12 12) u76 76),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2527 49),Z5700,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3405,(R (R Z7568 u24 24) u88 88),(R Z167 u12 12)⟩,⟨(R Z1146 u94 94),Z4332,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5016 u12 12) u76 76),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u113 Z2708 113),Z5992,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3649,Z7739,(R u103 Z346 103)⟩,⟨Z1380,Z4595,Z1380,Z1380⟩,⟨Z2218,Z5316,Z2218,Z2218⟩,⟨(R u103 Z2830 103),Z6428,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3856,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1569 29),Z4771,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2358 109),Z5494,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3023 u60 60),(R Z6708 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3263 u95 95),(R Z7166 u64 64),(R u1 Z39 1)⟩,⟨Z998,(R (R Z4108 u12 12) u76 76),Z998,Z998⟩,⟨(R u104 Z1861 104),(R (R Z4957 u12 12) u76 76),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2574,Z5752,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z226 65),Z3500,(R (R Z7634 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R (R Z1195 u88 88) u95 95),Z4378,(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨(R u104 Z2074 104),(R (R Z5043 u12 12) u76 76),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2749,Z6108,Z2749,Z2749⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3718,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨(R Z1412 u95 95),Z4652,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2240,Z5350,Z2240,Z2240⟩,⟨(R u104 Z2874 104),(R (R (R Z6489 u24 24) u64 64) u88 88),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R (R Z776 u77 77) u95 95),Z3884,(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4809,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5540,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3045,(R (R Z6819 u24 24) u88 88),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,(R (R Z7334 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R Z1036 u88 88),Z4231,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1943,(R (R Z4977 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u113 Z2612 113),Z5802,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z3540,(R (R Z7655 u24 24) u88 88),Z283⟩,⟨Z1316,Z4454,Z1316,Z1316⟩,⟨Z2151,Z5217,Z2151,Z2151⟩,⟨Z2776,Z6212,Z2776,Z2776⟩⟩,⟨⟨Z479,Z3764,Z479,Z479⟩,⟨(R u124 Z1454 124),Z4692,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 Z2276 124),Z5378,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z2963,Z6552,Z2963,Z2963⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4027,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,Z4850,Z1756,Z1756⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5592,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R u124 Z3093 124),Z6842,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3339,(R (R Z7508 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1091,Z4275,Z1091,Z1091⟩,⟨Z1975,(R (R Z4996 u12 12) u76 76),Z1975,Z1975⟩,⟨(R u124 Z2662 124),Z5858,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z321,Z3614,(R (R (R Z7684 u24 24) u64 64) u88 88),Z321⟩,⟨Z1349,Z4540,Z1349,Z1349⟩,⟨Z2183,Z5284,Z2183,Z2183⟩,⟨Z2796,Z6288,Z2796,Z2796⟩⟩,⟨⟨(R Z533 u12 12),Z3820,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95),(R (R Z4734 u12 12) u76 76),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95)⟩,⟨(R u109 Z2315 109),Z5430,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2985 124),Z6640,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z928,(R (R Z4069 u12 12) u76 76),Z928,Z928⟩,⟨(R u103 Z1808 103),(R (R Z4921 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2510 113),Z5638,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6947 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3176,(R (R Z6973 u24 24) u88 88),(R u1 Z6 1)⟩,⟨Z933,(R (R Z4074 u12 12) u76 76),Z933,Z933⟩,⟨Z1818,(R (R Z4926 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2515 113),Z5646,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3357,(R Z7521 u64 64),(R u65 Z129 65)⟩,⟨(R Z1117 u24 24),Z4294,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z5002 u12 12) u76 76),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u124 Z2669 124),Z5871,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u103 Z330 103),Z3619,Z7698,(R u103 Z330 103)⟩,⟨(R Z1358 u94 94),Z4552,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2188,Z5298,Z2188,Z2188⟩,⟨(R u103 Z2816 103),Z6376,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z554,Z3829,Z554,Z554⟩,⟨(R u29 Z1507 29),(R (R Z4739 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2322 109),Z5441,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2990,Z6656,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3233 u64 64),(R (R Z7108 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z981,(R (R Z4096 u12 12) u76 76),Z981,Z981⟩,⟨(R u104 Z1849 104),(R (R Z4945 u12 12) u76 76),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2532 49),Z5718,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3460,(R (R (R Z7577 u24 24) u64 64) u88 88),(R Z188 u76 76)⟩,⟨Z1164,Z4348,Z1164,Z1164⟩,⟨(R u104 (R u103 Z2062 103) 104),(R (R Z5023 u12 12) u76 76),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u113 Z2726 113),Z6008,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3668,(R Z7762 u64 64),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1388,Z4603,Z1388,Z1388⟩,⟨Z2224,Z5327,Z2224,Z2224⟩,⟨Z2840,(R Z6448 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z724,Z3873,Z724,Z724⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z4783,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2363 109),Z5504,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 Z3031 124),Z6766,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3295 124),(R (R Z7233 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z1009,(R (R Z4119 u12 12) u76 76),Z1009,Z1009⟩,⟨(R u45 Z1879 45),(R (R Z4964 u12 12) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2579 49),Z5775,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z251,Z3512,(R (R Z7640 u24 24) u88 88),Z251⟩,⟨Z1254,Z4399,Z1254,Z1254⟩,⟨(R u45 Z2084 45),(R (R Z5050 u12 12) u76 76),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2756,Z6152,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z421 1),Z3733,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1424,Z4667,Z1424,Z1424⟩,⟨Z2247,Z5361,Z2247,Z2247⟩,⟨(R u49 Z2895 49),Z6512,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z3976 u12 12) u76 76),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1729,Z4816,Z1729,Z1729⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5558,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u124 Z3082 124),(R (R Z6825 u24 24) u88 88),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3322,(R Z7352 u64 64),(R u1 Z91 1)⟩,⟨(R Z1041 u88 88),Z4247,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1950 u40 40),(R (R Z4982 u12 12) u76 76),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2617 113),Z5809,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z290 78),Z3572,(R (R Z7669 u24 24) u88 88),(R u78 Z290 78)⟩,⟨Z1328,Z4472,Z1328,Z1328⟩,⟨Z2159,Z5242,Z2159,Z2159⟩,⟨Z2781,Z6240,Z2781,Z2781⟩⟩,⟨⟨Z495,Z3773,Z495,Z495⟩,⟨(R u29 Z1470 29),Z4704,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),Z5397,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2968 u60 60),(R Z6567 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z901,(R (R Z4054 u12 12) u76 76),Z901,Z901⟩,⟨Z1762,Z4862,Z1762,Z1762⟩,⟨(R u49 Z2490 49),Z5603,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u124 Z3098 124),Z6851,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3182 u64 64),(R (R Z6978 u24 24) u88 88),(R u1 Z11 1)⟩,⟨Z958,(R (R Z4078 u12 12) u76 76),Z958,Z958⟩,⟨Z1826,(R (R Z4931 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2520 113),Z5668,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z147,Z3385,Z7550,Z147⟩,⟨Z1127,Z4306,Z1127,Z1127⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z5007 u12 12) u76 76),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u124 Z2674 124),Z5964,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u103 Z336 103),Z3635,(R Z7726 u64 64),(R u103 Z336 103)⟩,⟨Z1367,Z4565,Z1367,Z1367⟩,⟨Z2199,Z5303,Z2199,Z2199⟩,⟨Z2820,(R Z6400 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z558,Z3847,Z558,Z558⟩,⟨(R u29 Z1556 29),(R (R Z4744 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,Z5459,Z2329,Z2329⟩,⟨Z3011,(R Z6672 u64 64),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3242,(R (R Z7113 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z986,(R (R Z4101 u12 12) u76 76),Z986,Z986⟩,⟨Z1854,(R (R Z4950 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u113 Z2552 113),Z5733,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3465,(R Z7596 u64 64),(R Z192 u76 76)⟩,⟨(R Z1171 u24 24),Z4364,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z5028 u12 12) u76 76),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨Z2737,Z6024,Z2737,Z2737⟩⟩,⟨⟨(R u80 Z381 80),Z3675,(R Z7786 u64 64),(R u80 Z381 80)⟩,⟨Z1401,Z4614,Z1401,Z1401⟩,⟨Z2231,Z5335,Z2231,Z2231⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z6468 u24 24) u88 88),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),Z3877,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u95 95),Z4795,(R (R (R Z1654 u88 88) u94 94) u95 95),(R (R (R Z1654 u88 88) u94 94) u95 95)⟩,⟨(R u45 Z2383 45),Z5516,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3035 124),Z6800,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3301 124),(R Z7286 u64 64),(R u65 Z64 65)⟩,⟨Z1019,Z4206,Z1019,Z1019⟩,⟨(R u109 Z1905 109),(R (R Z4968 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2589 49),Z5784,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z266,Z3527,(R (R Z7645 u24 24) u88 88),Z266⟩,⟨(R u93 Z1287 93),Z4416,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z5195,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2768,Z6180,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z441 65),Z3756,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1441,Z4675,Z1441,Z1441⟩,⟨(R (R Z2266 u12 12) u60 60),Z5368,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u113 Z2933 113),Z6528,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3992,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z4825,Z1735,Z1735⟩,⟨(R (R Z2456 u40 40) u64 64),Z5575,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u124 Z3086 124),Z6829,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3326,(R Z7500 u64 64),(R u1 Z101 1)⟩,⟨(R u29 Z1056 29),Z4254,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u104 Z1961 104),(R (R Z4987 u12 12) u76 76),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z2649 u60 60),Z5842,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z296,Z3585,(R (R Z7673 u24 24) u88 88),Z296⟩,⟨Z1336,Z4520,Z1336,Z1336⟩,⟨Z2172,Z5256,Z2172,Z2172⟩,⟨Z2785,Z6256,Z2785,Z2785⟩⟩,⟨⟨Z505,Z3795,Z505,Z505⟩,⟨(R u29 Z1475 29),Z4713,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2304 45),Z5408,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z2973 124),Z6584,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z920,(R (R Z4058 u12 12) u76 76),Z920,Z920⟩,⟨(R Z1788 u39 39),Z4875,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2497 49),Z5612,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u124 Z3102 124),Z6864,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3206 u94 94),(R Z7021 u64 64),(R u65 Z19 65)⟩,⟨Z967,(R (R Z4083 u12 12) u76 76),Z967,Z967⟩,⟨Z1833,(R (R Z4936 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2524 49),Z5688,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z164,Z3395,(R Z7563 u64 64),Z164⟩,⟨(R (R Z1142 u88 88) u94 94),Z4314,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u103 Z2021 103),(R (R Z5012 u12 12) u76 76),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2687 49),Z5980,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z343,Z3642,Z7735,Z343⟩,⟨Z1374,Z4584,Z1374,Z1374⟩,⟨Z2211,Z5312,Z2211,Z2211⟩,⟨(R u103 Z2827 103),Z6412,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z562 u76 76),Z3852,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1566 29),(R (R Z4749 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),Z5479,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3018,Z6696,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3259 u95 95),(R Z7127 u64 64),(R u1 Z36 1)⟩,⟨Z992,(R (R Z4105 u12 12) u76 76),Z992,Z992⟩,⟨Z1858,(R (R Z4954 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u113 Z2556 113),Z5745,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3495,(R Z7626 u64 64),(R u1 Z206 1)⟩,⟨Z1187,Z4372,Z1187,Z1187⟩,⟨(R u104 Z2070 104),(R (R Z5040 u12 12) u76 76),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2746,Z6076,Z2746,Z2746⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3710,(R Z7831 u64 64),(R u104 (R u80 Z388 80) 104)⟩,⟨(R Z1408 u95 95),Z4619,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2237,Z5346,Z2237,Z2237⟩,⟨(R u104 Z2869 104),(R (R Z6480 u24 24) u88 88),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u80 Z755 80),Z3881,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4801,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2395 45),Z5532,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3042,Z6809,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3307 124),(R Z7319 u64 64),(R u65 Z68 65)⟩,⟨Z1029,Z4219,Z1029,Z1029⟩,⟨Z1924,(R (R Z4973 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u113 Z2603 113),Z5797,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z277,Z3533,(R (R (R Z7651 u24 24) u64 64) u88 88),Z277⟩,⟨Z1304,Z4450,Z1304,Z1304⟩,⟨Z2136,Z5204,Z2136,Z2136⟩,⟨Z2773,Z6196,Z2773,Z2773⟩⟩,⟨⟨(R Z455 u77 77),Z3761,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u124 Z1448 124),Z4687,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2270,Z5375,Z2270,Z2270⟩,⟨Z2946,Z6541,Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4016,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1750,Z4842,Z1750,Z1750⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5580,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u124 Z3090 124),(R Z6838 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3333,(R (R Z7505 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),Z4268,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1966 104),(R (R Z4992 u12 12) u76 76),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2653 u60 60),Z5852,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z308,Z3595,(R (R (R Z7677 u24 24) u64 64) u88 88),Z308⟩,⟨Z1343,Z4535,Z1343,Z1343⟩,⟨Z2178,Z5266,Z2178,Z2178⟩,⟨Z2791,Z6276,Z2791,Z2791⟩⟩,⟨⟨Z525,Z3811,Z525,Z525⟩,⟨(R u93 Z1493 93),Z4720,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z5422,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2979,(R Z6600 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z924,(R (R Z4064 u12 12) u76 76),Z924,Z924⟩,⟨(R u103 Z1797 103),Z4888,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2507 113),Z5619,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6873 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3211,(R (R Z7083 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z971,(R (R Z4087 u12 12) u76 76),Z971,Z971⟩,⟨(R u104 Z1845 104),(R (R Z4940 u12 12) u76 76),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2528 49),Z5701,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z177,Z3417,(R (R Z7569 u24 24) u88 88),Z177⟩,⟨(R (R Z1147 u88 88) u94 94),Z4336,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5017 u12 12) u76 76),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u113 Z2713 113),Z5996,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z347,Z3651,(R Z7740 u64 64),Z347⟩,⟨Z1381,Z4596,Z1381,Z1381⟩,⟨Z2219,Z5317,Z2219,Z2219⟩,⟨Z2831,Z6432,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3857,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1606,Z4773,Z1606,Z1606⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5495,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 Z3026 124),(R Z6712 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3291 124),(R (R Z7203 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z999,(R (R Z4114 u12 12) u76 76),Z999,Z999⟩,⟨(R u104 Z1862 104),(R (R Z4959 u12 12) u76 76),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2575,Z5768,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3501,(R (R Z7636 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R (R Z1196 u88 88) u95 95),Z4380,(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨(R u104 Z2075 104),(R (R Z5045 u12 12) u76 76),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2750,Z6116,Z2750,Z2750⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3719,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1413,Z4653,Z1413,Z1413⟩,⟨Z2241,Z5351,Z2241,Z2241⟩,⟨(R u104 Z2878 104),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),Z3885,(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4811,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2411 109),Z5541,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3051,(R (R Z6820 u24 24) u88 88),Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z87,Z3318,(R (R Z7336 u24 24) u88 88),Z87⟩,⟨(R Z1037 u88 88),Z4232,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1945 u40 40),(R (R Z4978 u12 12) u76 76),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2613 113),Z5803,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,Z3542,(R (R Z7657 u24 24) u88 88),Z285⟩,⟨Z1321,Z4456,Z1321,Z1321⟩,⟨Z2152,Z5224,Z2152,Z2152⟩,⟨Z2777,Z6216,Z2777,Z2777⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3765,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u124 Z1457 124),Z4693,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 Z2280 124),Z5380,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z2964,Z6556,Z2964,Z2964⟩⟩,⟨⟨Z883,Z4035,Z883,Z883⟩,⟨Z1758,Z4852,Z1758,Z1758⟩,⟨(R u104 Z2478 104),Z5593,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨(R u124 Z3094 124),Z6845,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3341,(R (R Z7509 u24 24) u88 88),(R u65 Z125 65)⟩,⟨Z1095,Z4276,Z1095,Z1095⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z4997 u12 12) u76 76),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u124 Z2663 124),Z5859,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z322 u39 39),Z3615,(R (R (R Z7686 u24 24) u64 64) u88 88),(R Z322 u39 39)⟩,⟨Z1353,Z4546,Z1353,Z1353⟩,⟨Z2184,Z5293,Z2184,Z2184⟩,⟨Z2802,(R Z6291 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R Z536 u12 12),Z3821,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1501 29),(R (R Z4735 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2316 109),Z5433,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z2986 124),Z6644,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z929,(R (R Z4070 u12 12) u76 76),Z929,Z929⟩,⟨(R u103 Z1809 103),(R (R Z4922 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2511 113),Z5641,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6958 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3179 u64 64),(R (R Z6975 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z934,(R (R Z4075 u12 12) u76 76),Z934,Z934⟩,⟨Z1820,(R (R Z4927 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u113 Z2516 113),Z5654,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3359,Z7522,(R u65 Z130 65)⟩,⟨(R Z1118 u24 24),Z4296,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R Z5003 u12 12) u76 76),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2670,Z5930,Z2670,Z2670⟩⟩,⟨⟨Z332,Z3620,(R Z7704 u64 64),Z332⟩,⟨(R Z1359 u94 94),Z4556,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2189,Z5299,Z2189,Z2189⟩,⟨Z2817,Z6384,Z2817,Z2817⟩⟩,⟨⟨Z555,Z3830,Z555,Z555⟩,⟨(R u29 Z1509 29),(R (R Z4740 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2323 109),Z5443,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2991,Z6660,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3234 u64 64),(R (R Z7109 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z983,(R (R Z4098 u12 12) u76 76),Z983,Z983⟩,⟨(R u104 Z1850 104),(R (R Z4946 u12 12) u76 76),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2549 113),Z5720,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3462,Z7578,(R Z189 u76 76)⟩,⟨Z1167,Z4352,Z1167,Z1167⟩,⟨(R u104 (R u103 Z2063 103) 104),(R (R Z5024 u12 12) u76 76),(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2731,Z6012,Z2731,Z2731⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3671,(R Z7767 u64 64),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1394,Z4604,Z1394,Z1394⟩,⟨Z2225,Z5328,Z2225,Z2225⟩,⟨Z2841,(R (R Z6452 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z741,Z3874,Z741,Z741⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z4785,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5505,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u124 Z3032 124),Z6770,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3296 124),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u1 Z45 1)⟩,⟨(R Z1014 u24 24),(R (R Z4120 u12 12) u76 76),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u45 Z1880 45),(R (R Z4965 u12 12) u76 76),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2586 49),Z5777,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z259,Z3517,(R (R Z7641 u24 24) u88 88),Z259⟩,⟨(R u29 Z1255 29),Z4404,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2090 45),(R (R Z5052 u12 12) u76 76),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2757,Z6160,Z2757,Z2757⟩⟩,⟨⟨Z429,Z3735,Z429,Z429⟩,⟨(R Z1435 u60 60),Z4668,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2253,Z5363,Z2253,Z2253⟩,⟨(R u113 Z2921 113),Z6516,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z3983,(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1730,Z4817,Z1730,Z1730⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5567,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u124 Z3083 124),(R (R Z6826 u24 24) u88 88),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3323,(R Z7361 u64 64),(R u1 Z92 1)⟩,⟨Z1042,Z4248,Z1042,Z1042⟩,⟨(R u104 Z1951 104),(R (R Z4984 u12 12) u76 76),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2626,Z5813,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z291 78),Z3575,(R (R Z7670 u24 24) u88 88),(R u78 Z291 78)⟩,⟨Z1329,Z4476,Z1329,Z1329⟩,⟨Z2161,Z5243,Z2161,Z2161⟩,⟨Z2782,Z6244,Z2782,Z2782⟩⟩,⟨⟨(R u78 Z502 78),Z3774,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1471 29),Z4706,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2300 45),Z5398,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2969 u60 60),(R Z6568 u64 64),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z906,(R (R Z4055 u12 12) u76 76),Z906,Z906⟩,⟨Z1763,Z4869,Z1763,Z1763⟩,⟨(R u49 Z2492 49),Z5608,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u124 Z3099 124),Z6853,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3183,(R (R Z6979 u24 24) u88 88),(R u1 Z15 1)⟩,⟨Z959,(R (R Z4079 u12 12) u76 76),Z959,Z959⟩,⟨Z1827,(R (R Z4932 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2521 113),Z5671,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z148,Z3390,(R Z7551 u64 64),Z148⟩,⟨Z1128,Z4308,Z1128,Z1128⟩,⟨(R u103 Z2015 103),(R (R Z5008 u12 12) u76 76),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2677,Z5968,Z2677,Z2677⟩⟩,⟨⟨Z340,Z3637,(R Z7729 u64 64),Z340⟩,⟨Z1368,Z4567,Z1368,Z1368⟩,⟨Z2205,Z5305,Z2205,Z2205⟩,⟨(R u103 Z2821 103),(R (R Z6401 u24 24) u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z559 u76 76),Z3848,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1557 29),(R (R Z4745 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),Z5463,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3012,Z6680,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3243,(R (R Z7115 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z988,(R (R Z4102 u12 12) u76 76),Z988,Z988⟩,⟨(R u104 Z1855 104),(R (R Z4951 u12 12) u76 76),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2553 113),Z5734,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3488,(R Z7604 u64 64),(R Z193 u76 76)⟩,⟨(R Z1172 u24 24),Z4366,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u104 Z2067 104),(R (R Z5036 u12 12) u76 76),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2742,(R Z6028 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u104 Z383 104),Z3677,(R Z7790 u64 64),(R u104 Z383 104)⟩,⟨Z1402,Z4615,Z1402,Z1402⟩,⟨Z2232,Z5340,Z2232,Z2232⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z6472 u24 24) u88 88),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z3878,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1659,Z4797,Z1659,Z1659⟩,⟨(R u45 Z2385 45),Z5521,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3037,(R Z6805 u64 64),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3302 124),(R (R Z7308 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z1023,Z4210,Z1023,Z1023⟩,⟨(R u109 Z1906 109),(R (R Z4969 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2590 49),Z5785,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3528,(R (R Z7646 u24 24) u88 88),(R Z272 u14 14)⟩,⟨(R u93 Z1292 93),Z4420,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z5197,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2769,Z6184,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z446 65),Z3758,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1443 124),Z4676,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5369,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u113 Z2934 113),(R Z6532 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3995,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z4826,Z1736,Z1736⟩,⟨(R (R Z2457 u16 16) u40 40),Z5576,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u124 Z3087 124),Z6830,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3327,(R (R Z7501 u24 24) u88 88),(R u1 Z102 1)⟩,⟨Z1065,Z4256,Z1065,Z1065⟩,⟨(R u104 Z1962 104),(R (R Z4989 u12 12) u76 76),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z2650 u60 60),Z5843,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z300,Z3589,(R (R Z7674 u24 24) u88 88),Z300⟩,⟨Z1337,Z4527,Z1337,Z1337⟩,⟨Z2175,Z5257,Z2175,Z2175⟩,⟨Z2786,Z6260,Z2786,Z2786⟩⟩,⟨⟨(R Z509 u76 76),Z3797,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1476 29),Z4715,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2305 45),Z5411,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z2975 124),Z6592,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z921,(R (R Z4060 u12 12) u76 76),Z921,Z921⟩,⟨Z1789,Z4883,Z1789,Z1789⟩,⟨(R u49 Z2502 49),Z5613,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u124 Z3103 124),Z6866,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3207 u94 94),(R (R Z7041 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z968,(R (R Z4084 u12 12) u76 76),Z968,Z968⟩,⟨Z1834,(R (R Z4937 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2525 49),Z5696,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3397,(R Z7565 u64 64),(R Z165 u12 12)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4318,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u103 Z2022 103),(R (R Z5014 u12 12) u76 76),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2693 49),(R (R Z5984 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3644,Z7736,(R u103 Z344 103)⟩,⟨Z1375,Z4585,Z1375,Z1375⟩,⟨Z2212,Z5313,Z2212,Z2212⟩,⟨Z2828,Z6416,Z2828,Z2828⟩⟩,⟨⟨(R Z563 u76 76),Z3854,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1567 29),(R (R Z4750 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2335 45),Z5480,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3020 u60 60),(R Z6700 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3260 u95 95),(R Z7136 u64 64),(R u1 Z37 1)⟩,⟨Z993,(R (R Z4106 u12 12) u76 76),Z993,Z993⟩,⟨Z1859,(R (R Z4955 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u113 Z2557 113),Z5746,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3496,(R Z7631 u64 64),(R u1 Z207 1)⟩,⟨Z1190,Z4374,Z1190,Z1190⟩,⟨(R u104 Z2072 104),(R (R Z5041 u12 12) u76 76),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2747,Z6080,Z2747,Z2747⟩⟩,⟨⟨(R u80 Z390 80),Z3715,(R Z7832 u64 64),(R u80 Z390 80)⟩,⟨(R Z1409 u95 95),Z4620,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨Z2238,Z5347,Z2238,Z2238⟩,⟨Z2871,(R (R Z6484 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u80 Z757 80),Z3882,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4802,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2398 45),Z5535,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3043,(R Z6817 u64 64),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3308 124),(R (R Z7320 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z1030,Z4220,Z1030,Z1030⟩,⟨Z1931,(R (R Z4974 u12 12) u76 76),Z1931,Z1931⟩,⟨(R u113 Z2604 113),Z5800,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3534,(R (R Z7653 u24 24) u88 88),(R u78 Z281 78)⟩,⟨Z1307,Z4451,Z1307,Z1307⟩,⟨Z2144,Z5207,Z2144,Z2144⟩,⟨Z2774,Z6200,Z2774,Z2774⟩⟩,⟨⟨Z459,Z3762,Z459,Z459⟩,⟨Z1450,Z4688,Z1450,Z1450⟩,⟨(R u124 Z2271 124),Z5376,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2952,Z6544,Z2952,Z2952⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4023,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,Z4847,Z1754,Z1754⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5583,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R u124 Z3091 124),Z6839,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3335,(R (R Z7506 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z4270,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1967,(R (R Z4993 u12 12) u76 76),Z1967,Z1967⟩,⟨(R Z2654 u60 60),Z5853,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z314,Z3596,(R (R Z7680 u24 24) u88 88),Z314⟩,⟨Z1347,Z4536,Z1347,Z1347⟩,⟨Z2180,Z5267,Z2180,Z2180⟩,⟨Z2792,Z6280,Z2792,Z2792⟩⟩,⟨⟨Z529,Z3813,Z529,Z529⟩,⟨(R u93 Z1495 93),Z4730,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z5426,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z2983 124),Z6632,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z926,(R (R Z4065 u12 12) u76 76),Z926,Z926⟩,⟨Z1799,Z4899,Z1799,Z1799⟩,⟨(R u113 Z2508 113),Z5620,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6877 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3228,(R Z7094 u64 64),(R u65 Z24 65)⟩,⟨Z972,(R (R Z4088 u12 12) u76 76),Z972,Z972⟩,⟨Z1846,(R (R Z4941 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u49 Z2529 49),Z5707,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z179,Z3427,(R (R Z7571 u24 24) u88 88),Z179⟩,⟨Z1148,Z4343,Z1148,Z1148⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R Z5019 u12 12) u76 76),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u113 Z2714 113),Z6001,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z3656,Z7748,Z353⟩,⟨Z1382,Z4599,Z1382,Z1382⟩,⟨Z2220,Z5318,Z2220,Z2220⟩,⟨(R u103 Z2832 103),Z6436,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3861,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z4777,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2360 109),Z5499,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3028 124),(R (R Z6719 u24 24) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3292,(R (R Z7215 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1003,(R (R Z4115 u12 12) u76 76),Z1003,Z1003⟩,⟨(R u104 Z1863 104),(R (R Z4960 u12 12) u76 76),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2576 49),Z5770,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3503,(R (R Z7637 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R (R Z1198 u88 88) u95 95),Z4381,(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨(R u104 Z2076 104),(R (R Z5046 u12 12) u76 76),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2751,(R (R Z6124 u24 24) u88 88),Z2751,Z2751⟩⟩,⟨⟨Z406,Z3725,Z406,Z406⟩,⟨Z1414,Z4655,Z1414,Z1414⟩,⟨Z2242,Z5352,Z2242,Z2242⟩,⟨(R u104 Z2880 104),Z6496,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3886,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4812,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5552,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u124 Z3079 124),(R (R Z6822 u24 24) u88 88),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨Z88,Z3319,(R (R Z7337 u24 24) u88 88),Z88⟩,⟨(R Z1038 u88 88),Z4236,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1946 u40 40),(R (R Z4979 u12 12) u76 76),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2614 113),Z5805,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3563,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u78 Z287 78)⟩,⟨Z1322,Z4462,Z1322,Z1322⟩,⟨Z2156,Z5229,Z2156,Z2156⟩,⟨Z2778,Z6224,Z2778,Z2778⟩⟩,⟨⟨(R Z483 u12 12),Z3767,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1460 u76 76),Z4694,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u124 Z2282 124),Z5381,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z2965,Z6560,Z2965,Z2965⟩⟩,⟨⟨Z894,Z4036,Z894,Z894⟩,⟨Z1759,Z4855,Z1759,Z1759⟩,⟨(R u104 (R u80 Z2479 80) 104),Z5596,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨(R u124 Z3095 124),(R Z6847 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,(R (R Z7510 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1102,Z4280,Z1102,Z1102⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z4998 u12 12) u76 76),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2664,Z5864,Z2664,Z2664⟩⟩,⟨⟨(R Z323 u39 39),Z3616,(R (R (R Z7687 u24 24) u64 64) u88 88),(R Z323 u39 39)⟩,⟨(R Z1354 u94 94),Z4547,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2185,Z5294,Z2185,Z2185⟩,⟨Z2809,(R (R Z6356 u24 24) u88 88),Z2809,Z2809⟩⟩,⟨⟨Z538,Z3823,Z538,Z538⟩,⟨(R u29 Z1502 29),(R (R Z4736 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2318 109),Z5434,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z2987 124),Z6648,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z930,(R (R Z4071 u12 12) u76 76),Z930,Z930⟩,⟨(R u103 Z1810 103),(R (R Z4923 u12 12) u76 76),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2512 113),Z5642,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6959 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41272 ok41272)
