import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s27451 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 1035927981531652258) (lf 963856087935942684) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933703852103) (lf 864791191529979958) (lf 48933703852103) (lf 48933703852103)) (node (lf 827427) (lf 8707754992490189996044) (lf 827427) (lf 827427))) (node (node (lf 13490004103) (lf 3375485) (lf 13490004103) (lf 13490004103)) (node (lf 3691421747) (lf 8264916051025648255006) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 954875278705459276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 891795194289324054) (lf 16040943787) (lf 16040943787))) (node (node (lf 3557007381) (lf 138546787147816) (lf 3557007381) (lf 3557007381)) (node (lf 9076653869361651925142) (lf 954868679756480552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705007206597) (lf 101163324604448) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798700558169410289718) (lf 1071964470836232224) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 85835946946058649289785356) (lf 954873085252239432) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12684992669) (lf 810743597954924590) (lf 12684992669) (lf 12684992669)) (node (lf 1007711) (lf 828737101985218568) (lf 1007711) (lf 1007711)) (node (lf 3326223) (lf 1108013062688784420) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 7084360458003596869660) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 1008906379606097974) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990819) (lf 7674584203072756809742) (lf 1990819) (lf 1990819))) (node (node (lf 9887797112474035109892) (lf 900805692213452828) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93091568025198314593337364) (lf 7379562407478526738462) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 1135023662652325972) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598604) (lf 1044926383081701398) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080563219) (lf 1135001672419401772) (lf 2080563219) (lf 2080563219)) (node (lf 466997) (lf 116555749425192) (lf 466997) (lf 466997)) (node (lf 103367511432038939215151126) (lf 127554355945508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693418338862694456) (lf 130857453862944) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 86441664369572614550798358) (lf 112163273179212) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819226783) (lf 918829986730311726) (lf 12819226783) (lf 12819226783)) (node (lf 1810525) (lf 7674674271766769500168) (lf 1810525) (lf 1810525)) (node (lf 3473695) (lf 1044949475107930168) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 864776897878818844) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443769480) (lf 1008911876090347584) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547845) (lf 828743699054985236) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 1134996726765027356) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 9298077834343338311710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206733) (lf 1071941932593037320) (lf 15101206733) (lf 15101206733)) (node (lf 7584211025) (lf 1044953870872805398) (lf 7584211025) (lf 7584211025))) (node (node (lf 963870385950048390) (lf 98963563241524) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1007679) (lf 810742498443296812) (lf 1007679) (lf 1007679)) (node (lf 9076770979996205891734) (lf 1062958374113345606) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135255903944894) (lf 7674674287159932289060) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 53330676293661) (lf 116561319690324) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 16980353237) (lf 1071984263790706696) (lf 16980353237) (lf 16980353237)) (node (lf 3408175) (lf 1071984267817238596) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 8265096193911231774748) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114947140) (lf 9298077857433082495048) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 7674674278363839266836) (lf 16040911015) (lf 16040911015))) (node (node (lf 1712271) (lf 963857187447791646) (lf 1712271) (lf 1712271)) (node (lf 101717107957911) (lf 94565516541992) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327135043605) (lf 828747553519894548) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 972868784883023904) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5972860937) (lf 107215269249088) (lf 5972860937) (lf 5972860937)) (node (lf 4362575917) (lf 9298059827641410191404) (lf 4362575917) (lf 4362575917)) (node (lf 729173) (lf 1044913188002447368) (lf 729173) (lf 729173)) (node (lf 3482023) (lf 1044943976207532068) (lf 3482023) (lf 3482023))) (node (node (lf 810742502000967812) (lf 711654505716105244) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630279) (lf 8265060178308352278580) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 1107962482066194444) (lf 14967038111) (lf 14967038111)) (node (lf 3473719) (lf 9076861048134287851600) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 7084324429206577840156) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 8265042165009354391606) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925349) (lf 1062977064804384780) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3473789) (lf 1006739467) (lf 1006739467)) (node (lf 16308936883) (lf 783713201815928862) (lf 16308936883) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 1135019264605814860) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930637) (lf 1071939182068498454) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339626131) (lf 918828892922937388) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813353) (lf 1135012667535654952) (lf 31339772813353) (lf 31339772813353)) (node (lf 8117540287063797563540) (lf 114359611818016) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781943) (lf 1062958370958917664) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663780156267462668) (lf 1135017065582231619) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592311) (lf 8264961095818015064110) (lf 4362592311) (lf 4362592311)) (node (lf 104576584825608356753915930) (lf 1071931485487104008) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3473689) (lf 8707691956389057855526) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483101701) (lf 3490127) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964941) (lf 810733702350274588) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311039013061) (lf 900825483825446976) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693637) (lf 9002749776382260445198) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758472331) (lf 89620667285532) (lf 13758472331) (lf 13758472331)) (node (lf 99517816152213) (lf 7896071241543333707806) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750412361) (lf 1135030259722092640) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298226494919463764140) (lf 7674674279463350894614) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5838659591) (lf 95668451000366) (lf 5838659591) (lf 5838659591)) (node (lf 106115288719541) (lf 123152819290152) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804250415315) (lf 127554490163238) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852565098911132447113276) (lf 1099008059235991584) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999886538786652302) (lf 116553870327875) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806208975238779568160) (lf 1008901980485697582) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6510321693) (lf 8781478916191355863048) (lf 6510321693) (lf 6510321693)) (node (lf 3309861) (lf 9002983986652628320312) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3539287) (lf 13221666949) (lf 13221666949)) (node (lf 15906218149) (lf 7822320292945868685340) (lf 15906218149) (lf 15906218149)) (node (lf 15772262603) (lf 8265096213702441074752) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 127553281196052) (lf 1892455) (lf 1892455))) (node (node (lf 43433863667727) (lf 810737553727979550) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 1134993975838097438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7718215763) (lf 1062934733606715404) (lf 7718215763) (lf 7718215763)) (node (lf 7986913395) (lf 9076861016248450646038) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675913) (lf 963870381587324982) (lf 1543675913) (lf 1543675913)) (node (lf 1548467) (lf 819749697698054188) (lf 1548467) (lf 1548467)) (node (lf 48934106603593) (lf 127557845606488) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389533793) (lf 8781478931584518651940) (lf 8389533793) (lf 8389533793))) (node (node (lf 417827) (lf 117660831318102) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 864790089736650804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980353181) (lf 6051171644292049518604) (lf 16980353181) (lf 16980353181)) (node (lf 3522863) (lf 7969930297422576746566) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355786375) (lf 3309935) (lf 13355786375) (lf 13355786375)) (node (lf 12819226791) (lf 1008892085954936860) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939107644646129676) (lf 1135017065582280776) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108541542600) (lf 8781478922788425629716) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1712265) (lf 86868935335966) (lf 1712265) (lf 1712265)) (node (lf 135802505339063) (lf 918829986595848232) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974708232082422267924) (lf 82471626735638) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664461493) (lf 882806686598234144) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5973155873) (lf 1008911876090257472) (lf 5973155873) (lf 5973155873)) (node (lf 4094074909) (lf 1008900880974069804) (lf 4094074909) (lf 4094074909)) (node (lf 119311441764553) (lf 7674512142180183867400) (lf 119311441764553) (lf 119311441764553)) (node (lf 3178761) (lf 7969930278730879074340) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113556504708) (lf 7084261378811794538524) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 98963563331636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510223393) (lf 7305649320498383061004) (lf 6510223393) (lf 6510223393)) (node (lf 3391803) (lf 9076861052532334362712) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9297933718055750565916) (lf 1400875) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 918834387058524214) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925351) (lf 738668406630514702) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 878288799225069596) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 7084360459103108497438) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028331806735) (lf 117655261069390) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 7231862349700968775702) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136348821) (lf 963864884029186092) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543159) (lf 1008916274136809512) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834291348) (lf 129752774836256) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913369) (lf 127557308121120) (lf 7986913369) (lf 7986913369))) (node (node (lf 990895282651873428) (lf 112163272900684) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309023) (lf 7527136368864564609070) (lf 4228309023) (lf 4228309023)) (node (lf 1810587) (lf 1044925282630533128) (lf 1810587) (lf 1810587)) (node (lf 3391773) (lf 9002983976757023670310) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 4630618117) (lf 4630618117)) (node (lf 11068532857727317475340) (lf 819740901605031964) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595131529) (lf 900825486107148352) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 9003074035555431710734) (lf 6778560549) (lf 6778560549))) (node (node (lf 13758472325) (lf 954870333855924252) (lf 13758472325) (lf 13758472325)) (node (lf 103916265447573) (lf 7527172388865490616350) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843418185) (lf 698140414741495816) (lf 62127843418185) (lf 62127843418185)) (node (lf 61030076637231) (lf 8781478923887937257494) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 100615985488019) (lf 1135002771931029550) (lf 100615985488019) (lf 100615985488019)) (node (lf 12886417590) (lf 7527055302971760164908) (lf 12886417590) (lf 12886417590)) (node (lf 119311441649815) (lf 972878684984377400) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104597278908) (lf 7231871364596804927524) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 2214846493) (lf 123158389325902) (lf 2214846493) (lf 2214846493)) (node (lf 565315) (lf 9298113871936450363438) (lf 565315) (lf 565315)) (node (lf 8389369933) (lf 8781532959386884407304) (lf 8389369933) (lf 8389369933)) (node (lf 3309863) (lf 7969885260326791331908) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3490139) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 918820091125661724) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 963875880890449984) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 6789140490831622602772) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480971) (lf 900809546275553310) (lf 10671480971) (lf 10671480971)) (node (lf 65424633159703) (lf 8265105202209998159902) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 891797947900542990) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 891802890870751264) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825475607) (lf 100063074869302) (lf 3825475607) (lf 3825475607)) (node (lf 1564843) (lf 7896071249239915102252) (lf 1564843) (lf 1564843)) (node (lf 6510288983) (lf 134155989114996) (lf 6510288983) (lf 6510288983)) (node (lf 794689) (lf 7969876235535350530084) (lf 794689) (lf 794689))) (node (node (lf 1466531) (lf 123152819290179) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 864790092018352180) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338079) (lf 6051207673089068548108) (lf 6510338079) (lf 6510338079)) (node (lf 3391797) (lf 1071984267951456326) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 900806791724859422) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 963880278936961096) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638249672) (lf 8781587009179482718228) (lf 15638249672) (lf 15638249672))) (node (node (lf 5570224147) (lf 1135014319085289502) (lf 5570224147) (lf 5570224147)) (node (lf 100617327796375) (lf 864790088797028392) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771155) (lf 972862741730230294) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041812513980596) (lf 127555697311776) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 237595) (lf 107215269527616) (lf 237595) (lf 237595)) (node (lf 8389107741) (lf 954857686519414828) (lf 8389107741) (lf 8389107741)) (node (lf 123159866687700) (lf 675614713043927048) (lf 123159866687700) (lf 123159866687700)) (node (lf 3178765) (lf 9002947946860493013028) (lf 3178765) (lf 3178765))) (node (node (lf 56628003282983) (lf 7895918118056491204636) (lf 56628003282983) (lf 56628003282983)) (node (lf 963880284776317062) (lf 963869283820683316) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1013431976714764496) (lf 8707601870102859120652) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3350935)))) (node (node (node (node (lf 1335435) (lf 3440973) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 7822203199355556839452) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 1135007169977630774) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990891) (lf 6125057700878335901710) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888523) (lf 864780749122306076) (lf 24740957888523) (lf 24740957888523)) (node (lf 64325255864357) (lf 7084369466302363254814) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364581849158054887438) (lf 8265105231896812109908) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104127590605) (lf 1044925283570057238) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087519248530) (lf 94568939651116) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737953542185) (lf 112157702848552) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426915254295) (lf 135248185573408) (lf 65426915254295) (lf 65426915254295)) (node (lf 958553) (lf 127557845057568) (lf 958553) (lf 958553))) (node (node (lf 18144022421519) (lf 1008918473160097859) (lf 18144022421519) (lf 18144022421519)) (node (lf 1581247) (lf 7527172397661583638574) (lf 1581247) (lf 1581247)) (node (lf 1728715) (lf 1044926382142177288) (lf 1728715) (lf 1728715)) (node (lf 3522845) (lf 7674728341350577111096) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (node (lf 11611234469) (lf 864776895597117468) (lf 11611234469) (lf 11611234469)) (node (lf 128107668906121) (lf 8265060184905422045248) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 6789077440436839301140) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093893) (lf 1008913529384468508) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702591025301) (lf 900806794409476126) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396716465226540220488) (lf 828747552714588168) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16040911023) (lf 8781532967083465801750) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782210711) (lf 98966985883700) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 9297942734051098345516) (lf 499755) (lf 499755)) (node (lf 122609976533143) (lf 127556503429188) (lf 122609976533143) (lf 122609976533143)) (node (lf 16510730462) (lf 1044926384021225508) (lf 16510730462) (lf 16510730462))) (node (node (lf 6509830175) (lf 963886874261880899) (lf 6509830175) (lf 6509830175)) (node (lf 1614019) (lf 1008901981559586862) (lf 1614019) (lf 1614019)) (node (lf 15101305037) (lf 8781587002582412951560) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 8707800059272789360708) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 963856087936253980) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 1135012667536048192) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 8781388850795878055956) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 89620801503262) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104703966975552176150) (lf 1134993975838375966) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135158341) (lf 1071941932995690510) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566549) (lf 1062939679260966944) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214764553) (lf 900827140743299136) (lf 2214764553) (lf 2214764553)) (node (lf 1400987) (lf 7527172396562072010796) (lf 1400987) (lf 1400987)) (node (lf 6510288981) (lf 1108015261108060268) (lf 6510288981) (lf 6510288981)) (node (lf 3219847) (lf 9002893903664964468772) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414891845003001860) (lf 1135030264486920288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7822338331541218279556) (lf 7822320306140008218676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321431) (lf 936825693675978764) (lf 15101321431) (lf 15101321431)) (node (lf 3522869) (lf 8781623070961850581072) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 1581231) (lf 86868935114782) (lf 1581231) (lf 1581231)) (node (lf 114912724033677) (lf 1135017065582559304) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 9076861015148939018260) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013723795) (lf 123151745310760) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 864791188308672552) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510599237781) (lf 1071941933532561430) (lf 121510599237781) (lf 121510599237781)) (node (lf 1135041811574325428) (lf 936856480001851424) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1269907) (lf 918844280247222339) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 9298167914032467279916) (lf 16980123837) (lf 16980123837)) (node (lf 778333) (lf 1044917586049024008) (lf 778333) (lf 778333)) (node (lf 3326221) (lf 9076770951952484466724) (lf 3326221) (lf 3326221))) (node (node (lf 88859811120685952352403462) (lf 810733698323644444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 7379562420672666271798) (lf 1646665) (lf 1646665)) (node (lf 123709823844560) (lf 7674674273965792755724) (lf 123709823844560) (lf 123709823844560)) (lf 3547567))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1008892084880736284) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 9298023804341949300790) (lf 44535120453641) (lf 44535120453641)) (node (lf 843843) (lf 1044949472155140108) (lf 843843) (lf 843843))) (node (node (lf 13490004101) (lf 3391869) (lf 13490004101) (lf 13490004101)) (node (lf 92487031301390908245950482) (lf 774706004842872862) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8117504253868195217548) (lf 963882477960216652) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 936831191234117654) (lf 15772246187) (lf 15772246187))) (node (node (lf 5704491029) (lf 864785697394393132) (lf 5704491029) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 963875879145439272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330671253) (lf 107756703186971) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880279) (lf 1107993268392067104) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127537679366701088780) (lf 963880277192015939) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091053) (lf 9297969756748374245422) (lf 16980091053) (lf 16980091053)) (node (lf 680011) (lf 972852292208558088) (lf 680011) (lf 680011)) (node (lf 3375385) (lf 9076861023945032040484) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3408207) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 7379508363183486566428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 9298167919530025418806) (lf 128107668906183) (lf 128107668906183)) (node (lf 8929278100447367282850) (lf 7969732108252646506510) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797121270128132100) (lf 900827138327379996) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93091568025198314593222676) (lf 7527136360068471586846) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535523156041) (lf 1008923971792142422) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413930598572) (lf 8707610882799672016918) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5838659603) (lf 1135014320024813612) (lf 5838659603) (lf 5838659603)) (node (lf 4362543145) (lf 1135023662652096552) (lf 4362543145) (lf 4362543145)) (node (lf 103367511405016791359471638) (lf 1062939682415673380) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1024123) (lf 134155988795424) (lf 1024123) (lf 1024123))) (node (node (lf 86441664369572614550798350) (lf 1135019267223158860) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564847) (lf 8265060175009817395246) (lf 1564847) (lf 1564847)) (node (lf 6510321749) (lf 7969822176946659196936) (lf 6510321749) (lf 6510321749)) (node (lf 3490079) (lf 8707800052675719594040) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 9298023790048298139676) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443753096) (lf 105560633098304) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547813) (lf 882786895388737556) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603750411) (lf 1134992876326379548) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424759956) (lf 963857187447881758) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206729) (lf 85221546655756) (lf 15101206729) (lf 15101206729)) (node (lf 7584194641) (lf 8707836062781040951318) (lf 7584194641) (lf 7584194641))) (node (node (lf 963870386419851398) (lf 1135006070465912884) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 417835) (lf 9297969755648862617644) (lf 417835) (lf 417835)) (node (lf 9076798002144061472918) (lf 1071965573368102982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024113) (lf 7969822192339821985828) (lf 1024113) (lf 1024113))) (node (node (lf 6510092321) (lf 1135023662652096579) (lf 6510092321) (lf 6510092321)) (node (lf 46734412161093) (lf 819754095744565300) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832803997) (lf 1099005861554978824) (lf 14832803997) (lf 14832803997)) (node (lf 3440943) (lf 1099005865581510724) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 11745452199) (lf 954848890426392604) (lf 11745452199) (lf 11745452199)) (node (lf 100344237589254090412032012) (lf 963880277192065096) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 7969822183543728963604) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155209) (lf 1008893184392585246) (lf 1155209) (lf 1155209)) (node (lf 135802102669491) (lf 1135001672419213352) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 127553751908372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 127554489204768) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5973155861) (lf 954868679756505152) (lf 5973155861) (lf 5973155861)) (node (lf 4362575901) (lf 8265060173910305767468) (lf 4362575901) (lf 4362575901)) (node (lf 794713) (lf 5534689829625983565832) (lf 794713) (lf 794713)) (node (lf 3514795) (lf 8707755005684329529380) (lf 3514795) (lf 3514795))) (node (node (lf 1026919682631049378) (lf 6346391615862070296604) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 47834058006599) (lf 918833287546896436) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826975) (lf 6125057699778824273932) (lf 1826975) (lf 1826975)) (node (lf 3506487) (lf 1062977069904658520) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 7895981168451274506268) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 900819988549009462) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990885) (lf 9076861010750892507148) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3506557) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 8264925058224903012382) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 1008922871206674510) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930605) (lf 1107967979624333334) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108525670547) (lf 918841537910636588) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655861) (lf 918844280247222312) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406036) (lf 118753161642011) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577650871) (lf 1071965570347876384) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914386137229) (lf 1135017070347386952) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592303) (lf 819750797209681966) (lf 4362592303) (lf 4362592303)) (node (lf 1827037) (lf 1107960283042938888) (lf 1827037) (lf 1827037)) (node (lf 3490073) (lf 8781478932684030279718) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 7084369465202851627036) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035269) (lf 7822320312737077985344) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693605) (lf 9076536752677232869390) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093899) (lf 85767142006812) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702322573477) (lf 8265006123018195828766) (lf 134702322573477) (lf 134702322573477)) (node (lf 62127843434569) (lf 118757658681432) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135037413527748780) (lf 7969822184643240591382) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 5838921751) (lf 1008901980485607470) (lf 5838921751) (lf 5838921751)) (node (lf 105565532897460) (lf 1135030259721961512) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441748119) (lf 1062940781927301158) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664527037) (lf 1108015258624950304) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 999903581552459926) (lf 116561319460942) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575609) (lf 95665028448302) (lf 12953575609) (lf 12953575609)) (node (lf 6241820749) (lf 9002839845076273135624) (lf 6241820749) (lf 6241820749)) (node (lf 3162407) (lf 1062977067757174840) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 12684992653) (lf 8265042150715703230492) (lf 12684992653) (lf 12684992653)) (node (lf 13758980235) (lf 954868681635692608) (lf 13758980235) (lf 13758980235)) (node (lf 7449927751) (lf 1062930883167911956) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961593097067773902854) (lf 864780749256523806) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1499191) (lf 8265096195010743402526) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 698140415144149006) (lf 14430150867) (lf 14430150867)) (node (lf 7852679251) (lf 747687700647411744) (lf 7852679251) (lf 7852679251))) (node (node (lf 3825393685) (lf 1008906378532118582) (lf 3825393685) (lf 3825393685)) (node (lf 1548459) (lf 9297978762848117375020) (lf 1548459) (lf 1548459)) (node (lf 5973401685) (lf 1062968269717995608) (lf 5973401685) (lf 5973401685)) (node (lf 8389533761) (lf 9076626836764408348708) (lf 8389533761) (lf 8389533761))) (node (node (lf 1351843) (lf 1135024762163740739) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 7822284277342989189172) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 9002650696090946486284) (lf 1826911) (lf 1826911)) (node (lf 3309875) (lf 1044949476047454278) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10134610055) (lf 3375473) (lf 10134610055) (lf 10134610055)) (node (lf 11745419407) (lf 9298167905236374257692) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114897932) (lf 8265096218100487585864) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638249700) (lf 9002839851673342902292) (lf 15638249700) (lf 15638249700))) (node (node (lf 114358739894408) (lf 107212987826206) (lf 114358739894408) (lf 114358739894408)) (node (lf 101717107859607) (lf 1008901980485435432) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 747682760361295894) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664330421) (lf 891813885987192864) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5973155849) (lf 1008913531800387648) (lf 5973155849) (lf 5973155849)) (node (lf 8389107765) (lf 94565516820524) (lf 8389107765) (lf 8389107765)) (node (lf 123709622509769) (lf 7969660047360073564168) (lf 123709622509769) (lf 123709622509769)) (node (lf 3211529) (lf 1044949473765752868) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 7379409283991684235292) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 8265096207105371308084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106389051217826615441096736) (lf 7674584201973245181964) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3440955) (lf 1099008067020685420) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 3154485291) (lf 6715398554930970476572) (lf 3154485291) (lf 3154485291)) (node (lf 12101460473106039095304) (lf 9298077847537477845046) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1990887) (lf 127552878542862) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 774708756574732316) (lf 13624270987) (lf 13624270987)) (node (lf 29140480991253) (lf 7379508364282998194206) (lf 29140480991253) (lf 29140480991253)) (node (lf 61028197523471) (lf 123152819290190) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127639757) (lf 7305649325995941199894) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136283269) (lf 1008900885470511148) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655849) (lf 109958679560232) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 130852286480416) (lf 1761367) (lf 1761367)) (node (lf 974937) (lf 1062963868517138464) (lf 974937) (lf 974937))) (node (node (lf 990895282651873420) (lf 954875276826345539) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228243487) (lf 8265006131814288850990) (lf 4228243487) (lf 4228243487)) (node (lf 1827027) (lf 8707601867903835865096) (lf 1827027) (lf 1827027)) (node (lf 3440925) (lf 1062977066549215270) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3342673) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856059404) (lf 9297978754052024352796) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668971721) (lf 9298059838636526469184) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 9076861011850404134926) (lf 15906709733) (lf 15906709733))) (node (node (lf 11611119757) (lf 963856087936163868) (lf 11611119757) (lf 11611119757)) (node (lf 134702859493557) (lf 900806792127774750) (lf 134702859493557) (lf 134702859493557)) (node (lf 62128917192781) (lf 85221278220296) (lf 62128917192781) (lf 62128917192781)) (node (lf 61029808201775) (lf 9002839852772854530070) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 118208171532435) (lf 864790088998453300) (lf 118208171532435) (lf 118208171532435)) (node (lf 12886417588) (lf 783720898397323308) (lf 12886417588) (lf 12886417588)) (node (lf 135804250415255) (lf 127555698122808) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104060407996) (lf 7305658340891777351716) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 35736342749213) (lf 7516831811) (lf 35736342749213) (lf 35736342749213)) (node (lf 581699) (lf 8265105211006091182126) (lf 581699) (lf 581699)) (node (lf 6241755165) (lf 1044943974328483848) (lf 6241755165) (lf 6241755165)) (node (lf 3326247) (lf 1044943978355015748) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3539291) (lf 2617319431) (lf 2617319431)) (node (lf 8707709974640019669132) (lf 8265060165114212745244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 9298122889031309770816) (lf 44535388921925) (lf 44535388921925)) (node (lf 6912794663) (lf 7305649324896429572116) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 900806791725080606) (lf 11745222795) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 963857189192777758) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134419) (lf 936833944174329870) (lf 14430134419) (lf 14430134419)) (node (lf 1108019665060905138) (lf 936838887815544864) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 5972959255) (lf 1135007169977540662) (lf 5972959255) (lf 5972959255)) (node (lf 1564827) (lf 8265006130714777223212) (lf 1564827) (lf 1564827)) (node (lf 5973401673) (lf 1071986464089030764) (lf 5973401673) (lf 5973401673)) (node (lf 7584096321) (lf 1044942876695887908) (lf 7584096321) (lf 7584096321))) (node (node (lf 29140078370853) (lf 123158389456992) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 9298023803242437673012) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054863) (lf 738667307118886924) (lf 6376054863) (lf 6376054863)) (node (lf 3424565) (lf 9003074066341757288518) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 13355901063) (lf 13355901063)) (node (lf 131403384938639) (lf 918821190502776862) (lf 131403384938639) (lf 131403384938639)) (node (lf 112713566560397) (lf 9298122893429356281928) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638233288) (lf 1044953870738587668) (lf 15638233288) (lf 15638233288))) (node (node (lf 10134659219) (lf 105564055535656) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 954862082686615592) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307530389) (lf 972859991139221526) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513849524) (lf 1062950674377408544) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 253979) (lf 1135012670153392192) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 8265105209906579554348) (lf 12953559221) (lf 12953559221)) (node (lf 119311374647496) (lf 6789077433839769534472) (lf 119311374647496) (lf 119311374647496)) (node (lf 3195149) (lf 9076734923155465437220) (lf 3195149) (lf 3195149))) (node (node (lf 88858040197222780681601030) (lf 8264852999531353325596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035937878814244998) (lf 1008905280094470196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 123709958095064) (lf 8781388846397831544844) (lf 123709958095064) (lf 123709958095064)) (lf 3375425)))) (node (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 8264925057125391384604) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 954863184077553718) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925315) (lf 6789140487533087719438) (lf 1925315) (lf 1925315))) (node (node (lf 42333143932939) (lf 864776894858919964) (lf 42333143932939) (lf 42333143932939)) (node (lf 64324987297813) (lf 7379517371482252951582) (lf 64324987297813) (lf 64324987297813)) (node (lf 100949364644900102929465358) (lf 963886876006727764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 8707601875600417259542) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087049461892) (lf 94565516730412) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543157) (lf 1135019264605519912) (lf 4362543157) (lf 4362543157)) (node (lf 65426780905495) (lf 747687708499165220) (lf 65426780905495) (lf 65426780905495)) (node (lf 958521) (lf 1071975465952673824) (lf 958521) (lf 958521))) (node (node (lf 52229017165847) (lf 1008918479804039244) (lf 52229017165847) (lf 52229017165847)) (node (lf 12819292335) (lf 8265042160611307880494) (lf 12819292335) (lf 12819292335)) (node (lf 1728667) (lf 8707610875103090622472) (lf 1728667) (lf 1728667)) (node (lf 3359007) (lf 8707746009480191049784) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3473749) (lf 10000343173) (lf 10000343173)) (node (lf 11611234445) (lf 7822284264148849655836) (lf 11611234445) (lf 11611234445)) (node (lf 8560262142083443769540) (lf 918839884616663104) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 7674521155976508391444) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835717) (lf 89620667564060) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859460757) (lf 9298059819944828796958) (lf 134702859460757) (lf 134702859460757)) (node (lf 12396716473473078771784) (lf 936833943771676680) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 131407344877742) (lf 8781541974282720559126) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 819742003734659206) (lf 1008905279020490804) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1007677) (lf 7084360466799689891884) (lf 1007677) (lf 1007677)) (node (lf 135804116066455) (lf 1062957274601717828) (lf 135804116066455) (lf 135804116066455)) (node (lf 16510730430) (lf 8707610890496253411364) (lf 16510730430) (lf 16510730430))) (node (node (lf 53330676293663) (lf 1008922871206674499) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630403) (lf 9298167915131978907694) (lf 1630403) (lf 1630403)) (node (lf 16980386013) (lf 1044953869933281288) (lf 16980386013) (lf 16980386013)) (node (lf 3506477) (lf 8781587035567761784900) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764852231) (lf 3440993) (lf 4764852231) (lf 4764852231)) (node (lf 11142328850567594852390) (lf 1008892084881047580) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 918844280381472840) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 6789149498030877360148) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722761) (lf 86866653634590) (lf 9597722761) (lf 9597722761)) (node (lf 93696104730989123407757334) (lf 864785690750451752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610181) (lf 698140415546802196) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389566517) (lf 1071946878649925664) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825475605) (lf 918839882200670272) (lf 3825475605) (lf 3825475605)) (node (lf 855787295240175770) (lf 7896107278036934131756) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510288981) (lf 1108015258960576620) (lf 6510288981) (lf 6510288981)) (node (lf 3293443) (lf 9076680879959936892964) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414894044026257412) (lf 138549404860528) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412634141899923931268) (lf 7896107282434980642868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843423) (lf 127552744325132) (lf 1843423) (lf 1843423)) (node (lf 3359031) (lf 1062977069367787600) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2751537157) (lf 3449251) (lf 2751537157) (lf 2751537157)) (node (lf 1581229) (lf 1134993975837786142) (lf 1581229) (lf 1581229)) (node (lf 130306155323533) (lf 1008918473160114252) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 738672804677025814) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 123158389325864) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 900825483422728232) (lf 135801968320663) (lf 135801968320663)) (node (lf 134704738771141) (lf 90170355646496) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 972885277557686304) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 918844288233209928) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 1135001672419770412) (lf 12685058221) (lf 12685058221)) (node (lf 761939) (lf 8781325793804024987656) (lf 761939) (lf 761939)) (node (lf 3162383) (lf 1062977066414997540) (lf 3162383) (lf 3162383))) (node (node (lf 100617059360903) (lf 864776894657396764) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 864791189248278582) (lf 44535120453701) (lf 44535120453701)) (node (lf 843877) (lf 1044936278015410188) (lf 843877) (lf 843877)) (lf 3178821))))) (node (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 85769423487004) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 7527172402059630149686) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 8707800028486463782924) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 109960357789828) (lf 3416479) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282405043) (lf 9297933719155262193694) (lf 12282405043) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 1008918474234003532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1071986469458493610) (lf 972859988789952534) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5704687637) (lf 864785690951942188) (lf 5704687637) (lf 5704687637)) (node (lf 1515577) (lf 1008911876090232872) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 108856349032475) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880247) (lf 972886377069330464) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280084) (lf 1008916274136809539) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 7084369475098456277038) (lf 16980091037) (lf 16980091037)) (node (lf 1007699) (lf 127552475889672) (lf 1007699) (lf 1007699)) (node (lf 3408153) (lf 7674674288259443916838) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3440975) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 810733700068573212) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 1135007169977909302) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876069) (lf 1044925283033186318) (lf 1876069) (lf 1876069))) (node (node (lf 10537246859) (lf 918820090991370268) (lf 10537246859) (lf 10537246859)) (node (lf 101716973740197) (lf 864777995108745246) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412365) (lf 9298167937122211463254) (lf 53331750412365) (lf 53331750412365)) (node (lf 1067481769849749676) (lf 9002758787979561713686) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3691241495) (lf 810743601377476654) (lf 3691241495) (lf 3691241495)) (node (lf 532537) (lf 117655261069352) (lf 532537) (lf 532537)) (node (lf 103367511432038939215052822) (lf 828753601303609382) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 135255500439584) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572064459407374) (lf 1135019264605519939) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564831) (lf 918829989012013102) (lf 1564831) (lf 1564831)) (node (lf 6510321741) (lf 1044936277746974728) (lf 6510321741) (lf 6510321741)) (node (lf 3522847) (lf 8781587028970692018232) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 13221601413) (lf 13221601413)) (node (lf 12684992677) (lf 7527172387765978988572) (lf 12684992677) (lf 12684992677)) (node (lf 1663051) (lf 1135012667535769664) (lf 1663051) (lf 1663051)) (node (lf 15369543845) (lf 936830091722489876) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863536651) (lf 1135014318951071772) (lf 43433863536651) (lf 43433863536651)) (node (lf 9002839869819446395028) (lf 1008893184392675358) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 828747552983023628) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171728) (lf 9076770944255903072278) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7896026205551422750854) (lf 864791188510081078) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558540946620442) (lf 7379517379178834346028) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798001593970114710) (lf 127557308735568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024097) (lf 1044936279626022948) (lf 1024097) (lf 1024097))) (node (node (lf 303139) (lf 1008923970718318659) (lf 303139) (lf 303139)) (node (lf 97926090784102505085681668) (lf 7379562419573154644020) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16980353229) (lf 9003074032256896827400) (lf 16980353229) (lf 16980353229)) (node (lf 3457327) (lf 9003074065242245660740) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 11745452175) (lf 8265105201110486532124) (lf 11745452175) (lf 11745452175)) (node (lf 100344827885064449117683724) (lf 1008916274136858696) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577781927) (lf 1044936278552281108) (lf 16577781927) (lf 16577781927))) (node (node (lf 14026907785) (lf 1008913529518686238) (lf 14026907785) (lf 14026907785)) (node (lf 105015777091751) (lf 864786790262095912) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 1062934734143586324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576181) (lf 1071947978161569824) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825475593) (lf 963875879145463872) (lf 3825475593) (lf 3825475593)) (node (lf 8389140541) (lf 918828889500385324) (lf 8389140541) (lf 8389140541)) (node (lf 729161) (lf 666607513789169672) (lf 729161) (lf 729161)) (node (lf 3547567) (lf 8781541981979301953572) (lf 3547567) (lf 3547567))) (node (node (lf 1026915284114751620) (lf 6420178592157042720796) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 9298077846437966217268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843297) (lf 6789140486433576091660) (lf 1843297) (lf 1843297)) (node (lf 3522871) (lf 1099005866923688024) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 8264916049926136627228) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852041) (lf 9298059833138968330294) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876163) (lf 6051198666989325418510) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 783713204097630238) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806791) (lf 116555749425230) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722466349) (lf 6125057705276382412822) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339626117) (lf 94568939372588) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655861) (lf 109956397858856) (lf 3825655861) (lf 3825655861)) (node (lf 9002984002601856041108) (lf 118755510911008) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1112522164304265398) (lf 1107994367903711264) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 846763051944411276) (lf 112161125417036) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592287) (lf 9297978763947629002798) (lf 4362592287) (lf 4362592287)) (node (lf 1810643) (lf 6789140484234552836104) (lf 1810643) (lf 1810643)) (node (lf 3522841) (lf 8781587019075087368230) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 1409392645) (lf 1409392645)) (node (lf 11068316684945203691532) (lf 7379517370382741323804) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668906181) (lf 7896107289032050409536) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 1044949472289357838) (lf 7852564549) (lf 7852564549))) (node (node (lf 10537246853) (lf 107212853329948) (lf 10537246853) (lf 10537246853)) (node (lf 134702322573461) (lf 864777997390446622) (lf 134702322573461) (lf 134702322573461)) (node (lf 62128917192783) (lf 698136016694919176) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 1044936278686498838) (lf 1957999) (lf 1957999))) (node (node (lf 47832446984211) (lf 1008913530592428078) (lf 47832446984211) (lf 47832446984211)) (node (lf 105565532897460) (lf 138546787516456) (lf 105565532897460) (lf 105565532897460)) (node (lf 122610110881943) (lf 891813891691561016) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104597410012) (lf 1108016358136594464) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 999903581552459918) (lf 117653516173379) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559225) (lf 8265096203806836424750) (lf 12953559225) (lf 12953559225)) (node (lf 8389369941) (lf 7969876220142187741192) (lf 8389369941) (lf 8389369941)) (node (lf 3211559) (lf 1071984267011932216) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15906349229) (lf 900805694897848348) (lf 15906349229) (lf 15906349229)) (node (lf 15772246155) (lf 9298113881832055013440) (lf 15772246155) (lf 15772246155)) (node (lf 7449927719) (lf 1107966880112705556) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593105863866925062) (lf 864777994370547742) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34638441930791) (lf 954849989938020382) (lf 34638441930791) (lf 34638441930791)) (node (lf 16309199059) (lf 85221680873486) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 828752495148040224) (lf 16577896691) (lf 16577896691))) (node (node (lf 5972877333) (lf 1008913531129298998) (lf 5972877333) (lf 5972877333)) (node (lf 1548443) (lf 7379562415175108132908) (lf 1548443) (lf 1548443)) (node (lf 5973401685) (lf 129757942603884) (lf 5973401685) (lf 5973401685)) (node (lf 925793) (lf 7305793448880598712356) (lf 925793) (lf 925793))) (node (node (lf 1368227) (lf 123152819290147) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 7896071253637961613364) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510338135) (lf 666609712812425228) (lf 6510338135) (lf 6510338135)) (node (lf 3326259) (lf 1044953874094030918) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (node (lf 16040452263) (lf 1134992876326748188) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323595) (lf 954873079682203720) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108541542600) (lf 8781532965983954173972) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1204243) (lf 1134996726899245086) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 95665028186152) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 828747553654112278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 134705544077493) (lf 936849882931986464) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10330573028833030750228) (lf 105564055928896) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 4094009373) (lf 1135001672419491884) (lf 4094009373) (lf 4094009373)) (node (lf 123709622493385) (lf 8707529810309797806088) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 8707800041680603316260) (lf 3293449) (lf 3293449))) (node (node (lf 30239724216359) (lf 7526983236581629083676) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 954862084565925940) (lf 118210990497927) (lf 118210990497927)) (node (lf 123710025179345) (lf 7969732107153134878732) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473723) (lf 1108015266275442796) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1597575) (lf 1597575)) (node (lf 3154468875) (lf 7084333436405832597532) (lf 3154468875) (lf 3154468875)) (node (lf 12101460473106039078920) (lf 1008906378532208694) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1892547) (lf 1071934784021987342) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 774704902311346204) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 8264952079822667284510) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644900102929465414) (lf 1135030259721961550) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639725) (lf 7674584207470803320854) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 810733704834072708) (lf 1008900880973979692) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3825655849) (lf 1135017065582231592) (lf 3825655849) (lf 3825655849)) (node (lf 65426915254343) (lf 135247849324571) (lf 65426915254343) (lf 65426915254343)) (node (lf 974905) (lf 1071971067906097184) (lf 974905) (lf 974905))) (node (node (lf 8117414155484147122316) (lf 954875284275494988) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575607) (lf 864786793483468846) (lf 12953575607) (lf 12953575607)) (node (lf 1827019) (lf 8781388844198808289288) (lf 1827019) (lf 1827019)) (node (lf 3473693) (lf 1099005863568244774) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238057828838834188) (lf 7379562406379015110684) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311039013001) (lf 918839882334961728) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443580645) (lf 675621310113693716) (lf 16443580645) (lf 16443580645))) (node (node (lf 13758603405) (lf 1008895937198424092) (lf 13758603405) (lf 13758603405)) (node (lf 101716973625493) (lf 7822320294045380313118) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192777) (lf 738675560167014408) (lf 62128917192777) (lf 62128917192777)) (node (lf 110620845065368920025317422) (lf 9076626829067826954262) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 100615985488007) (lf 900818886352986164) (lf 100615985488007) (lf 100615985488007)) (node (lf 516157) (lf 8264925065921484406828) (lf 516157) (lf 516157)) (node (lf 135804116164759) (lf 1062950677531951160) (lf 135804116164759) (lf 135804116164759)) (node (lf 1139544861982818492) (lf 7674593222366639472676) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 53328528793629) (lf 13087146062) (lf 53328528793629) (lf 53328528793629)) (node (lf 614467) (lf 963865985285799982) (lf 614467) (lf 614467)) (node (lf 8389369885) (lf 8781541966586139164680) (lf 8389369885) (lf 8389369885)) (node (lf 3375405) (lf 7969930296323065118788) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 918820093407363100) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 1008911877164236864) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040927463) (lf 7674584206371291693076) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480967) (lf 900827138461597726) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855654) (lf 1008893185466564638) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8929188018558074372242) (lf 127553751859214) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 972867685371379744) (lf 2007157) (lf 2007157))) (node (node (lf 3825393673) (lf 900825483422728227) (lf 3825393673) (lf 3825393673)) (node (lf 1466539) (lf 864785693971841068) (lf 1466539) (lf 1466539)) (node (lf 5973401673) (lf 1099008061853302892) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 8707745998485074772004) (lf 3162371) (lf 3162371))) (node (node (lf 88253503491431971867082756) (lf 1135030262339436640) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 7527172400960118521908) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376054815) (lf 828739301008474124) (lf 6376054815) (lf 6376054815)) (node (lf 3473717) (lf 9076861042636729712710) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 86866653413406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 1008916275210747976) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 9002983966861419020308) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 112163272884264) (lf 12013707411) (lf 12013707411)) (node (lf 135801968418967) (lf 1008905279020367912) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319301) (lf 127553751924758) (lf 134704470319301) (lf 134704470319301)) (node (lf 1103514964915290292) (lf 1071957873766367264) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1286299) (lf 1135012667535679552) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 963864885774172204) (lf 12953559213) (lf 12953559213)) (node (lf 123159866687688) (lf 7674521149379438624776) (lf 123159866687688) (lf 123159866687688)) (node (lf 3244301) (lf 1044953871812329508) (lf 3244301) (lf 3244301))) (node (node (lf 88859811084653856798556166) (lf 711654510547943452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466154191170060422) (lf 9298167918430513791028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709958095056) (lf 9076536751577721241612) (lf 123709958095056) (lf 123709958095056)) (lf 3408193)))) (node (node (node (node (lf 1335443) (lf 3490125) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 783712104586002460) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013063) (lf 8265105215404137693238) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925283) (lf 7231862345302922264590) (lf 1925283) (lf 1925283))) (node (node (lf 24740957888517) (lf 878307490923020316) (lf 24740957888517) (lf 24740957888517)) (node (lf 93089501971846011145191444) (lf 8264961087021922041886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929432590) (lf 1008922872280514644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 8781388851895389683734) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954862087519248516) (lf 107213927350316) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3825639465) (lf 123151745400872) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151174) (lf 828752501791981604) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852466233) (lf 1108004263508508704) (lf 7852466233) (lf 7852466233))) (node (node (lf 86440483642843358226989070) (lf 112161125695564) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819292319) (lf 900815590502498350) (lf 12819292319) (lf 12819292319)) (node (lf 1663131) (lf 8781397851398063046664) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 8781532985775163473976) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 15906218155) (lf 7896071240443822080028) (lf 15906218155) (lf 15906218155)) (node (lf 7969930299079227113608) (lf 9298077853035035983936) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 7969669061156398088212) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552966797) (lf 85769423708188) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322458773) (lf 8265060166213724373022) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 127553751810056) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584211053) (lf 7969930271034297679894) (lf 7584211053) (lf 7584211053))) (node (node (lf 963857191810515078) (lf 1008913530995081268) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516147) (lf 7527082324569524437036) (lf 516147) (lf 516147)) (node (lf 9076798002144061571270) (lf 1098986071620747332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16510599358) (lf 7231952429390097743908) (lf 16510599358) (lf 16510599358))) (node (node (lf 4362346525) (lf 1008922877850550356) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 1135002771931398190) (lf 1663171) (lf 1663171)) (node (lf 15101304989) (lf 8781623031379431981064) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 1044953873959813188) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 2617434119) (lf 2617434119)) (node (lf 11142328842320922066958) (lf 85769423798300) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 8265060189303468556360) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 7969741118750436147220) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171597) (lf 107212987547678) (lf 1171597) (lf 1171597)) (node (lf 93696104730988573316399126) (lf 918828887084204072) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972254741) (lf 85222083526676) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 1107975676205760544) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972959253) (lf 918841539252813888) (lf 5972959253) (lf 5972959253)) (node (lf 1548349) (lf 8265042159511796252716) (lf 1548349) (lf 1548349)) (node (lf 5973385289) (lf 1044912088490803208) (lf 5973385289) (lf 5973385289)) (node (lf 3326211) (lf 7674737337554715590692) (lf 3326211) (lf 3326211))) (node (node (lf 99517413499013) (lf 138546787516483) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 900818889037381684) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321375) (lf 1062926485121400844) (lf 15101321375) (lf 15101321375)) (node (lf 3408183) (lf 1071984268622544976) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4899282953) (lf 3187075) (lf 4899282953) (lf 4899282953)) (node (lf 12886327468) (lf 7084324430306089467934) (lf 12886327468) (lf 12886327468)) (node (lf 130306960629957) (lf 112157702864972) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 747680004065984534) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 10939662376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 918839882200645672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307415701) (lf 91269867290656) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986896983) (lf 127556502716448) (lf 7986896983) (lf 7986896983))) (node (node (lf 1286173) (lf 109956397858883) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 7379508373079091216430) (lf 12685058205) (lf 12685058205)) (node (lf 761931) (lf 738665108095631368) (lf 761931) (lf 761931)) (node (lf 3211535) (lf 1071984265669754916) (lf 3211535) (lf 3211535))) (node (node (lf 127005875364007) (lf 918820090991149084) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 7896071254737473241142) (lf 48933166964805) (lf 48933166964805)) (node (lf 942181) (lf 8707691942095406694412) (lf 942181) (lf 942181)) (lf 3195205))))) (node (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1134992876326158364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 900819986267308086) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892581) (lf 8707836057283482812428) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 12148170899) (lf 7084333437505344225310) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 9298167931624653324364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 127553415413782) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 900827139401121836) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558581) (lf 105560632983592) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002018649834406084) (lf 108862053597216) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781975) (lf 127556636950560) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280076) (lf 109964249923656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 7379517380278345973806) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 1062924286098145288) (lf 1007691) (lf 1007691)) (node (lf 3424537) (lf 1044936279760240678) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 8264952078723155656732) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 7527172407557188288576) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852630117) (lf 8781388847497343172622) (lf 7852630117) (lf 7852630117))) (node (node (lf 11610988683) (lf 918841536836894748) (lf 11610988683) (lf 11610988683)) (node (lf 134702591025331) (lf 7822284265248361283614) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843434573) (lf 1135024762163953750) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135037413930401964) (lf 7231952421693516349462) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5838725143) (lf 900827139535339566) (lf 5838725143) (lf 5838725143)) (node (lf 466985) (lf 1135024762163740712) (lf 466985) (lf 466985)) (node (lf 103367511432038389123694614) (lf 882796796832153638) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566573) (lf 1071986461069115424) (lf 8389566573) (lf 8389566573))) (node (node (lf 855771350710796430) (lf 1135019269370642508) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 9298077843139431333934) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 8707691939896383438856) (lf 8389402717) (lf 8389402717)) (node (lf 3195173) (lf 8707836081472738623544) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 11611185293) (lf 900805692616146972) (lf 11611185293) (lf 11611185293)) (node (lf 5302231115) (lf 7896161332227578953792) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041038983332) (lf 972858889278324756) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603750407) (lf 774708756708950046) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857884217955877012) (lf 86868935426078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167571) (lf 127553751842828) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 1071984264730230806) (lf 1990771) (lf 1990771))) (node (node (lf 2214780949) (lf 954863182198366262) (lf 2214780949) (lf 2214780949)) (node (lf 1564861) (lf 8264961094718503436332) (lf 1564861) (lf 1564861)) (node (lf 1777753) (lf 1062963871671484496) (lf 1777753) (lf 1777753)) (node (lf 1024065) (lf 8707691955289546227748) (lf 1024065) (lf 1024065))) (node (node (lf 319523) (lf 117655261069379) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 7527136372163099492404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832738461) (lf 9076861008551869251592) (lf 14832738461) (lf 14832738461)) (node (lf 3506479) (lf 9076861041537218084932) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 16040452267) (lf 963856089681149980) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114947084) (lf 109958679609416) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15503777959) (lf 8707691946493453205524) (lf 15503777959) (lf 15503777959))) (node (node (lf 1712269) (lf 89620801781790) (lf 1712269) (lf 1712269)) (node (lf 105015777091735) (lf 900815587817930792) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 85222217744406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461525) (lf 1107976775717404704) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5972959241) (lf 1008911880586788928) (lf 5972959241) (lf 5972959241)) (node (lf 4094074925) (lf 9298077842039919706156) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509781) (lf 6789068426640514777096) (lf 123709622509781) (lf 123709622509781)) (node (lf 3383707) (lf 9002902910864219226148) (lf 3383707) (lf 3383707))) (node (node (lf 1026919682161262724) (lf 6715326497336932417564) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 1008905279020580916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332287299617) (lf 7231862344203410636812) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359035) (lf 9003074076237361938520) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3375433) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 774704905331245084) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101460473106039095364) (lf 8265060179407863906358) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1876131) (lf 6051207674188580175886) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 711654507528044572) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 9297942726354516951070) (lf 1482805) (lf 1482805)) (node (lf 44535523106831) (lf 1008923970718318670) (lf 44535523106831) (lf 44535523106831)) (node (lf 68726792233005) (lf 6789140491931134230550) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108525670533) (lf 954870334929666092) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362543159) (lf 963880277192015912) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 15570526240) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974965) (lf 972891874627551264) (lf 974965) (lf 974965))) (node (node (lf 990878240020267148) (lf 112155421147203) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309039) (lf 7379562416274619760686) (lf 4228309039) (lf 4228309039)) (node (lf 1810635) (lf 7674584199774221926408) (lf 1810635) (lf 1810635)) (node (lf 3375389) (lf 1044953871946547238) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3211601) (lf 2483134469) (lf 2483134469)) (node (lf 11068532865973856059428) (lf 8264961085922410414108) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502109321) (lf 8265042170506912530496) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564517) (lf 8781587005880947834894) (lf 7852564517) (lf 7852564517))) (node (node (lf 11610988677) (lf 954848888547205148) (lf 11610988677) (lf 11610988677)) (node (lf 103916265447589) (lf 9298023791147809767454) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395977) (lf 698139315229851656) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856700463) (lf 8707691947592964833302) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47832447049751) (lf 95665028358190) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416630964) (lf 6715398563727063498796) (lf 12416630964) (lf 12416630964)) (node (lf 135804250415303) (lf 936849887965347896) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104597409980) (lf 1108019656671526944) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 8191210140077751713934) (lf 123151745400899) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304824) (lf 954858786031042606) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241820701) (lf 1044942874816839688) (lf 6241820701) (lf 6241820701)) (node (lf 3227943) (lf 9076861034940148318264) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 15906218125) (lf 9298059818845317169180) (lf 15906218125) (lf 15906218125)) (node (lf 1053954476615417994) (lf 8265105220901695832128) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798663) (lf 6125057704176870785044) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961593105864873598982) (lf 878307491057238046) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 31339772698647) (lf 9298113863140357341214) (lf 31339772698647) (lf 31339772698647)) (node (lf 14295916691) (lf 828747553117241358) (lf 14295916691) (lf 14295916691)) (node (lf 16443662515) (lf 882795691481792544) (lf 16443662515) (lf 16443662515))) (node (node (lf 2214780937) (lf 100066497790006) (lf 2214780937) (lf 2214780937)) (node (lf 1564851) (lf 7527136367765052981292) (lf 1564851) (lf 1564851)) (node (lf 6510288983) (lf 130857454231662) (lf 6510288983) (lf 6510288983)) (node (lf 925761) (lf 7674728330355460833316) (lf 925761) (lf 925761))) (node (node (lf 1400995) (lf 123156241973344) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 8265006135112823734324) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338127) (lf 6789068428839538032652) (lf 6510338127) (lf 6510338127)) (node (lf 3375413) (lf 8707836089169320017990) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 864777994169024542) (lf 16040452239) (lf 16040452239)) (node (lf 114912724082829) (lf 9298113886230101524552) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108541542600) (lf 8781541973183208931348) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1543675923) (lf 1134993975838007326) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 1135002771930857512) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530437) (lf 891797948437413910) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041812513980628) (lf 972878680487821344) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330573028833030733832) (lf 105560633008192) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 8389107757) (lf 8265096202707324796972) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905638600) (lf 8781316786604770230280) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3326217) (lf 8781587017975575740452) (lf 3326217) (lf 3326217))) (node (node (lf 25841275035655) (lf 711654508266242076) (lf 25841275035655) (lf 25841275035655)) (node (lf 1035945575462789314) (lf 8265105214304626065460) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 123709890961617) (lf 1044925282898968588) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506491) (lf 9076870070726705397868) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3391821) (lf 1204363) (lf 1204363)) (node (lf 7181033515) (lf 783712102304301084) (lf 7181033515) (lf 7181033515)) (node (lf 119310502125765) (lf 100063074959414) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892515) (lf 1107963581577822222) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 810733699330375708) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 810734801861902366) (lf 33538930286629) (lf 33538930286629)) (node (lf 100948774286038799349235726) (lf 138546787516494) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307900154029) (lf 7969732112650693017622) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954848892909928580) (lf 1008913530458210348) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 466999) (lf 1008918473160097832) (lf 466999) (lf 466999)) (node (lf 48934106488855) (lf 135250333057056) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986683961) (lf 1107999865461932064) (lf 7986683961) (lf 7986683961))) (node (node (lf 1302559) (lf 963882476215304259) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 9298023799943902789678) (lf 12953575583) (lf 12953575583)) (node (lf 1826971) (lf 7674593206973476683784) (lf 1826971) (lf 1826971)) (node (lf 3490077) (lf 9076861025044543668262) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856010252) (lf 7527136358968959959068) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035209) (lf 7896125303430559924288) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 6051207677487115059220) (lf 15638241477) (lf 15638241477))) (node (node (lf 13758734477) (lf 1008892084880957468) (lf 13758734477) (lf 13758734477)) (node (lf 134702591025317) (lf 8265042151815214858270) (lf 134702591025317) (lf 134702591025317)) (node (lf 12396644407632502292552) (lf 747682759421771784) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16040943791) (lf 8707745990788493377558) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532423) (lf 918833290969448500) (lf 118208171532423) (lf 118208171532423)) (node (lf 499763) (lf 783720900679024684) (lf 499763) (lf 499763)) (node (lf 135804653068487) (lf 1071957876786708536) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577847487) (lf 7969741127546529169444) (lf 16577847487) (lf 16577847487))) (node (node (lf 4362346527) (lf 138546787237955) (lf 4362346527) (lf 4362346527)) (node (lf 680003) (lf 9298122879135705120814) (lf 680003) (lf 680003)) (node (lf 15101305045) (lf 1044949471886704648) (lf 15101305045) (lf 15101305045)) (node (lf 3391789) (lf 1044949475913236548) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1543626759) (lf 3375457) (lf 1543626759) (lf 1543626759)) (node (lf 25841409253391) (lf 9298077833243826683932) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 9298167925027583557696) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577798375) (lf 1044925283435839508) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745353871) (lf 918821190502998046) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855638) (lf 9298167906335885885470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 1062934733740933134) (lf 1744981) (lf 1744981)) (node (lf 7852679221) (lf 127554354970656) (lf 7852679221) (lf 7852679221))) (node (node (lf 5972877321) (lf 900825483422752832) (lf 5972877321) (lf 5972877321)) (node (lf 1466523) (lf 9298023798844391161900) (lf 1466523) (lf 1466523)) (node (lf 729175) (lf 1108015258624950299) (lf 729175) (lf 729175)) (node (lf 3195139) (lf 8781532974780047196196) (lf 3195139) (lf 3195139))) (node (node (lf 88255274378863047984037892) (lf 1135030259721961539) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 900818886755680308) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6375989279) (lf 882782497342226444) (lf 6375989279) (lf 6375989279)) (node (lf 3506485) (lf 1044953874765119568) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7305658333200028598407) (lf 3309943) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433773) (lf 1008893184392364062) (lf 1433773) (lf 1433773)) (node (lf 130306155323589) (lf 9298167929425630068808) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 1071984264596013076) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161191059) (lf 123156241842216) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 1135006070465789992) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007239381) (lf 1062934734277804054) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298262528114529304756) (lf 1107986671322202144) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1302683) (lf 1135014321366990912) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 1008900882047959084) (lf 12953559197) (lf 12953559197)) (node (lf 123159866671304) (lf 7969669054559328321544) (lf 123159866671304) (lf 123159866671304)) (node (lf 3293453) (lf 8781623046772594769956) (lf 3293453) (lf 3293453))) (node (node (lf 88859811120682653817520134) (lf 9297870667660967264284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 1135006070466281524) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709958062288) (lf 7231952416195958210572) (lf 123709958062288) (lf 123709958062288)) (lf 3440961)))) (node (node (node (node (lf 1597587) (lf 3539277) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 9297942725255005323292) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 963870383332311094) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990851) (lf 7305649321597894688782) (lf 1990851) (lf 1990851))) (node (node (lf 42334217805837) (lf 900809546141335580) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 819742001116659742) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644899552838074382) (lf 9298167936022699835476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 7969741119849947774998) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237015) (lf 1135001675037114412) (lf 1237015) (lf 1237015)) (node (lf 3825639465) (lf 138546787237928) (lf 3825639465) (lf 3825639465)) (node (lf 103366625961301253300994070) (lf 936838892849070116) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 729145) (lf 129757942218784) (lf 729145) (lf 729145))) (node (node (lf 86441664234464075638292494) (lf 112157702848579) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564855) (lf 9298059828740921819182) (lf 1564855) (lf 1564855)) (node (lf 999920077649821850) (lf 7231952413996934955016) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3440927) (lf 7674737348549831868472) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 8265006121918684200988) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 963875879145553984) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 747678904554356756) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980775231620) (lf 107212853608476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 918821192918990878) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432137) (lf 1062934733338279944) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946257) (lf 8781587010278994346006) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870386419851410) (lf 98966986162228) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516139) (lf 8264952087519248678956) (lf 516139) (lf 516139)) (node (lf 9076798002144061571222) (lf 127556637646918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 15973728446) (lf 7305739405685070168100) (lf 15973728446) (lf 15973728446))) (node (node (lf 6509830173) (lf 116555749425219) (lf 6509830173) (lf 6509830173)) (node (lf 1728707) (lf 7084369478396991160372) (lf 1728707) (lf 1728707)) (node (lf 14832804045) (lf 1062977064535949320) (lf 14832804045) (lf 14832804045)) (node (lf 3359023) (lf 8707836088069808390212) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764917767) (lf 3162467) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 1134992876326469660) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 918844282663174216) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 7231952420594004721684) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171593) (lf 954849988058832926) (lf 1171593) (lf 1171593)) (node (lf 101717107957927) (lf 1008900880973791272) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610133) (lf 81372115107860) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 828753594659684384) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825377289) (lf 105558351306816) (lf 3825377289) (lf 3825377289)) (node (lf 4362575925) (lf 900814490990870572) (lf 4362575925) (lf 4362575925)) (node (lf 5973385289) (lf 8781280757807751200776) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 7969885242734605287460) (lf 3449251) (lf 3449251))) (node (node (lf 125906229502117) (lf 138551552344176) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 9298059832039456702516) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827031) (lf 1071933684510359564) (lf 1827031) (lf 1827031)) (node (lf 3424567) (lf 9003074071839315427408) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205152082650513412) (lf 3219847) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1466419) (lf 7527046288075924013086) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 1135019264605536332) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 828744798566613014) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 138549404860456) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 105558351282216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771093) (lf 101165472088096) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986667575) (lf 1062957271447273504) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888187405) (lf 109964249645128) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091061) (lf 8264952088618760306734) (lf 16980091061) (lf 16980091061)) (node (lf 1007709) (lf 747672307484590088) (lf 1007709) (lf 1007709)) (node (lf 3244303) (lf 1099005863434027044) (lf 3244303) (lf 3244303))) (node (node (lf 819750800901554310) (lf 954848888546983964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 8265006136212335362102) (lf 40136939708425) (lf 40136939708425)) (node (lf 827459) (lf 8781478918390379118604) (lf 827459) (lf 827459)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p27451 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42a685487fca25f00ac26d50c380560f2426d84d71ee218d4861512da24644a638f8f68a24719641dd842307e5447e36386c91ee218d437a510d9eda3d7487d8f6b00aa445c03f876d10aa1ec488682cb223a3cd488f864b22123dba88fc0551ed6445c03f876d10aa1ec488682cb223a3cd48528f6b0cb60734101910904d63dbc2498e20a22b012488a511d838e194c0fb510d80aa445c03f876f0fe220341d9911d1d2a43c47b99123221944763b4887d22523d0488f911d1e6a44ae32d9062a23f447c886d10d1e6944a68948f730c9e42648918f34a253195c299870d224f1b3438d8f70a24b135c27e83c91e9d448e32d9121839a081288fc65b039a0bec1025117804600ac0139116a23b194c1d9876f0fe220341f48513027e446e1d285e30e79446603f8149004600ac88bce551e9e13f41dc8637222b10b41ee511382ca3b4a886c6572219444638c8f70a21f0ecc0e3865303ee0fa416585130e19443632981c707661dac3b7876d10fe1fc442a8861101a1ec41f481f50a26095488650fba1f63da2886c70d0c321b1c35d86050cee3dba885c3b30c9e14541f4510984da4182883c3a5220b178c0d5510385960cc2880c4fd022d092e125823b06b543fe002801109fe0ae408d452d8e1a1974235452b8a5a14ac2cf50fd85de3dca87dc1671da5150e30c86ee89b70ec431684db079115062a085930a8543e603a903ea1ef132c29f509b8c8213ec84d50f5829e3b4a879c029004a37aa878c64f0a360fa2877c06501091dfe43a877ea1db14c41fa50eb8012001409d50e9800a04f21f7c3bb07dd0b2603783f2858b0b241a482c4a1cf16dc2ec85f0a05701d481550e58a5e0fba871c42b21c318dc33450df8b1643761cf873ca1b7050c72081611ddd050e0af816b1c8d04fe0a18011027d43666c28ed7041e3bc286bc1cb0086078237cc0f302291bce2db856d0be11aae37c860b0de502ae00b80ab1ff51a9e35586090d4d43561a3873ea1a722243dcc8710f71434636d86df18991ef63fc87bca19f084c12f50cd8c8a07a2865c6cd0de10ba61a683470bba06b2171c2e905c60d6a103c39d0742081a864c0f30279431e1cb83ae83af0714017822b03ad4316079811aa1871b3437a40fb82ee03ec2cf50c18cca081a2fcc3b90b6e16e41ef45f78bf2162c2fb47df90f61f7a85fc5c3032142f60ba8192a177133436950a580aa429285cc2550d7542de32983e6a16b198435d43e787660f9a859c3b300c20fa2858c28506b542be1638332a15b012408b50ab9fee1da23d3c07f0f4e42a643f876aa13f426484f807ea14f424c41650a587660f9c851c07f2143201484fc87d0ed142762718887107321ec41c509b877210bc01f83dca1330ecc0e387ab100a07dc37f83e8a12f10b433448798caa19aa3afc75f10f142561d883c6a12721f440250918b221674241508f986206dc55c508d838a075a4f5ca35036e27aa71cc159029e059471c4cb19a1e338c0ac8147197a019467a4caf99b632c40a38cae99b705640a78cdaa1170a9c1ad50898dd61cc2843c0f3022d42161d281aaa107178c1d2873ea10316fc1e58482a0ff177c385873ca0fb05cc1c88125034141ee0b983930192068a83cc6e70dc6188a0d5c177035541de1cc85db0e7a19741bc85bb0e6619e408e446b8bb641d2232c4650afa11aa83ac3990e7d41ce2909071a0521e7a837c5910b1606b2836c5c50e65047639887330d9a18ec31141198232002408e506b839600f432182b703cd1d6602483d88eaf000c3ac8756a0d319fc22743f780e60fda3c3c87b0f0d0fde1dd853b0cc60fda833c3a30e81419631b83d6a0c70734831504987764122831c2eb040914061cf873a89eb13d4280859ea0c3073432d8202a0bf1b34177870ca0bb16fc243505b850a0bfa82cc0170279415e0798140a0ab0ee40e5804b0041414e265859e99b333642cf50518c8a012c1ed504f90fe1e9a826c41f2097196482250498a6210741fa5047808e0af408d409582f60252131c26904c60d6a1f8c3bb07e141161dd83f2a07f0eec81f479b8ba2175c5b4410f821e1e6a821c7610f41410610386610cca1d0281fc66707e540f63328204a07703e409d503981e604ea410c821021f223442b410b821e042c010503787760fda81ac3bb0cce0fda811c175204540ce3ff877590ea1dd2818c175204140be44688208fb31b3437747658eca1f62816c87f0ff940ae3338204907f223441f48278f2221623b0c761104d1ede44287b6908f217442350298ebe210a813c84710ba1f8a812c7df10f6209280cc1752031408e2e3902186ee064a80fc80110aa1ea280ec5c50911406e3e9887b0f2540662e483850325405e33c86a2a02b1a2c7d381671b4d404e32b8668a023158463646739de21c7478c46718ce2181c339486f8ec221ba807c0b9032540360e781d106b5402e0608274a01321f43fd50078e223c62802c7f50f2322143c840fb81f606aa3e8c8850fa1400e1de83bf0b3d400614082a0817702ec0ee82529fff0a1410cc21906f60d6a7fec1710b6a06123b3c767107e14827fdc193031e0df408d4ff98c6a19a27fbc87d0f551f263b287c88f8b21c43e247bf911a1efa7fac0f300413fce0bb81ac910722144414ff18fe61e8e446879a8f2f21743d147638ec61e5a0c8c1750321) (q (ReplayFast.packedGroup 6 0xbac8154d8f811e167a68fc06f206d21de015807e900b1994402462780e6189a279c4f30b3d20061dd80730a760fd23f3c65907e70eec03483f28ef7065c09e46c990fa1dea03dcf6b00f61b1e1fc86708ceb005c06c447380760212133c63704cd0ac62ed85f484cf13f43634193911a1f9c1a2407b9ed601ec0c980691b1e01cc74a801508e619642118ff91ee24394887419380f63dac0c980651d2a444c0d6c4390ce1064e6c790fb1ed601ec7a08d8f21ea3cd47ae90c300d6013c00980050022003c68f8ed302b2395487f8f7103260cc41d581ad221d092e308866a835b14cc09f85e30359064e6c791170ca6071c1d98d1f05960b9c17782e11ee61b241338329075a046c08a835b09f221dc81081931002092c42a88630f6218140fc867504aa088a133ce210ca6071c68f833305620d6c88c81f90f661fc44068f691ede195413386810d75446668f825504fa092c07550c3a186363a87ad0f51b1d444624990f31ed143d603890c2a01343d43864f419e8240246c750fd8c66140a810c87722493da6325849307cd3d3e30c86ba8ffb0b3c88e407b80f6363c7b587fd1bd70eec32c842707e514460e6902a8a1b14342c685108ffb3d7403d8d8f1ed63d048888e9522563cd4338843908623da47a7865300c20ecc68f80831da6057472a80f321fa0fa4403887f0ffa038c6f5803109b63dc415c86f90666046c2e19020a22b17742fa5111a22210e4889cf6902a63b4a888c085007639540a38ed2a1fb144c28a90fd02810f761dc83dca21b09641f390f3819a3db63bf88089e833db47a050f18b86063a7b6cf6d0ce143b6335909f8c121aea84cc6350df93db621c912888ff0ee4022847e90ef13f427f88771e9d21a629982ef027d218615c84ff0de91c0617783308c4f19641dd842321d917fe13590608bfb185430b802088ff11fc1ed456f8a66050203dcf6b00f618942b786590cd515be84f8f730ade426479a8f5d0c4e412c30986170c2219544348f6f041a3d0431386711ee6014c88b842d1e9e21843168f710c0217f42fd8d1f05961c0474a82e105ce43c40fc87ad0f6621fc3f887fd101a17fc1f3835b09263884132c2651ed943c668f825504b238847b6835b049a0eb413e4f6d847a024411146279ee618947b686270c523dc47a790f10c2621a41dc842d09f61bd483286ef06fe41b2878c66f085a21a284fc6250df94266312865b0cde444c7a090631d2a42647a7862920963db284cc42d08e540268898f4090ef18b47b8456f8ade426443b42f985e60be41ad45ff8c4a17fc39586f10dde0dec26b86a708a20f1243bc5fb1eba015443b86250cd515be7b686291e9e0ee42b78659226115be2b78f5c90ef196c32b8f351ee643ec88b909e8adf3db43148f4f0c4e3dc431285ff0bf643ec02a83b9222e10b427d807f07ba41943b780450fe220341f485130ade217e2dc83c7890e0b462ca85f480f73dac168807b10be412c32d8655078e3cd2434c7131ed10f1e1068f410a020f1a430c33107561cea380c64f076643c428d880b0e02215443b485f8c661bf632b866a80f701ec87d46b58cb21064870407ba24601ea159c80b0d6a2154434407b9eba01548898f4121e63cd4886865700f60f1c15990fa878f3dcc1978ed302b2395415c911085673db432a8f6f0cee195c7b986070c2a184c32981c707660b2c37e8807101621fc42a88610ffa1ec430281f904b238841598f4f078e117c06e8dea85671b247b8842d09f6447c3779065056641b237ec6550cae194c1d983e90a2644547a78f6f216e124c7108f730cee071c06e86fd1bd6181422f885f20120f1a88acf73085a15cc27d91118e1e3dc2886d0fb221a0cbc769814f02b23a5472a82b901e63dc40a08533221d4436886866b0c6a3dc4887c70f1ee5443617790c2a1eb182c33550f38cb6418c861d0f51d2911ce0ab8f6885a33dac16891231ed211cc89c50998cb2412e319866a8a0719e43524473a2463da432c83bb20963cd402984730ed621fc3fe871f1e82140c899504b8cb207348968f41100b0bb410247ab876200ac1e4476d8cf21aea328c6550d750b467b5865105a11b1e1dc91148ca33d7431986511e821db479a86c7004600ac01390f3222e3d3c72a8f69077211fc1ef850522211b1e32981c700aa1eac0fa8255076601fc852876b0ede1da443f87f110fa218440690991ee6195c88786190d8e181435886bb1edd1eae02a83b30f661eac3f8887d101a1da41f4807f0aae445c7b4476d80aa0ecc0e6865b20c63a5410282ed1ee643c438988051ed221f43b491188ca3015438f8f69222e01fc3b7876d0ed21fc442a887d101a1ec43018f350ca642647b98657224e443a2a1c5430d41180e31985398cb619aa168cf6b1eda44348918f6922763cd4029912d1e8211cc3b5887f0ffa180c82584191e9e0ec401583c9078e136c26e850309ae117c7b88e551ee637ac15c82d10082431474a45038762430a239c6590776347c03f815702c2008c01590f31d2a39547a784190c6e0f741ed83f50996140c23985390b3d180e02981c70ed61db443f88550ffa1ec40fb86030ca23dcc82584191e9e430e01583c909b613748618f710572395289dd1231ed219640e6912d1e82081417691398e263dca89bc7910f3944d6110835aa2673d3c898c41907e5) (ReplayFast.packedGroup 6 0x21941f584df00f63a647b0848f10e92ace31683c890e319c4438487598c604ac0938c0722722aca438ce25225201ec8928f3900f60fac894887101c621d402b90fb10121dfc74a8f63819602246f74e9587d6049c631487580ae3b446f481990112032c0a381530d92394c7af882d00763d8c43a84b690e3137c74c4863807e18dc1ed43eb8ce244a403d84df07d63a6476b90771d2a051c72b43eb80f6218c1f58e251c46449c2008e1e90c7218c01f878180ce02121f5c07b09be44a443888630c6e0faa286c78110650fae03d911d0a1a066402b8871109e038c7b291230112032c3bf88090f5e44fc2008f371eee194c12c83eb025607e289fc1531ebd44f61bb8190a2770e5c0d35139873a069a7b6c28701f92156033865b10a93a4614580fc8c03180484a4e379eda032a6e8cdd11d263a4471b80890062116c247805b01421dc43ba90930ffe2912899c5bf0a12166424151318bc606a288bc5b9090616542f84e7b80ce221243ec8310ffd218e43e806910c6445c7ba4e379ba238dc73d512d8bba06a2895cde91da205fc7294e3782fe38da7b2c491091e3d92894c06907e13d9e7b38f44a24f01a443151239bd210046f6511d9d2e10047495119834e09a41ce81fea0433a640cc8ed69d1f3a340cc8eca9c1b3a3c0cc8ecc948f116c84a477d80b6123c6f18f31223e0224065877d0efe40b44048a45a12a17ec1f344dfa23201948778009028204f41ce8e0d148a218c01d8039007e01ec7f985dd2042137c708848f148d446687780091c1a291401d803900f601940a0813d073a218c7f98ed10bba408426f4e0d80ca291443190ef007e002403d887d027a05041ce90211fe52916877803f0012019403d9119223a04f40a0839d224600ec01c803f00f644946e48e1d1c1a116c7f98e110b1616540bf818f09062912892c48f1ec1448e03290ef0012050409e839d00f600fc01c91190076291e03d8ff30b1616542ee818f090631945238c5b037e3b3c22d8dd2a233019488c511f9bc6116c798511d80ca0fc26f2cf3d08b6379288cc3f120ef41dc7b05117880e3d4a887d10f216d444e12c84bb03ea1ecc419510fa14e12ea87fc6330cd141de1fd8f5285770aec283504188b60f127b1c45108b611747a68f63201f18f41ed4f678e2e3e02286ced508023b4226fd00f09be2234247884f1c46383431b86350bce387428684dd18d5137e70f8f5f1ca637a424885e702fe3d94525884f21e218d463584df1ecd403e2f48c649ff702940104f6f8bba3fca727c5bd06fa42f2713c5bd031d2236247848d1c4d21c64388f74910b09b443fc661040521f643e8f5f07f63d4243ec40708023d3243dce4f02fe378a43ac5e50ae921c62008f6090cb199c1fa48638cb20fd242ec1751ff521560bb8f6e90a7073482046738ce63c8a23cc3b908f1213e32a866c8ffb01843fe414382ca050a426d07708d520a631b9096830b05c40c2419d82e606720d1c17303451fe62e3900e8e531c8c39441db838a076a0eac1c503a907660e281d8830f05c40c3418982e206220c0c1710301060e0b88182878b0ec41e241a582e606920d0c1730341067e0b9819e83f3071c0fc41f3838e07ca1f4c3b307d107d60e381f487cb0ecc1f243eb87660faa3f2c7f90fc91e963fc87a48f331fe43cc478d8ff21e3240ec85d10511fc642e881c8f1721743c547558fe21d523aec7f10eb91e063f887808ef31fc43bc476f8fe21dba3adc8550eb5202e42a880a8eef21543bb481b90e2206a409c8711025204643d88108fa721ec3e947e9910a1fa23e5c8850f95205e44288168fd722343f547db911a1f6a418c87510611dce43f8772800721f4001460590ca1812425c8630c09162642985888fdb213c2c447eb909616223f4c84d0b110d163f583448f9b1fb41a247cb8fd20d12141c7cb05051d563e6828280071d54001475b8eb6000a3aec75d000543ee3298061091e0f9a878c17521e143d632f83ee9ed3016c7b450e78ace439a872c06122390b261dd82c8840f073410350cd839643320ebc62b03ad42de03090b6a1ab176c86a5069877a41a283dc5d720f51d661dc8758a0df0e5c837506587724192831c07120c54126039904881fb05e407e4223839e088a101c1cd040508060e68200889f0ef4227418d82ea06320c7c175031d06560ba819483d3072c0f441e78396079a0f1c1cb03c507960e581e483ff07340ff43d987720f621efc3b907bd0fd61dd83f4851b074414644d5877e13520f0c1cb03c106a60bb81a8835f05dc0d741a782ee069a1edc3b907b50f5e1dc83d685f701c417d48018cc62002861c071225509960e782648bff01b42ff507f873e41fa828c3b920a111e623c83da90a3034401047ef8b120d143f78850a18301a481ec65f208940ae33c86a088ff18f423f50218bba15d27ffc39b1ffd1fbe42e87eea00b0a3c08d4f7380ce20123d9c7f10f650b7e16f835a9ee300fc21790ee85f7073417d903c9edf073410381a685db095409f8197019d098e0e682ed0cca0802102c1cd040a080c16f82628157171c0554805839a20127b5c66321c920de44288369ebb40141d443c987620f220fbc1c703ed099633e82649e830dfc1ad4f358cba1db2769c071039a0bec8604e21839a388274ac4fd0ae5395628e88438b12210c43d884e9c43))) (q (q (ReplayFast.packedGroup 6 0x371c2ff90611c660954028808922223f54419c0571b8e20cc02b8dc72186189c7d7816b1fd12b0e02b8dc708060ffc7f090e31f8d0b9e02b8dc71fda0b9c42acf830416083c7cb88551f5d0b9e02b8dc71ab218e40f381e506f62b0c7648dc91f2e08347d7823905cd3726038851a85cf2b0c7648d59054a0d6c1d582e706612b0e02b8dc702aa05247d782b51cf1291612282af03c12236333820290ff0384719487b84720d6a42ad0c3106720cc7644851a1863b2402b8dc71067053c795405d80ba0b3c0fb482f90721fb2416c28507360c02406c0b707891ece01e80670a351df631c81e48ee713741e447178a2e10041f446018c62423480f83c88a37196c31c91210406079c7ff81e48a1b19140f344df8cb64382065c64503c9015e02b8e7901963fa40ae8f2a8197137c06544f9807a0782279c3f9019719c47f640578076015c7f480cb1faa01a421280848197015c7f4803b01be38cc02d80e901c63f847958e0b091e13cc27c8f971cf6032c7b48fee89f3015c7f480e91fc213cc06f8e33091e038c7058f2b00b600ec06590fa89e70fec7f682671f8d032e04488090efe032c0cc8ec921de137e21c8fec80af037c719803b00ae3b2426f8fd500b6019407480e31fc23cac70585e70802123c04490ef09e63e5c73d8fef1ed220243bf80cd04aa41847f644f3891e100472b845b1f8e10c47f644df80ca02142138fec80af3cac02b80e91fc1015e7f680df1c6606640718e0b0112015c7ea84bb80d237aa02bc0570802123c28b8e3707c9122e27f811a890b171c0c843eb806e0f240ec84d720090f9e3b58769209e3fdc0ec908d03ea07dc1b3829304260e3c3e587dd05ad0f16242858f091509ce01a83c4848703cc42890c883f309cc43f402d89f213ca001c02d0006383c0fc8e2302a638420fcc3eb005a07e2001c02d00060fac26f82fb1c56389486187171c350236121867d01190bb6018845b097220bc416902d21262912159c665040502861108622805b000c1f5802d1ee6028476e8ed708721c4c76a40a1800600b47b9850d00ce0fac1fc82ed0872196c861820310aa0954884807b091e02847bc82b31d2d0bb601683eb00063dcc03d850d00ce0fe47c0805b091e193c1f388090efe0bb488c82b31d310bb617582ed03fd0ace0cc851b158500b61f5802d1d9a3b5c21c871f1da900b6286800307d60fe401684390565028682580a08567019c32d820304aa01ec247888520960acc17d911901423a5c2fb81990bd22b12050c48f0bce1804404877f1062028425d8e9d0d7e3a6a300c05b1ed20f9428b8e9c8567196c8258067110a080c12a805b091e18047a18f4b1e923d1c885864f0d7e19dc15946018e2a1c7c7bc402d87d6000c033850d0c0210bc03d805b091e0ecc1fc88851ea63df47b4880710122034816877f005918067ba8f6705f6054c74c402d87f2038c7b18def005a00c422d86008ee314141ef471d8c221a82286c3eb0a1a1c72046c08d04451436001850d1ec2374476890c302a63a4a050c05701411c7638e8f6108723d7a38ec425084e3dd2286c00300ce40d2067c655209502860cc80ce8007000c1f580a109bf388c0fcc4391c4902860018e1907d601ec0508e1f1c22179c1fc80e31b9238942188e1d08b6395c44688790c6a1c6471440a187d6109c712400380f60fac001842701423ccc24784311e6210e479b83f91d96179c04080e3223e378c04480310ee21df443d819721923a3a050c05907d6000c218843907f201ec26f848f21f6201c40487730efe07e476a8f5101c637b4044803108b6032c05081b51cad07e61f583f900f6137c87d8807205a000c21880e303f2179c2ac8ecf1ba600c482041f9a1f620343d988090efe194c24780591cae1144286871d08b611646f8863310f219ac6f9861104b21a940fc827b22051c7602c8de7011211740668f5504b218cc43c8f568a1b1c746f2845b08b2143238ecf3d0e3a1c5c7ac90991eb514366f887170c661bf46fa44df87d6000c218842708720fe403d8f5f1e9a1c7c79f808101c637a4044845b1ca620cc864905705ce21d2001c50d00063ddc79c40038006137c1f5487d90fa12e2286c00307d63d9426fcf75084a3d82001ce8d1d2a000c79c807b07d6151c1e0843b00d2038c26f83f900b21432001c3eb0a8e3a3474a83c1087601a41fc807b09be3ce402c81c701c6000a746cf651eee3b2c0a98e8c9eef0fac02d807b091e0fe487d88090efe038c7b1d0211ec53d9679c807b00b6123c1d983eb07f2071c87d8809101a1dfc0164e959ea60fac20d8f609caf42dc85384b6878b13741e24e539bd200c4729912b09ba028481983c481db0e7c1ad402d80ca038c6f780890196065c09e90c901da395c016875c9067151c768913f1d251dee1a590bc8ef30b840a0450d9bde408476b808908b6179c065850d096d000e0018dee8ee312dc05087791065000e22d803101120ec43bd800309ae13743b88e57014200ec0be90868ef70ec4044845b00061fec1e246c98cbe40da001c6c90006032c076877a9ba31c7c79f4c63874a21d62f18ff290e316e424044df892240dc32f8f7c87d7318c03d83eb10e2019c26f8e0f10ca387c7129109111a21d2631c87100ce0fac26f8c63010a00fc01c803b10ca01ec6e891091eca21d2631c87100ce) (ReplayFast.packedGroup 6 0x111c74e830909420c3474a8a6d013e130c561867101ce0cbc6fd4e9d8b7a0ddc74cc0e721793a5e74681889d2b1a3c2d8836705020c3436d8729110e22243e9881b05420a7c23380ff03a6025c04f8e271409382e2b385f296cb196c100430995862d245a08ae106120a0423583990bb61cf435686fb09822d945b5844715862d2425080e104f23dbc59b8a83072607b42eb8e0b05aa409424d4e938f9220aa747c4671d1b206c3ca488b8fe2222a73cc64303c5395e227859e9ca7222440d84669c6f02cc85e4e338f221e12715c6d918f1388e024900e9c3b15948084e198c761bc430c86a09c23011c0f04d5b80fa36ea561c3950982130c07080e904f6039c7b78ac3157229e43388a831b8e27d455f809f00fa3572561c0e71b8e09e413d80e901c213042618d5b1c222b0c0d88e129c23130c3384e0b966e03245b54d5b943a297406486711ab5379631c81e29ab7356c6b04dc78b7a40c26adca4d00fa28126abcb6b18fa027c52e4ac39586291c6ad80c916d631f46ab8a5c9ab72e9459b8a1d1aaf027c0d88dda95870ddc1bc86a71aae03245d28b37143a2b0c5de4d578d4e2dac63e8a5d192e2b0e04f868f1c112ace0f181e10c0e00141014a7583622932523c5bd21790fc603983f08ceb109c893448b81e60104245462580d63fd2279c65303e90ad637a86ef050a3d020fcc0f50519015e27f9046804f01ac33a8144804717840d540019fda0004011862501ba382c27980571b8e07dc7cb805303f2009c7c1802900fe1dac81685fb083e106415a8fe08c4b3f543128001004607dc7cb865309e6015c6e380271f0600a402981f901821ab46ab8d5b00fe1dac3b4904f1fee42340ec90e503ea0d9c140838f04261f2c3e0825e8c4b3fb43128de48c93176c39e45fb80de40f214cc4e1156507e6011800100ae371c0fb8f970416009c7c141f780da07e2013c0011c323fb2011c0571b8e29d47cb80270046082c14c80471f05008e7f68a751f2e015c6e38e3300a22b0c0118fc7005601fc3b48ff70bf607dc1658e110ed6413c0138e0f1f060cbc318828f03b117ee7088ac300ae371c719805100463f1c015807f0ed6413c01385fb1fda383c7c181d9051e0cbc02b8dc700463f1c0158ac31c66014403f8a751f2e3fb432487691fee0b2c0f98255148e19aa708cfaf00ae371c0b28f2a9ba3186437a4ac380ae371c0118fc71fda10247f0840b1bc63fa2011c02700463fa41338fec8533009c53a8f9700ae371c105820d1f063ebc14c8fec8047015c0118dc6905342e40fa43e78c263d3a013c0571b8e39e4013815f1f5d03be31a8878818b191402581e4804f39e47f680571b8e37447ea8a751f2e38747c1820b000219540138e3300a22b0c03f86c700021da48498ff70ed640b453a8f9700ae371c70e8f83041619541828027038e38cc0288d571ab638447ea83b30ca643ec85b81f51fc2095406286bb0eae1824077882907ce18c47e34e119c223fa421186709c23015c6e380271bca189431b8e109c3b000470cc63910f138463b98fc69c1f011c14c43eb8c620faa6fac5e11fe537ce367828c9bdf210428e4deb808a0f626f4c64500960f7a6f3c6810445379643c800094eb000413686611fda21e4523d09f0001291630c86090de921fe012807e800300047f6485189fa1d6223cc6370856011423c42b590aa3f1a14cc639056a079a0eac29903a91ebe31890948593196416442e78c9a00946f541d58c5e0762000c6710f5e3e0c52283f900ae371c0008e0b004a07541738fef00fe1dac816885510a23f1a42ac631148d1ebe02b8dc70002382c1738fef0d8e215432486591faa1ebc43f8fe0948b3f84363841f1faa21fe7f7864b00ae371c0008e0b004a0b9c852849310fd215631c866a90a310647ea864b0f5d20a6215866c8f5f009442a477f88921a12206c28506010816401876f00fd075602b8dc700a601447cb85ff1c6500060738000819b19340fa402382ce3caa000cfe100463ebc0008f97019a075438f8fe883ab015c6e385ff1c66014432d82e71fde20a47e3802b00fe1da48498f691faa01d483082690e75033602b8dc70812100c7e386b51fa900067d782e71fde015c6e380530c9a0374719849104b207d43d7877f019a00046f68409081a057c7e38fe904ce39e2011cfe105ce3fbc02b8dc70d8e008c1d58f2b0d8217a40ea8f9700a608146f748338b761cca102c64d0922444a0eacf2b1fc20b9c7f785ff218638cc76481a70922066453a4023804621447cb402380ae371c7f086c70046091c7c18029044a0b9c7f780530c9a01fc02b8dc700a600a43b58769209e3fdc0ea81f7051e3792011c205004621446fa8f968047015c6e38023005207947c142058d8e20cc1738fef00ae371c6ac86070c723e0c0148de71faa08146f98f96840b01d4102483380ae371c6f48a451f0600a46f38fd51bea20cc7cb4df585ce3fbc02b8dc71be737b46f7c0dd1c6537b632680531bd7096403f90ab03e937a601180411cf2379c6e88fd49bcf0b9c7f780571b8e37263258855891a4292173cfef00ae371c1738fed0d8e3724705804310a937267f6800500ae371c6e48f9704163e0c0238e7902b23caa6f2c2cb0655378e21986708593107c1644dd38cb2108c3374dd180ae371c0a481611d92189c7f44dc980ae)) (q (ReplayFast.packedGroup 6 0x167a5a6c5610b5603fc36a8b4d06de3d8c34788871072139c2c18d8d09423d32706c4c70a9a139a6c6c5b11ca63d8a245c89f0666355444f89eb156e06e48238d8d169a2f1470680e301ba122c57d4e0d913e2adc4f581b9208e406471386ab09fe17dc55b889f0372411c4f58e2720321aac27f8c33178a0c846aa8b4d098203a48478e192029363681180ad008e389a245c1d3063a386c6c68e0d02b2059c728848b1e85411e0db8c2e9fcb17247f250418b9240ce1c287309ec317247b050238c8607a2229c58308a61392810cc2f0e9a30c2808c5df0e793a3e2238e8ea00b40640738fe69fff16f42fa4ff58b7a0ac27f7c6fb0e793fb61d1873e9fd302d480c4fe78b760ac27f2c38503213f8e3a78fd49fc3025c2334fd58e8e31e20c7c0b5031d080633282009f8f1a1c7d347b58f7e1ed27d3c3790e653e5e03681fe9eef084c3468e9d813e08ca749c21303da096a12fc2130192097a6e8c7430e9a31da635c5df20e931961b381d3063e0a8a62ec63f03c92d760648b1184be3a4c24d4a758c763744352489f913e355455b8a7503722c445cd8b5d0d1a3d4462e4b1196222e6e2de8e9d05612c461bb8f51173640640c690bd18ee1a9c2e18c6b0aee158436c8fe70d560ae47d3832716212e6e7a88c5d04f22e6c07380dd18ca19c425380c91c59381e36881f8913f2adc7bb8a750362228c44f884d1c0d29d655b8a75156e3e5c2de8faf84520ac2795c0c91e553e5e0dc8c749f071e5c12f4eaf9d5e3e247bec07103fd3de631f81e29eef06c40dc8a4a8f2f1e5c3e34ab7956e2ae214fc5b7053d3dce1bb90be956f2adc3a18aba9ecf078c321863f0e693d4605a9022956f3d447b38ab71542234646888d510993d9e3a68ab89ecb084c1194f638d1e16c43944f61870a1cca7abc7b70fa23d5a7afc44708cd3d6e263854b0a413d662ec85f49eaf08cc1a182a09ea718ec2814f4d8bea17dc2ec84ff0ae535567a68d551ea31d3c55c4f4f8982395a7a6cd5504f62a82764c5bb0706176c1cf87330e7a1cfc34a8ec89e9713042dc85f09e8316ec7394f3f850a0b0a79ec595090d3cde2418f338c7a0f723b2c2a10eca20f2798c44708c13cae1c885d5025e1bfc0d282d71dab1f7c3cf4ed18cc20802767c5db111538761c08e1c9d93197408e4e9998623a563a18c3281fb133c07e4e738bb617ca72ac799107938ae3a78a4c9c3b16f471b4e0b8bae03240d24e078e86293a700c0b320310b560f682d49b9708a42fb4d5b888e126a3f0c7c50fc135560db81b904f627ac6aa85bd185d355e821849a9aab355471b89ea9aab0dd41c089eb93d606f40d88aa08f9b0a040f687cd0f8a096a693c3a11d91317e33183ee845309ec1144ac382020612114cac304f208a4366c46b0b6e0a7c296c3990bb61cf4296865d1e9d119608881908453130c260822908ca17bc2de85bb0d9a35541b9881b1c3a19c43538fe31e32349c62f81b115993556070906e9a4f1a9c7f18c5f1a4e34f60818e729a4f1d6415c8fbd1fca0f0c7154c5f941e22263478a6c8d9b0dcc26084c31912320452a881b0ce2387436c8fe502060ae473944658982130c693846501d21b3240dc399075d1b3658c8c811906317c2a485730ce2356a232c22906e63a6425084c31586130411486cd1a4e34f42d887230d4e206c073846490372d245af8b6b16ea2dc45078549088e174c37f83e3098e05c472a44658b620dbc3478d5508ca323463689c11936154c1cc85db0e7a0f8c7038f6b1c0111962d886d90e52222440d846708ca111c1e18c669aab355c04f8447149a28c45338a63078615242e986ff07c6131c230851d107e205269ecc9718f230945bd8ca1194e111c1e185490b56174c37f83e3098e14746aa88409a4f130c2608ac3045209e43668e0b1a7a17642f98c79184a2ef465083c308d60e6439e87070a521aec304867f165a08041eb859f03da349a69ec229098613043668e0b0d4e34f45b8868f1d3a298c073809f0ce2382269ec2290986130413c86cd0bb217cc70586d908d60e6439e8e9d0e0e34f438185330d760f0c07080e7210a18246338b5f173a293455c86ef013e03246e54d3d8bb211ac1cc873d0e0e1c0c29486bb0c1219fc37783d71a7a167a705c5d904f213042618c5f1912320423583990e7a1c1c36c87030d7603a4304867116321bbc03e8dc29aab205c2318097013e371c53646cd86e61cc439986e90d9908a626082290b760de439887330c761b36352861b0c3a2132278c83909c51336278859e888b0f8c29244138b7a44f21a2c12b05ad0c2644486db0e510a7e2ec8e0a84530c2426086a71586130c25083990bb61cf474e822918ce305c63e8a5d1aae2fa464b868f053e32342db85f30ace3a5436d852d088a1b342668d550b3d0a7e1e1829f1d1a119214fc3670b56027c083818884533a741cc8309158613042098c1114aa2f8c644828102e20db42da830d0e461b6c14f87d70fa61d8c443872902020624114834507220e3c55f8ba51d93035c7b7488b8b6e17ca14fc36d053e074c58c44139d3a176c1848ac309861284223841306ce3b246128a310b621a3c36d809f08ce222c3944413888e2f745148bf70b660db404f868f08ce206440f881b10221e644448189030e1ca438c86d917da16dc2f9856717e205641f184129d93) (ReplayFast.packedGroup 6 0x40cc2bb80788017032c01d803d069a0d5c005863b215d002e1a683570d4242bc005800d1aaa0cca065c59d0b2203a406f80cb010a038c2fe85e90c9e1d5c24187a70d4a09dc335817b02f202142fe859d0b221d5c2418203100a00842cb8419084a1c5a20cc5fd0406164404283f90b2e1db420c85f5119520161fc85970b220eec3b68419223e257466885f1199a10e46a247a782f205ec88c47578b2e1644218842f22121c5e2f888991a1d193e0bb827904f6412c32590912212106c3b68d451a1e33540cc8ccd11b1192e1a685910d4e1a9431d87308bd305e40bd861b0c3a008220cc8b51a11032e03480e9010219c406581771a8a343c2458d3f07f634e48808cb08197343c0a98d488137197435d407999c605346a4407784923172012c077004a351c03c8cbf086e353203cc0251a8e35346f18d4b02ce344203bc0251a8e032c844807719ae01bc031807880ef422406580251a8e01dc67b806500e601e665f8d41080a026c6a64077804a351c03b80e9197d01de2f4811f0196030403c8077083244922f4d089083234ec065807500ce350465f84051a9a352c31b865b212d10660bb9077083232fc1ff8d41019601cc67b814f1a21106601280e91a8d032e0658d4c83eb190485f40cb804a351c0748cbf209a35040bb8d110916101404dcde31a9500960128cc901c607d404d86b51a99026e0658cd7197e026c691802903ea35042478403083234d42f490a5041634ac6a6865b20c618dc84b8cf702ae352a2f4c64b0ca6193c6a98d2b1ab209b41314419997e350420180cb19ae123c04d8d230052083c852864b0ca6354c89c8d2a87d305e40bd81cd00ea00820fac0251992038c65f8d4d03ea0fa469a41f58196335c69d81f51a820fec02d809b1a4612842c8859d09020094664817502f6083c0af81c719ca089402080be87d334440658cd703ea350424785970942026c69185910bea17a458e910d0416430c69541f58136348c69d8631006e12842c8859d0902032c66b8025199205d40bd80e3197e102402881f500fe071c3b58225205a413c05f83c903b201040828ce483eb026c691820b041e34ac6a688051a69071e3188037025b1e9c84640cb804a0374664409b804a33242508247008616740ba859102f602fc0658480804b22a466b8419004a09ac6954025921a32fc012820d1a9a34d40fa8e0f19ca243465f81591a2100960fa81cb121a32fc4548cd7094216742c88097090e05e40ba817b004a415469d845b11ea27f40108047227e3442012c02500a601fc3b490931fee1dac0e3859d0b22025c243817502ee01bc0358d4119ee0ecc32990e507d204bc0968a7313c2026c3ab41f583ea3532135c26b1a0d07d64548cd703ea17fc69541f59a46294469d8419121a32fc10581f4883324348938cbe83eb243465f8053004a22a466b817700fe1da47fb909320ee05dc20c842d1a82352c32990e50e2e0fa40fa82cb19ee144c12a802694a3243465f80251152335c2048855100617fc3b78d2b00a62636105807e921b22a406f8cd69153448c65f88a90922123c6a98d410cbe01a482284271a9922a68918cbf094216742c88097090e22a40348d41121a34ec04088631a99243622d83fb0102316a454d123197e12842ce8591012e121c0bc817502f622a469d845b131a2942454c09706b205e41a6817502f6442482a88a9131a094c04f890c94a3264452880211a2200ec89fc17f19c944e6442807102aa33da402d0c30cb6165c2cd8075100a411481b84230a7d44ae03882eb03fd449e20184091a8244966a686b51a75448e03c80c1012e1284075511f82ea05dc88989ef947206dc4f75113837a06c4552510d82ee34446a08cf70332123c5624d43800a0362683c17b02ee01b406c4cd99a5209646a74cd399a23336248848f1a85232e0bc817b02ee122c0418899004122d66668cc31a0e344c67e8089091a192c02d910c913305d40bb88cb1132070c45a48cb837a06c4465495da22606f44ae488d80ea2232668c59d0b2e16442cd8cd319b21234668510182f205d4880511d8cbe1db222bc4570fd5258669c89611a7d4466306860f0041442e30d860d097e1a924b0c3fd1a912576889817712ba233c4b0896b036a442a889c17502ee229c44888b9115a22740dd910b894a3422328c6790ca144260bc817b077200fc010510387f634e2871c8b90362239285fc429217d43861fc83ff207a34fa85fc4fb07ad42e602486f8a11f18f484750ab82f205dc298813ca14f18f4214908f88ee0f6a2fec17902f617f2844c17720ef122c688506f8112028a82bc2052129411e2978300833f049c0cf50338b820dfc8445023856e078a80ac09f030d363625285a5013e061c7468d8c9e9b18f431d85069e8719fc2cf4e538b522b0a728d01900823f9270dc133026e0082284c4cb0ad2142270cc3b9077a12026c6c5a51ebd355637286e90c452d361ce85e1027206aa55bc6130c0e1bd224bc49713d71d844224599873a04d40d340b98172065211bc5990b2a14fa118c237067208c244fcfb71b6e0ffc7e5448b8916227c3a7908e89172adc44f81b9208e122c4f585bd211e40cc74a448b913e2adc4f581b9208e16f40ba8d5509160df42328a47032230ac04b80b5184e2d3461986e90bb639cc2b987330d4a19e433d87390a52)))) (q (q (ReplayFast.packedGroup 6 0x18ec2a141c180d6036209dc631006e04ea0bdc65300c23fdc4144145806e18c4846413ba12a407c84640798856423a03bc48f2149018e02181c0807b00942708025007a002c0318077008e32f46a4816119c5018e0058cbd007a018c00583f500f233d40ab8d4880f305e42cb859b02ee01c417d82eb1c4214f40a24063807a352438f8d32807b002c2ce8591027605ec01e863f00ee0924021804b090601e4031826b0495018e0318cbc849704ec01e80770086002c075403d801605ec125803d0c0634ca01ec00b02f6092c301803c8497106465a8cb7041232e20bdc59706a610740bd824f0496001403b813b00160d5c1fa417b8496001403b813b001605ec22884e107ea01d40368511197a353c66a8d3f1a8a124c2018f69101220c436084b889c3165c1a9841d8c66033c20dc6fd0e8105ee125800500ee04ec005817502f602fc1ab83f50c6601e21abc06d01d5092e09d8179069a16440bd841d06ae01dc12490552046106c39886a680f3092c03c4357883a04ec005817b02ee0d5c338866b085a18442fe841b0d4a09dc127842581b203aa1abc13b00160fd42128203111a17f400583f504d603ac1ab8045087d109609d800b07ea09ac20e8277084a18442fe86a5016203aa21ac04922010d5e005847f06ad109600583f5027609ac0e6817902f610941dc8021008a03aa212c00b07ea073409d817902f6109401083bb087e0d5a212c00b07ea418c13b8279110a04ec135841d069a164420d86a50d4e18643988861084a336c6874425997632cc65684251981107609d800b0c0e182431e86330c7e1e9c20d841d07eb0fd465e441b8b3a1644058848287d301040754357997a17a4687413b8836179c09d8433097e0d5c1fa83e90c0e182420ec20304ee192a1f4c5e7027610cc20d835707ea002c01e8d33097e10a4073834d0b22107413b82030c2618442fe83e90d4110762f3813b0866106c1ab83f5001600f469981cd097e10a40738179069a16440bd910b0d4a1a9c010861907d30134430873086af04ec25f841d08660fe42f3841b01c2039c1a685910c7e092428186a50d4e18441ab90230e610d5e031820304aa09e468781651a5a34dc6678055086904ee2f3841b01c2039c09d863f00ee09240238de31a1e05dc245817b02f241541ac817506a616442cd8d39198e338c66a90e107fe05fc69f83e91a66408c87c850f1aa2336413a84e1143104ee2f3841b01c2039c1a6817506ae05dc6f183f51a1e22142458d4f027617a423b863d217e01241638d21198e338c66a90f91aa205fc14d8d3f092628922f4c17709160fd469c90f907fe34fa09dc3f5039a05e40bd8021214e0eec09d45e78836001403b90a70bce378c0bb83f51a1e01d409d848a8bcf106c002807708660fd40388d0f029e33d2288c66104da1db221ac4932222022488f8cc28837002c6f18cbc80c7018c69944198832083c1068d1a883334941058d1c87eb34a41058d2087d30d4c1ab8305041a34a4333851100ea412482383f4827734fc1ff8d3880c70834694403d997a083c690400b82ee018c09d848b007a073403391090196002c33387168017002c01e80670276018c0bb848b01960fa40e6910922421c5c033835306ae1d5c81a43e9839a019c884903f12c1032e32d90fe807b04ec20c803d0ce2032a09dc419007a018c2cb85910276032c21b8431087217c42ce859101c602042f4413b87d2019c1fc8063083610d42cb859101d204ea21ac353069a002c1d7441b9cf609ac2f384350872447c6698d448833018c0058419083634ca1f4c3bb01060fa23abc531208d179e0338279010617f4101441b9cf6019c2cb85910c66196c83085ff0cda333c1fc8437084e10e46978ccd0be234c42f389b104f2232a20cc00b0832037c6674419801634cc031841b00ca0304692859d06b205d41a9859101d2038c6978cc50eae106413a8d3704b212444948b33142e442404f848317411d5e0748d2f04ee09ec3288d37084b124488f441b801634cc31980630b2e1644676819901d2106c427841907f2020421c827b027717c409d441b9a5e0304692835906a605dc13a8d3704b21244544441981c603a4319884f21fa10c484841c18c7e09440f2413b82ea232c09d81c1036606ec45c41c1913a06d44b5413b82ea05dc467889103822392031cd0f00c6180c67e4063801633fc1048062819734841048d2880c700f467d400b819604ec005835902ea0d4c0bb806300ce01a40328ccb19d633bc67a80cf19f209d412c8493151206c450b413b8196002c2ce85970b22166c0718419084a04ec67a82ef083614f47b88757086a15ac2f4c48307f2020c2f487a70d4a09ec4ae88ca8eaf05dc245871781d210866a291031a7d106e00580cb083233d407181772156352420d8085091603a401f8d45080e34e220dccc71a9216740ba85970b2205dc210841b090617c46a28d3908b6179c327ca5303622af209dc17902ee04ec67a442582f205dc09e8cf4883318cc338866b010617f2065c00b02f205dc6738065027a04ec17780cb1a1d00f601e8076819719c42cb859b084e10e429e400b801619e401cc59706a61cfa005c0cb0016167401f8591007203a4241864a80f318cc352400b819600e401d803f0b3a165c2c880e9010609ec241800b0c0e1a842fa86710666) (q (ReplayFast.packedGroup 6 0x43365f5854d17dd3b56368828c85ab0e4476a425b83da0c5412d82d4a17f05c40b989f299f3040467c50af88ba1ca2855cb2903a62dda853c6d917d542960828e0ca13f1e7c3ef8cfa88cf16ac233509784260d9c3e54cfb85020c2c67d508f86d61ca2846c58120f93e0e3e882a082373f94728811a852b1edc3e58295045d32c66588c8716f21a346544cb19f061a246584f839f062dda367c6cf11e942261c1835a999f0da4667904aa0ef1a5434d88e49a770e940bb900d1a761cca839cf430135418e18582d69a771a5469d4c9f8dbe327a660c5571981406e80d881aa08f0da4080904710351be672090eb0df1415607f829ca08b187c00f828c88570e0c2154cf9820a2982667c10720891b76093816c8daf1d3c56a464b873e33e2302c6d70dba18120d7c39d035d0a4e7b28ccf0c9508b6149822c87eb0fd43c9427186b6024613880908f171e2c3eb50538e862fca130c63903cd0976130833f04b9412e1b485af020e061244cc391113141261008ed10e811436025850ca08f1e4c3e9829c9dab04bc2ea82d71daa0682822d01b054135161bf8d45075d23d635b88f4a07f001408b4cb786fe32dc39a5035a10e3b2a811c2c3008e0b0280fc37f0dd6170439a5009a012318a80ac2ef1251402613790829ffb0dcc7f6c329075d3e0e3478c849ed70e241d443c1878211a27b4c12b024a2b427b1c6190c221c3279ec6650e193b2e15f864303c921ce3de8872826b04d40988020944b33bc5124de78b7e414a048c0911bcd32662b08c989ca717240ba8f611a7619e48414e378b8a41b43498d3a8173171c1be80b8868b1bfc1a2488589a6167a0f5c1eb11092e863cf83f58f0e05b2055c46506fa05d42e383f501562e82719c6d904652e865d088549c4305d480185c71335190e15f8643058528965128c5684670dbc1198df3a1a61ca2454c285115136361098d4e9aff03fc7f24ca5a0fe3292697c5d50a9a34ba6bed07f194535662d886890e5132de160863f196d2cce599835a9aaf084c1164d518b5e35426a9c45909e53546081856109d906be2f08139035d353e3578c5c9a9b1bfc263854b025e14826a5cccf0459346e68d8ef09a93178c8014d298caa34a2233c4670b06139a6a3c6ff098e16262ea858882df38cc0b74d3f8b5e34fa6a2cfe5057241026a0c5af06c634fe08181849a77446c84185e30cba33d269cc325064e2c1269bc1031c1934d6006801f022d34ce1bd86e90d361cba698c3711ff934be26385889a5b177c7f64d2b835601ac7f9441b90f2106a694c6570e8134460818d109a4b199403682029a4719ac43c86570e75348626a859e9a3b3474107820d1d9534766bf82091af9346e771820d1b09344672a8e0c9a13195c8044d078fb61e3a67fced104021cea67ec067224132b61d18cac99f7049416b490d8b86243217fc26d05fd214e2f183a510a533966728c2299f31c2c3a04cf7812e0602342cf5d030116762ce8684995b1ae435b8cac99df1d1c6774cf5a0060472677c74f195133b61a8825299d737a47744ce5965607b45dd4ce383a20a1a66dc45f1f3133662c58f3c99af08741ad4cd58d16084c1174875874a030443a4cd3a0fe313a668c5330ae102e608680b8999f1ee43ca4ccd80e2080a665c6ef05853326084810d0041331e2eb907c90a7214c0368874998b1fcc3d1907b1925330e303909e998304ac0b6435986aa0d2c1ac80a0997f0d541a582c0997706ac07d8140997330740938a9c85130a243694cb785820b0c02381e4996b273c4e9862299631a2c5b14287850e008209dc209027532b61bd8219201a0a243114c5da0f60e4c7c1406380c60b1a472c70911c92e86084802096671124225822295870e8c384870501434034050835a8087010c3be46ed85120d6a323c6ed0c8d2a2630586070e19219643282c694e70d6c806821d0c4521ee7f883a8854b0dec152887a94a3005c0a04a258e86315250cc78d109107fe03381fe84b70d0c12d4a178122088a4fed11b0136420a4b0c2a506b5257635689298bc60e943a0490d8222065247ac6b90c45239638286228bd3170c2f448d9843a1dfa465c6b70efd22d6356908291530e741ad44978f4a125a232c37d08c9226609785d503412216356825a90cb0d5412948638552094a430c7f10f7521561be819085db0fec17644538afa114a419c36d1b190b9e02d911080b3016417340ab800e02aa414c1bf1ca5067e2ea819e90370da4561402f805e2152300c0370c011dce01a87728ef303e43bc428383920a0a3aac1c90ea91ebe1b6864a89e700dc3d7406180c213ca404c37910352016205912e853300d414c47f980ca43223f3c36f1ec51e9e1c08e3688cb170c232477187763daa3abc3971edd0fd60ba87f883d318fc0f442ad855a0fd21abc64106ad1c5e1bc88328dfb10c4431407580ea2192333c04b2199192e2d990148bfb16cc7ae90148bd3064485e808b0215179e2d6810306e206122cdc5db21b9162683981a08a87122c1d2847c89c3175409381a0892f111c2d5858888fb3fcc24544718b8e42f2215c69f20d909462eb873d0e720e1c3568d57034507a6021825103d10b6e238847d0b3d0b6616d833d05b1081e10381aa8833125c28f43f581ea37ca1f5d02d209e0faa1abc0490ee10bae21887e684d700dc31883c88497) (ReplayFast.packedGroup 6 0x117c4cd46a9a36240cc4ec40e5a15603fc7f2860d0c3e0ee41df80e5127a1bc408291bc81cb03fc79488550b1638847f289d908ca26f436c85c70c3e1834377837d031a056430d80b3235e1aa40728dc49e5303fc306861f2376162c2e485c30b8e38844ec89bd020a24f41be86ef0db2186c306818d016646bc3548f28a36b45b43a050ab917203fc8558101127a46d4718d1b113b1125e2eb8173098e125c8a840e581fe26f4082893d06fa12144cd861b0c1a3f940c680e50166036c35491af136227644de860d0776187c37786d91c623f7c2478fd2a37703fc8e089bd020a46ea8e0c0ff077e0ee42e1850f0c1a187c2328fe50de106561c28194a37f07b413c892ca37b26f42e1850ea377215449e51b986e60b0a8dbc61b0c2a007c00a8331028237d406b86bb125115be00f801505de15ba0c7c5c7031d46d61dc83bf0dd646ce2e0850ea03b0ffc6c242d585020c3437f82d48d3f0ef41dc869f016e40728d8c61f0c1a185430d874319690b0e1428329058546be4ec868f122d233e44e81bd119d42ae08189bc9a3b347485551ad8c3618341de83b90902120c12786a2a2d306fc081916892d710ec4b589718e9a25c244ec1b7036222728d5c5970be510ee21d91a98c2a1834335519ba302122a46ac1750b7a0b9221dc8d507760ee48cd84c30875466e7a0919aa34b3e24841519b9f7a261c4ac874b1315438e87189a10d1e2472871c6890d16242a46ac5f71f7a130c4c380e104f209ec4bf8757124e241c46a848b1b1923163a188c49beb0e5c6fa4fbda1c63ef41dd91a523360ff42038fcaa34f16f42f9519b87760ee47d984011f6d438e074919a9faf45648714fbda3360eec1dc91a51f9a03a47eb83fb1f79466e1dc83bb233645048d2c3f9231d45068a0840508163eca8d1c5df0b3d46861fe8daea33f162c83a519d88f640628cdc3f90c2a18348cd86691b75466e306861507f20eec8ce83fd23354676306861507f20ee43348daea33719a46d95199824e38d28cbc6d91e5146561d08ff2a327129c4564e198b7238628c8c3bb07723bf41fd8f06a31f18543068668a31b1e4c41c84e49dff117477f518ba316264425989b4a317129425689a085cb176c80142df85ca0b7a308c6070c221a924ffc105020227fa4fccaf3020627e28c4c06708e504b602a802902590b9e04482e6a30317742f945198c52460228bd1891e31145628a8e810a323c3228ac5170a2a3a2a8c4cf1108023c1a8c3c5b70be10f2601b83c8a30b16ec8bc5181806246028c1c4c7105e3832850d0a107c907a615e81e8a303117c84a517f9e7245f68be81b7036228fa8becaab037a27ca8bdc53107e145e61bc8730a2ef06a4245517586ee0632348c6390492078a33bc6bf0cee08ac34843e980760fa28b9c38d06be0a041d4819d0fe545c608183f51a7d36360648d8ca2df17741cb81aa8c5f049483e830b1741076e0158629079100ce019862f03b545b61bd821919ae1aea032c06508e514de29b8c5e8973123c25c498d80522632021c247008542ce32990b2a1573b3476f820b1b013e2669386ba9e7742ac5f94d978412365a6cdcf3b1b26369c1048d9a9e773e24107820d1e753e267a3820b1f1140fe008903ea2d71a3457151698306459e41385eaa2cb0de43975163903644dc270516187461cea3bfc6930efd457e34c86e70e69353e0648d4e80db01b48304d4d8baa35328a8c1b722a1431e1bb90c691970884465515d8c6a14e2414c36910511f361c787cc9eaf0d9c7ab424380d6090a8adc37d1992338c1635159837206fc4485157837206fc4f0515586da061a8a9c64107bd45461c684e090cb21941ec514fa28236ea8a6c37f0e69452e1a783470581376622f8dd8a29303dc08b51478b921cd2486c37d121922a60bb88a8a28b33240c8514386c6061a8a0cfbd07fe3f3289fc6350c720b02022c04507b144e6081816c90cb012c43245fd86da17f2897c37f1aaa1cd2022c37d021a01140c651278b8a1202892c1171d9519962e38480840f19947698206816302c40104f87850a0e7c17e44f784c63e1c19844cd89ee1332400c929074a20040d54a7386f629ca66dccdb1f453e1e1cf87409e8b1c8c3f44f398372070c0df89e89b3318f41eb4961821e0682157c2af12c103b614280ec9b23364479c8209041e366279ccf87041636926c8cf451e7208346c84f8f9eea36ec1058f8e90cb0dec022804910c9448e0938e8499971e8c83e4287a01a0a1c1ad46138c26181c3774471816a11c250bc37d02ea186450b86ec8c87190c665511f8b9a1472528c00f14a144662e187a6833b0e4c0b9819c9c6f0e9471b4293813e1a3414951119d9a37947784f53a0823d4c7b0510d8c761a92884c7b7045d03160628f7921af435c1e24fc78b223f1c01e510383622a02822c5c120f21cc219bc56102da1e0c3c287db0f220b5c19b8d3e999f1b7c66742578aae049c5d084e0833b1e8c3ed8193033a095c1694f6982ea440a65ccf6919711b3e82286cea207172467a509f8722427a853c74f12d5327e8538c9f17e9429e36d90a681f303e41ad4e53874a05d41c2900d1ca50bd6177832c81f30bd407c5101a2360ddc86383a50bc606ac177832ea1c307b412e87e105b143762ef873ea1a7040c5f54ed5851a0d6a71bc177201a38da07cc0f91da9))) (q (q (ReplayFast.packedGroup 6 0xa1e006828691bb003482248d5801a3322462c00d20ed04d60068134917f003447a40ab801a02aa458c00d1959028600680a086b300341ac48ad801a2392453c00d158517a600685e89147003470d489d801a3552085c00d021522460068ec884870034121487f801a41e2426c00d10990476006811c8c4700343114021801a008243dc4091aa5146e023851a90e300fc1ec473b8e7621c459e8689168121c6347868b17c51cee5f28b430d1a2fda337c02f215221fa118c053131903960729103141903ee84b87f481ef03dc07d83470321060e08181828163074c11840a9801a02a40584615801a02b47fd43e987d239fc6c081491c810fa671c8d67028e35ca08ac00d07d2008405281148c1b0c841928af0887727fc4fc43bd801243a2072c1b9037e278a00dc839103100562ed8738801b003400a801b12b21d3c4c3401b8cde039421d8615002a183433483bd1362343c2f785ed200500561de873b003610ec006887112ee23548418015117d21c639d884389863f9a1dec73b11aa0ef239dc00d1bb11af68198570877b00341de88908d430e7c39f466f92e2003613d800c8ccb178c83a461b847a1cca25ac395096915de194905a84b33b9c79682591c2d0eee1948808801b199407283bb001a45641dec01b21050036006866501ca0ef466883790b821ccc2bb910b13a515de1bc800d0cca006c3999075221638821dec3bb0cca03941de874d117d0ef61de86650aee274a1dec66501ca00341dd89170cde253400d84bf22160ef448e874912460de48cf8732877b1994072800d09420ef42b189b51342173c30d466f921e26044e088b1097e26546a489aa8cdb0db469f461b813e45a225ac32908190eee42185c906ee003430d860d0e66467435243b98ef20d6a09ec3990e75003609e800d0d7a185430683bb0772038c335843e8903123c70a43bd8cca2762006c00d120e04f435e84b507720ef42408687012e19940728f51114616a41b6866d030e1e543dc8f6504f2249a336c8fb091512d6006813d0cca03942e2898a801b00348c784b51279003609e86bd01b63d4430a860d001a19b487784b513621a8433746bd877a0ee424189df07891a8600d83bb1fba3f2c2498e2c8cdf199407288ad036a237406f913a896b199407284a9096a26d209ec66501ca1a8409e86a10c2a1834337861b0c1a1a947ed86bd0d42463a35ec6a10d7a24f4483897b0d1a261a35ec3b91f6e1af403d887b1216117c43846bd8c1a00340f246a18c1a003435086bd03ca01ea35ed1a90c36183435286a11fb61a841dc83bb235210fc00d8fdd10f61af448e487b845621c60718e029087199471846a18cca462c0724665803611aa257c20b038d114e07385f4877f210c7ad42e581be000a0f3c4c70206114c3f5413d827a2644257897e827b1294254897a817f21ec8a840bd81ae465200fc45b08b2377200dce430036128446a80bd003e22fc8c988a6817b38647f380be803f38fc05e801b12d6007c25086150c1a3f9c05f86c30cd63c7a00fc6150c1a00544c386692321005647588d5003e00542b6856b1a6a270409e89c90206466205ec01b0c36185405e8f8909423f9c46a81e7118a12847f381b10e8623c20f3c8bf036223aa05fc61b0c1a1a842dc91ac817b006c4b5861b0c1a02f405f82e503ce3f5a172c1770bc60e940d583bf113902fe07284a1077a0ee4893918a817b039400d84a10c36183417280bf0d4602f435042e5937a3f5a05fc01b09420ef41dc86652315006e62e89bd0036376446a8890803733846e7896b001a0ef41dc801b1c86235417289a7017e130443842e58b760b941a687329c8731746ec4e3f8c3618547c44ce19b9e186c30686a30d4a31746ec84c11fcd277e30d860d19c21a924d3c61b0c1a1a8c2ed89df0b7217bc4d38f1293bf186c30686a3077a0ee48018489004a269e87189df12461a344d34e3199a20392710c5df0ae933463a6874513bd233e82084ff1fc92276668911a91232274467889085cb16ec1724dd992e203924bbc7430e9e25da6e7c61b0c2a09dc35d45c79df2376478943bf877a0ee41df802d099a46ca149c36d052502f61de83b90b8e02f42414d498d1a20ca670c5c50d45317630d861504f21aea4dec61b0c2a26f24ecc74d01c925ae21d80e50c36185435d875104f225aa4b8c75112e1274e21d80e51f7a1d344c349bda0121aea413c5a9104d26c68c88f109337088c76a498b930e1d244c5494d8b52168c458493d87760ee444f416f9a7e040c0b7492d87c6125248bc3f90aee3ef247dc1771a91209e0df88269173043c83d48278bd6209c414410f821e17aa378c39322c51aa618981d30502411a34fc10102d9187e04b91548adf412c72a84e685870f0c72142b5842609060648c5c81cb039445c861b0c1a38c47b081e79c02079a11fc4a71ebd079e7f486a481cb274c853861f0c1a185430d8cb504f224b411f893d02fa039400f800d13621aec357827b11f6079c48b81d3022a396211fc8fb0d5226f40be80e50c2a007c00a800d022e158411f8329129a448413c892d03da39742b88615002a44840728e3f1fae0e5c2f081ab0ade46da11fc32701ca185400a823f129a44848df8e5a847f039467083b91cbe0dcc306800d0c3e0a141ca82c3056a190c15f8ecb047e090434f8dcf1cce) (ReplayFast.packedGroup 6 0x136c8ae8f2e81a7016c7078edd04de3c5c03cc0291e0610241368f2d092201e4043c603000101e622c8d530d7e21f202dc6711dee016c78684230e3e3c7202dc05b1b163bdc32d8079199a055474540798bfe3bdc02d8d8b008e0fe403c8086808f345c1078edd008e1df413082690552086203cc05b1b163bdc2198078810f385c6c5805500523c0c0158f17091e428403f405b839a019c01d906104aa075c03280f307f210dc213802101a63c5c78680871c2e016c13341d780ce418412a865b19fa0e6c01d81cd1d1620b4180828b0042021c0eb83f9086e109c78b8f0d00be099c137c5ff1c2d099e24790f307c9075e03390611a2e1ecc76e86251e3a00a4781827708020f841fe8541161e2f6c0e98b5a805309bc79282671e3a00a46c580df05d504b606f8e16805309bc79280291dba383c77b826700f305ac78e40299e4a00a435a8f0c805309bc79282671e3a00a4105820f1dce3bdc8618078805309bc79282671e3a00a403cc1571d1500a60148ee704de3c941338f1d00ef430c0b58ef6805309bc79282671e3a101402480291e2e11e403c8de1000218ac115812c805300a4792865300ee075c70b426f84de3c92218c0e71bc1100687c8f0c84df12e41374077880601da137c26f1e3a34bc6c582eb81d2385c1758f0d0c6e10c44278f2d1e2e10040718de105ce137c12c4d2f9e3a33ee0b08e4c84df09bc78e84b9885a19c2137ce4d01be05846c541d781be362c105840301ba08c46e48de10ed63cb4827826f0ca2075c000446f88b2354c3ff85ff106212e470b408f811e11bc8344cd59fca410427f8f4099830e148a34cbb8c6a18cc39649238352069c2c58922828300240028140996b1d0c5834a6f996a27840de8a6e996b06c40db89fa937b0e444de41838b5e060a4fcc405234124764fc891c946306f46a04577872a15da312c43923110a6e2e2915e80670a6c019435986a20d62233c467146111d623a862491b31a5c46c429586ce0a52367cd2b1975096e1c7825a83a3074436748659b32219247dc37d11f50d1618b834494e70c5c6604a4786de3352400c5e310010116232804493ff0e4467d49e3870634ea4efc5df20ce08844bf49b58bbe25fc39e49b18bbe259e1bc8399129b26c483a400da20a003463148f388ca44020e7c1cf03a226d2310c62113c61d0c4b9462193c625b201ec63112990076310801d12da0e64310801d12da0de40e781d106b63f1c47e401d8e9a188400e81cf03a2259c1bc839906b63f1c47b401d8c3a183c00c85bb007a176c7f38f41121e29cc523844f0a52007439889ff0e5900f62dd86210c3a183c2cb834d121e1ccc3528687007a09ec47946218c3a185c30786210e9e1d4465a85bb0bb63f9c7a08d2f14e6239c4ef8353073e291c294870c93bf185c30784c30cd216ec48780190c3a113c0e781d113f2277c0d98d0f06b6291c1c185290d4a00743964d2f8c3a185c8d24d218bb61cfa00ec01d0c4217cc2668d2099c7032435784a71c5d33862c891aa99a3131c2b74cc981c217da656c5dd035531762b585f69743174483e49bd825e26f25a1c557130d2cf62b0917093c71d1c4f141958b9206524edc91f12261d2448c49a389861bca4cec3211cd505a60b489db0d1a268a0b4c68f0d1626720b3c9d50d16244a0a1c14302ba059c0b48d668287050c6d1815b1ad5050e0a181591cc52bc65788b3d029e056471e4b3d95e235ac0a38d7695e305740b381531ac529ce30e86170e7a29cc39c4ac39b0a3b8c1058ed691832304345889294e70e8c35d4a478c3a00642f68f4e930f1754093898693ff0e0c35249f982ea0e1480649e38e9e276a4efc74f11752766140906293a722b428049918e0e26424e4c4a71ab5052e0a58d751d52057c71d414b829635a40aa8e608297052c0a48da093830e5c2ee8d2b22de1d5c0bb83790e2e0ebc13283b8937b152c6a349ab8e4616b43f4477f8bba243a24ec3e309390886110877e87430e8406b81a688cf119c61089ab08f71d44600446792e226ac600847b119e306c4d58c0108ce394c54f49ab935641047b0837702ea3f9480c82ad04f202344dac39906b526c626e873c935730943a28b9b18410036068800c927b0ddc2de8a47127a06424d3c745184925fe38387030c4524f68b7893d0ead25ee14a908e929f1584192917088cf06dc2ed84670f3a454460f856b18161d1c61285bb12fe253c5188d410f2620e46a883c3121e30424a7c94f070a25dc1d1897b1715119e2a381b70f22205c41b8d411462119c23dc7471849119e7f390191fca41047b084a1012e11ec07f86d50d0e119c60849a18bb60e6439e45078a1642e42834995878611824c8c5df0e7126362ee8f6f001a06aa4c5c5bb0be5261e0db838d13032e840d0497f8daa1b6436f8c2517860dfc398497ba0f6305a4bbc5db0b761cf426e873e92e316f4739456f8b5e15ba4b5c4c30bed15be083856e92c3049c6974959881219ba4a6c02b0812014c82b493d8116010400649279fe6248e1a390bc923b16ec2ee83850322291c7288f6f0356022c00644dd8cba1ccc33c811c879318c426e83c8922f0f14333807a921f16e426085f4921717444b085ea920f03b438646258cf6023c227400d801a189247dc00d228923d6006915a91e3003453948eb801a44ba472c00d19c5)) (q (ReplayFast.packedGroup 6 0x13b2031d01f0dd6018a102c81b1a0e27620f9c3b5076e1fa201bc1350ef6025200fc037003d07a62ee80cb0355076e23b8d9881ef05d407b859e83b31ab4696401387320de42e2801283af38047f486111ec107560ea8101020a29220eaca2302062f62009c0131299073e0098966839b004c4d841cb802626d20ddc01313bd0036009800c835b004c4e9418b802625fa0bdc01309b905a6009898c82cf004c4bb4145802624f209ac0130c2902a600980a8825b004c47d411d802623d208ac01311d5042e00988dc81a7004c46a40cf80263da2066c0131189032e00981348157004c45f4087802602aa03fc013115901e60098cf480ef004c2f440758026228a034c0131139019e009810a80c3004c448405f8026090a02ec01310fd016e009884c80b3004c08e40578026188a010c013004101561a4872b0da5013e2ee8ffe808f16dc2b940439ef600d67c9820b1b7d00761be8470803306dc83e4013803a187430b860f0026072c00c862104f209ec35d86a308d641d484189db0b1616542cb85df01b2073c1b983ad008600d407480e30006121c0e98939126e24fc4648ce3124900d6307861d0d4607340e580351a39010e47f88f70e9223f200fc01f1bad010618c85fc806f171c00f8efe806b366c0208037123e246446380350d1206d448189091ea2224a01bc04102d200dc47381bb036a25b47a888ba806f1a2c4768037036a25cc7a888c08083059c4e7403793aa06ec4764035918e06ec489403386f603b2017c3a31a4100ae76882010e71009e0138f2480531864352402780523c0c0198ee7004e362c363802b1dba00d472680df1c2e00dc23980e900d200ba01bc0331dce00ac76e80271b16037c70b86c700523c0c21b8427005f3c5c78690fb100e40b401780e31bc100d60198ee700563b7436380271b1600a478180351e3a0f243fd90930ce210dc2138f171e1a43ec0964035804e06b46c5402b804e362c01581ad1e3900ae0138d8b09763c3436380331dce00a4781802b1c1e41ac7268f2f05321fec8498557216500ae38f8ef6804f00a478180270816102478e8de31e2d009e01b8cfb005600dc0138ef700663b9c7078edd01de00a47818f2f100a200c3b78230805700dc0138ef700663b9c015820b006900ae01b80271dee00ac01acedd1c1e33ea015c0331dce3cb40158f1701ce378402c80e11c2d00ae0198ee700a600a4781802b0cde37b401a403780663b9c02980291e0600ac78e80371dba082c6f18f170cde37840208f1d00663b9c01b8edd1bc63c5c10580291e0619540678879000219c4304887b08461fec0bd8f0c806f3c7431c8dd31e1a18e40198ee700a600a478180431bc6378478b88791e5a123436082ec806b378406e8e16804f00cc77380291e0600ac68a8d19006e3b7401a80270f5a1ec4816880b02d63c740af81551c9a3a2c079862700ae3c3479790b3216e18b42e990950f56111c2d584d9077d009e0198ee7041a014c0148f030056081401b8edd00523c0c01580271e1a011c745862700e63c7482688051e2e3cbc027862900021a4415e8e4d04e6010c22d8de0809f00a478190950ee6116422d8e4d000207a46f04047806e3b740198ee7041a014c0148f03059e01740f9864d04aa3cb432880010a32010c6f0402780663b9c106805300523c0c01590a300663b9c10690e50596018412a87fd1d1642cc85b8513008e000432882591252009a023c5d300523c0c0158d151a3218a40ed9095098e16ac22387ed205205ac290403780663b9c106805300523c0c0158d151a3218c401a80370ed61da4816904f1fee424c279826b028a07640ea85ab044a0a4414b80471e2e013c1648f0d00c2439485990b704260b3426385d3088e1fba027cf2f0c6a08940148f0309e611447fb8033009e140c00085190861013e7738f2d04b20332023c0291e0613cc22880331dce014c015866f10f6378400090fd008303747968ded1c2d00de0198ee700a600a47818035041a21da01ac0291e060fe41ff8f0d0cb23fe438d8f2e806700cc6c580371c9a057c0a48ef721863a2a019c0291e0600dc72680350cb6345c3d980671dba418412a80e31bc217fc70b808900663c5c22d8e7b1e5a0104051822b0002032c1fc842705ce3c32020c45b0c621ddc3ba88670ffe19dc017800107f2032a019c43721fe000411580291e06117c01a906f0eee1ea47fc80331e5d00de32d81cd0052345c01b8513009e01046c5862500ce33f401d86751e3a41841cd851501e61fe4178802104863fcc10f85930b1616541ad80950316045415d90868083010474580471dba383c0aa8ef6808f00a4781804f1e2e10242ff8e1700f22234786860300021b0c2374041806e144c32d8071008240dc78640419a2e01c428d8edd21863bdc32d8ccd008e03cc0148f03009e3c5c204802b00aa25646f0804100fe0fac3b5404f806e013c6c5805f0866107c02d8f1c80bf017c6f18f1c80bf013c6c580370a2601d402dc0770a29013e01b85130c4a10dc33a8f1d00ca145201bc0371bc6457478e87191e5d00de0148f0300b6383c76e8f17006e01b4830888d1c2e013c0338f0d091e362c1ff83e5100e40b443d8086806f3c5c0148f0300b6383c76e803721863a2c0698d8b0c4a462478e83f9084e3c3402f85ff1c2e123c1f28807205a) (ReplayFast.packedGroup 6 0xe547fe401b886e099c26e84530036040c21b85670971006e21b8567003612e625c88de897b0e547f644b9886e159c22981b104ce0ecc4d0907f0a6614bc4a381251d01006e22984bd0b6610dc2a383b1076e139441e88390f32221c00d84df11de0dc436c8d5911d1006e25e85d90b7612e400d44df84ce114c0d885e70cda137c13d892089bf016c13344bd84ce10dc2ec890f097a235c26ed16f09b314cc4d044bd88a610dc2b382670bb2243c4c985af0762151c1db810309ca20f43cc81b10bce016c4d244538bb212f426c8453094213362ec8ffe897b114c25085d91ffe114c12a88a1094622aa229c4370ace151c12a84cd08a622bc450801b097a20ec40984da88a7099c6e385bd0bb2114a26dc3b10766103a266c4370a8e09541d883b3099a20ec40984db09ba103c4bc44dd9ea2099a26dc5d909b113362ec84cd09b3243c45244cd84ce10dc2b384cd1ea2264a266c2670b7a44f407f84370a8e0ec41db84e5043216b436a91851ea2269225ec2691185006e2d58267086e151c1d883b7076a1c5c8c286870daa006a134c3b1076e09a225cc4a10be9099e0cd84370ace258c25c89750b5a151c1db83b10db2138c41c8887107a1e6413384bd12b61f9c4828e1d1136040c1b890af031112f613384a10b720ac225cc2670942176416742678336099c4af449183b607d439642678336099c466843707fb441c299911a84cf10dc0cd856712c6151c12a83b1076a05cc2eb826712ea16ec24881b10516226c2d5901907fa025c40c84628923066c21b854704aa255c2ec896f0bae0ecc1da8405101e1e8c817907d092a2514356864a891b1d0c11444798892015a21bc19b08ee10dc7a0874312e910de23b85d904aa11ac02d83990d5a0a7c2fb84a10e860ecc1da89b7138626242ae8405086e203c218902f11de175c24a44779b96066c4b7447382e222aa12cc3b707660962237c5b92301066e20f819b0e9e267a18cc319034110de1d883b31f9a3ec431b8d290cd110ce1d983b50956101424c902f101d10c663185fb1001109e26090e6883f176c48744118ba625f2202c3b1076612ac20743bf899a1cb218cd0710a3d066e3a7819b1e820c62165c6fb0b3507ce0f98dee83370b2c7f384a103350b2e3a7831883370efc3a788bd0b660b2c4e3854707620edc1d983b5080a2544030859b12361bec04f8463102a207c41f87990a4614748a1811f0336441c47444058e9e09541df88bd0b660b2c4e386ff071206f409582050ae640cc4a043bf8596151c3a789c707c20efc474440185aa119a165c5670a8e1d3c18c9005059622f21fec3b1076e0ecc408883909ca03fc082815910aa104449a43eb905e1392165c2cb137d0f9634386d51981006e230801b09c50f862ea824320e245421e8c353069a059a176c3a302cd095617682548793130c62e4255898609547f38318877f0e9448e83198e8e2772176c74f04a90bae1e8850885cf1b7c2b742cb87620edc2d78103231a28c212cc1f31082147a12ac2e70596130c17585b50e4609642ee82550de645bc08f8171076e0ecc4d489a10bee317437d85471372148c2e982ec85cf130c17385470bed0b9e26182eb0db20b2c2d7825904aa0ec41db84e318ba0b9a175c25506320b2a173c839110e20d441f916f023e17741db83b3121e09ec17385230df6446a173c9970fce244212cc2cb02e2096426182e711de176c37985f718ba237c2a388e104ce174c46d42e780b60952165c25504b20b9c165805b11dd0b2e0a282cb11850b9e12a83b1076e0b9c0a285dd121e130c2fb827b114a0bac2a388950b621a3c36c836f213a1ca2173c25504b22e6c447425584b2233426182e70986096446685dd04aa0b3c4ba42558986096446685dd0de6258c2d7817112be17dc2a3856b04aa174c4b2431993421bec02d85db04b20ec41db83b311de45bc15886f30bee047c2d089c30a8e15ac4e583018a46040c42082f1906e1392176c1f310810bae0a285dd0de622ba173c04f11350b3e2dd85f4859b20fc41a42cb8b7617742f9856b13810b261c2816685771a1c66042a992e222aa139c5d502e60edc1da854d135609ca14cc9bf0222250214bc173076e0ed42ea85570fd209ce420824284df16f42f8425984b225aa133c5ad04a909662b6856b0a8e0ec41db8259106e099c2ea824310921e948a8826f04e6016c148889b0b5e040c272429180b6175412188490f4a45441d883b702fa410436a84e30b560a2e4ad8fe9113509ce137856b0ada096441b82670a8e175412188490f4a454402d896284df15ac2b68259106e099c2a385d5048621243d2915104d6168413789c30b62264c25e82b084df05cc1db83b5135616ac2d78975134a3d44461426b8baa090c42487a522a220dc0b983b1076e07cc3918341138625d427084e5036203fc20988c284cf151c1d883b71372099c4e582698db216b4271426780b625943a789c684b315b42b585470f3a210412c8579048626e42d685af139622cc1c2805b12ca0064130894884b315b42b582590bae17544d6425990821e742a38173048626e412a89cb04b220f43cc805b12ca28c400c88b312920e14130c39f02cd09662a383b1076e139407f81031fca22ca12ac3b1076e0ed439186d909e21fb2121c3b70766049c28f423186e642c210cc4e90af6))))) (q (q (q (ReplayFast.packedGroup 6 0x407c088890d08fe143a016c19b005a006c18083e113ae271400d85c9039a10ce4b484198e9e27421f0c74d060227741f0819b0b92073406d44178a8a15a42fd44118b92132c37581110ad2142a202c0a500e90f86016874d138d0c063a282a885e314cc78742a980361d0c4e8429993660ecc1da85cf09290a46269813302123db2145c5df0025066e00d819b116d09ce49181a781aa034401040db8ea21d344b7408f87660ed424a88210bd500de045839d0b86069c7f981310b2a04d401b8086811703542cc402d805a047c093808b220e223a045c02d024e023c0458751023e441c466408b823e049c12c8397034e06ac2c580dd206100b6047802d01b609cc04582591ca609cc06d825911e61d144e142598e9a23a2045c02d011e09cc06d83b3076e173428f88450ec2022c1d882591fca0a2c8208963119e141477d428b87660edc2e6851f10921e347f280ff02da1d4c18d829884b31d442e683b1076623344ba87230b4e09646828d031a16105c218408b8386233445a808a84e7036c45782730ea2226a139c88f0bc609a43a288c284d317040e742438bc6004a06dc3b3076e173428f88490f1a1e940b983e1037206841a082590b4216942d380db03371d3445e40db837206841c981b9051644f407f816d060a202413c8930811f00b400d88b7137609cc471817307c21754093824312d221042e1913d01fe40c404b83770036119449d911908e224544cc808f13ae20248208733060a1b543438f56811f1c8c229408780ce43c2016c02d00360ec41da808f010e238c44785cd0386168c4668f5111ae036c0cd846308c2025c80c88ef0d1223a20cdc01b11c6129446d40db87620edc1d98815103220fc41c80da810f023c0439107023e0ecc1db911b0df6148c422876121061ab4139808b98c603041d983b50b9a070c24f895e810f441c08f83b3076e446c37d8523108a1d84420883721061ab463180c109ae144c00d83b1076a066c2e685a3093e139427180ff02b21b54455857118c6441c035910122ea021c045419b803622dc729826913ad036e28f814709c9022e045806b2372050408e8de901b636b2047c02d011e006c45b85a30b9a00b444783b1076e0ecc88d86fb223e2104814883710b613942f58105112e09a4461837f1c6e229425288aa811f023c0cd82910036238c3a488e885231d14139d0830d5a446c37d801b076e0ecc1da89af0ba61474422876110ea127a0cdc19b11dd09ae08f91068337006c4eb85a307620edc1d9911b0df6447c4208845109220dc3e287e509ca138c07f81050daa250c0cd875112e909560f682d88337420c356911b0df646e4804890112a6096c498408f811e168c2e683b1076e410472986d509c620dc42c85eb11b612b4474408f8036394c471402d80360edc1da817307c21754093824304e621044249029106e1e9401681a106821fb42d185ab116e25a47a88998805b006c1d881b9116e275c7f280ff20821b5410c401b805a135c00d8255011e15cc148408f85e2066c047802d09ae006c12a846b13421ab437d84b90ae609ac15442f184d600b412a8547052215244b888a0852309ac00d8971116509ae016801b04aa09ac4c1855d060200b42d783b1076e0bc41484301820600b2148c29104d6006c047846b0d5a066c41189ad07660ed424c85d70182318c470429184d6006c047805b139611ac3568171033600b41db83b3076a26ac4118495135909ae14883010baa00b42d7808f09ae0edc1d9805b13421bec28e826b10810c062a5802c852300b412a829111a6152c1804291805a066c047854905220c06047802d076645bc08f85af07620edc4d086fb06010a4623589a10d5a1bec25c88da83e7084c588419b8942066c2d082b08337006c12a819b130612842fb8547011e016c4d082b113121bec2de8723114205c420881f28337128415885bd0b72066c2dd84a10bee151c0478291080a174c25189a513421c8c37d81f2880b16e44c784b113650a4600d8997094626b20cdc171114a128c239408f8336006c4b2808f113605c401685af02060ec412a89570a920edc2728835076a0a444ba8723080a1faa148c01b005a095426b85731e810a2e1458974811f0a44016801b0336259412a89570a920ec41db83b3011e23341d29107123a047c4ba85ad09ca20d441f851f080b174c4af42918b7a00b40cd80ff020a2154499408f805a006c0cd896504aa255c2a485d504e6090c4ba8841106e0a42016c19b005a257c0cd802d0036259412a8957076e0ecc1da85d312de12ac2aa808f119a441c631811f01821062047c01b033600b44b285d504aa255c2aa8243108a204c4b7840512bd00b6016808f0b6e006c1db83b3076a176c235805b13421ab437d85f50be612842a3843302e611dc2eb84b9092a22cc4e588230b6a3d1223bc5b70bb617d42f985470866016c00d89b70e4626b445585b5052d10ce23586ad0036095423b898311c21d5c06089ad086608a223bc4a113421bec23586ad08ee12e61db83b3076a174c24a89eb0a3911de4d086fb11b609541db83b322de047c2918845102625f425084da83e70edc1d981f2811f016c4e18255003615cc3a18476805b006c12a802d0ae625c2016c9710b7a0ac42f685bd227a371c0ba846b011e00b2229c5b104b110de0d884e084cf) (q (ReplayFast.packedGroup 6 0x58e86d8d651b02058c6c1451d8c0e1c7228dc745155d094622380c904a114563a8874d0e8a316205dc37b0175142687590868a0b0f5c32088648a0701d488341158b8a0452278c0ab037513b677e84eba03a3c1a0bcc179110913a626e832d1f51138e33f8093089d1376192831709b9137e304873d01361cfa26ec321177d136e8688bd30db22f2a269c31715f113461aa886289730a14181449f8d3a1a5c02b44998db2139a17ec33305f912562c7809488ff005c2698e5688ef1d344fa43b18e8a1d3456c42ad8e9a299a0fcc1ed076100a615681f91982182c01444738df60332234c74d16e9118e3a68ad288c3158c64c4453a08229d47b0444d8e9e2b4a219c74f14cd106618d81010d0908b63db835f0716084c1169096882f1abc86744118d361a5402b4405997239fa1f0c3ed0ea60f821f6c74d18a10f863a88c50879f1abc4e4430d85020c3466743b785f21b4479e43b58786118a1d9c3cd07890b7615482dc87633b7c5b28ef0869b08e4122835a801f003c3024319801e1d7216ec00f10950aa6007875a803f007c2e342998daa319214bcdeb0eb2389a12cc5b51035090e3768906846f1d140e7c74d194d04de092890a81b7175c06d41078706059a06dc6af019241ec82189c8819b427c83e408f8cba026c8b682851ec501be331806e8037177c26585c10e5a1ccc3738347069a072c7a1873e801f006c00781bf00361d3408389b3026e0334356800f003616a42e780db011d04de2b1801a81b70b7406d8243003612944cf4107820e096400d410781b60e6400d874d019a1ab40e7813703961adc4d98107125d04de00d874d138e006c00785a9052e006c2a78341024e006c2e883b707660c62066c1cf01b6006c00780cd0732199409e81cb035a1bec3a688e9138e25440da8136819b003c00d81bf05ba036c00d9075027a162c2ef8f631f4e033434386930e9a006c007899f136620cc48d41078036003c0da801b0b9e0ecc1da8106839f036c3038609039e0b741bc810a839f006c0e785590e9a26fa0e7c2dd01b608dc007801b0b520ec41da874d039e0aa48bc91650b161a1c83a84610d5a205481782988553182416e860701b60de4085801b0e9a26fc0078069128206fc15442dd80361d143a689dc846f08dc00d874d136508de00d84ad094a073e06d801b133e1d144ee83790b8a1a6439940db81b6006a0d9c5c100ba1cb2037d03707ee01bc8984137803617341db83b30809041e83d80c90821006e09b82370036003c0e789bb0b5e041c4e283b1076e06c408189af11c613940d98834826f006c0e78136846f006c0e789bb020e27142a5801b046e25a400781cf137616bc1d883b70206139441e87990cda09ec48a42a9801e0edc17342898b821cc439683490d321a4c03f81ad217602aa0e7c01b0552275c2e08107138a003c1db83b3135e174c11b8969039e178c81988e3127606c4093855702020c8428f8269943205b211bc01b083106ce2e983b707660ed4817883f0a3e047c898851d01821bec4ae849e830f0e7c38287408297134414441078036041c2ef873d073210ca083c5df00360aa44eb870b0e0e252c0a585350a66061c49d81071376170403c817b069a3d0c02e818b1e9a1cb203cc73f00720d1c03c859f0cf61cca0c3c01b0552275c0c390331375061e00d82a913ae0dfc0a5853b0e0e06cc0c3801b0bbe0f3c41e801b0552275c00783b10cf21cbc36a8d508367006c15489d706fe052c08f870b12961bec3f281b307c21cdc0bd86b70d021644495835b071e09fc16e81ed11f106ce00d82a913ae0dfc0a5853b0e0e061e0c580690e5e0ec41d9863d0c663eca0a5c01b0e16252c38187070552275c00783b1076a09a44dd85af07c2052c0c5810712760dfc699806902f6245439785c506da1a1c4cc809f08d2207c3cc87bd030e3d940d9892b04f225a2083c00f0b5e0da414086df061a041c3b282368297003c00d89bb0b5e252c15489d70c1219e40a5893b0dea0a041869165199e06cc4b4414b80361adc49589af13a21a0433c87370552275c00783b1076a0dfc0bd872f20da16444cc835b094e0ab40a5891506da027c346846310c23d920a5c2ab054e094c07180e702950f8600d85df079f41d421941b3801e006c0d9910711c509a600d82a913ae177c134843285d724a426585e32262105c29f425f8d5e0e4c12f4237801e0ec41db810709d500b608083212001003e175801b005a003c09bc5611375003e175801b005a003c2ab89c4801f41fc00d82eb026e238c0b9802d0aca26142ef88b702ea170c265859f0a8e252c1c88125062e003c1bb81cd0732275c39183cf01fe044449d82810db60dac15087cf0fb6064c4ec82110df60d6c11b853d07da40ea1e7c2eb00363dcc45b400f85d6006c45b8969001e1d1c7f289d6801f006c175813711c625a40db894b062e04940168565130a177c45b81750b86132c2cf854707620ecc088832d001e019c1f68eea801f177c007844d207243dc75383cf031504de175801b005a15944c285df116e05d42e184cb0b3e114c09b800701260f82229c5df21091046821849e880b04bc44c90710a4d0bae2b1802c826f170c09b807500ce0baa006c3a500190f862f084cb0b8605d40d489271b1e01d2180c5e1034e06a420289268337132c2e184110dd6) (ReplayFast.packedGroup 6 0x209c485885717a20d04819811082c7058c19ac1bf037211da0b1c0bd02c61d3413d833b066a12942e88629096640cc1dd871d0f3a1e442fd87af137a1932259c6ed09650cd609385510ba21694485833507261ad413c86048d6b16942f588590f221c7c69f87af2066193219dc0bd04f61d342e885a514ce2dd42b187af0f22216437885ea82c7118c3a6816313ea15442e685a50bd6209c42b8859152e1e4441b9033067512ce25284b30f261e1c35a810117d11c6638c80fd0a291c660df81b90e321d244fa40fd817a03f411b471f8b4a17ac42c8791104e1ebc5a040fd876203f438f472b8e8a29b238fc1270aa21694485839304f21552259c4b3094a1694314881b17d11c7683e8c1681fb1294259856e815b04041fa407783da3a7a033c4dd065a39fa01bc08b006e034403b808700ce0d240568135019603f20f3c83902e2079a38dc3210d691b8637090a48e3306fc0dc89f68703037480c405f870202cc02f47079ec6458219dc9f506762b3210dc21b00662942378c4a50de104462e685a51896131c3f584471885018e142811100c6243237ac0910de50ee61b9813f077a0a141949034811b0ddc1cc81751ec23f9480c82791012075c3b6808d027a0d6c1718e06831b178c1d28d2b220e318c0bb83790cca202404883b880bf441c631814100be0632379cf6312511bc62598c908ddb0c14404433b82e2131c69f818302060cea36ec6df2149115e89a86968677139419d84568da704ac37f85208d6b15440dc86dc81630d9c18e81d3016208bc04b83430d6919fe72890c51fc902f605e867f0b4f1d442d346d18e9a2afa363c1d3045d1b063a88a4082f31d4462140f78ea22d52067c68d18b102f606785e1017a03da08dc179023516665b6868916d5033e07b85e50cfe16642ef83a31a5a1cf42f486b70d72033a0b1c4a502c51ad682a81948d2f17247b086110521166633f80f704ee1d342cc86918ea22ab22cccf3920fe1a442e885a50ea23ce409b85988d2317443a686768d0b0c9c306467f84f203da33bc85710b21e8c3c8907d0bf507ce3a68c2482c712cc56340f781ee058c312867682c707cc07b81630cf605dc5a68df50b9e06fc32a467b837e06e44f641f381ee19dc0bb8b4d1bea173c2aa80f70cee05dc5a68df50b9e18940f945cf8732177c1bc880920ea09ec39e8f3501220cbc845916483e703dc33b8163169a37d4060827b037e1d145368a3314be2844259838f0b9e111c35781f28cef03dc0b181bf037219dc0e685c908ed19de0b1867583720ec2331c38f1d250a9e1098393088e1abc5ae4163854e058c3a68ba48c0b1d3450e4163854e03dc33181cd0b92177c1cc873d20fe09ec33a85630c0a058c33746058b4a174430285ea8ceb0a9c25284b3175519be3a68a8c8cc70a9c2aa460590ae21643d1879120fa1812330c74d17c519563a28a568ca71d3452e464d8e9a2dc2325c74d150518d634688888b33158c2f542a78b3203dc83f82a705e118c63a68a548c57049418b89808c53129431442f1865e20220b1c16305e24212153c5df07321cf438381cd0b2241d41bc85410eda1a0415391648c5312cc52e4627820218ba310c7450e9a32222ccc0f70bbe0e6483f873d0c420ec442990850a661d143a68563165a1664612462584e64402311c7450e9a2dea310c0f70bbe0e6439e86fb20fe17443a2874d184a41f409283170f3e1f7c16c81ed1659187625291668c2f174483d907d0e8a306230ac6611999183e344868d1509181650987af165d17ee23387af169117c6190869e854f0d6c153880882c703846fa406386fe018a01ec20b0079050e0a18162805b0da401644d186f61342118c395046107a61ce81e88bd3145451245c3860e45ca2b4c1b10de1140e0d89162819f0e1406744ad87160e3454640f78ea203da148c37f00d21cc207bc0f7026f04dc61d84a5188504de25684b3186903de3a8850301ee0a445c88a870b4a41fc5c28391026d140e3a885a70ad20a4407b8502826f158c09b45038ac6169483f83930ba2242c2f5812510ae1e8c281456981ee171a281ca9920f62fea07bc75101ed104688d87030e0e420c1d281770706140c4f184110e5e15042e08681148a335c155825281ef03dc28a4503815e029c2814415843a072a07bc0f7082a169a29ac74d1729146e1bf86e90e5d12560818bca882b0a4488d90830e0e1db400d84150e9a310a20ac56321061ab483f85a50b9e17ac42b885b205e1e1c2b480c12262047c3a68a411802312c18b913886030f0c20a407580ea06aa148c751060109ce2f0829104e602b405281a700ea06a2139c5e1052204341398075034e1252180d07f060113a6265811a86030c040dc81bf0a3617840bb83a52106446c63191071a56138c29980d1026614d403a859f0bd204d42e18563021a136c35584e8821b0df4086818c8bd31d145214301837206fc18085c78e9a2ab2180c0f70e9a290207bc5e11ec2172480c8e5108ea03dc18045a78e9a30ea24acff306a21254493437582721c2c17542a586ea0e6415283ae8b3307b4770456f8e8a325a1e6c3cd087d15a62e78d5a8aab1d143a68bbc8a8b1d143a68ca08a83026c808453f8e9a1d14596453d8bbe192a21ec441087a18dc43c452780f6149c6d0820b1f09149e1078d968a473bc476b82091dc5))) (q (q (ReplayFast.packedGroup 6 0x3c04c8123a0122b5204ec22d05121a4c34c86e3015606b204cc38d0e9e2ddc1b081b7064a09741d4400f8e9e003c6108b7717720e2c1b08019190a0c447f48a69037a0cec3fa879109e219b4376400f8e9e1b9456a8bb916ee00646428e530afe29a40de832506761fd43c8866d193a0dd465185570fee1d7c3c387f30f7e05c42f1821307160d844e68bf30202052c1798c93044e027404c811f0252048c13f913103d60c6406086fb219e1ac4359800f0e411b963a78b77177206dc1928cc5067513c60b884f08aff0dfc71b44f182020a04113448983a629da1f2c3e51529069655e81a51745112e3338f7909110a56255849c845b232c14481b30dce1ae40d6418787ce061a0ddc3c5090e0f54225802082971e448aa81810afe08b208ac1150d261a64278818b0dca052a08ac5c5229a232c08a86e90d7206ea113c7d10f2206140c0829d054215fc1158227052908862ea85d7191d05ee2e2817b044201fa395ca1b1b1a296a37acaeb1b1a2c72229c62d1132114a365cbad1b1a322a316cbb31b1a323a24bc6930d3201fa16ec325168502c605881d305b9115654e8a7315a1114e5c48d8d18290f965bf8d8d17cd0b761f282a283a312c44ca40fb85261bd2050c4e106710066050874f18420e245bb801915aa0e9c69c8e5314d2035e0de85fc8143006483f874f16ee2b546518361064a394c2ab8a690b6606f43d787910fea0cec5dc80d72262047c05691710dd900661d3845101f634e405081b70e9e2ddc6108bf31926175c00c879d0f461e443f986f10f5e0cec6518a69177234b435b869681f702841c68451036e41fc3a78b7719262fcc6518361064a0dfc81981270aae32742b8917112c2125c6558a690df603b434b86810a01028616e831b071a06dc05085b310361e3c3d185fd08a9028616e828f08a206dc07d83a30e9e119c53486f102ea0e147b0904108a6328c308863b0dc634b40e880a087d705ec39e40fb86360a3c3a781b716ee2ee41f580fa88ab1e6c00c8b46867330746638c8e81f706dc0b98467211a03ea16ec38d05ba0c6c83f874f14d2328c2ab845485bb16cc281821684bb1fcc3d184e1042f1d3c6be421593e628bc53089bd14c907c61f5907a83df32143a78c38834b363463d40fb97722ddc5f980fb184103c635784a7088e1a242d8872302e6175c1c989c91622208c4158339042a085c40b88830fd21e943e4823f1e6235640d2825d006218b436580f103de07c416e471f818203246318aaa85af1bfc2e9838f0d5e3cac5558c63220e030408f849b204a0b5a097c6ff062a04bc6a6902704a91c765c982a718811c663f082548deb286c30aca0d054e296a195cb3f16fe0a9c5f341f995ea2f0419581f8879f03241e7440d873e416c20686150e811bce540867515890a4e37982930cea2ea2379cb6901b62cd2085c38300361a5408546f1937a0b54376cc9d20662fca2a5cc9d05cf131c2a582e68da3174c4e489eb1eb51b3e2998cc88933131c24c43b58b56111c25183b48d6b1cfc39e83e70cba026c35a870c8d7b14a403c46b58a523d0a34fc37f02cd17862e98447094624b203ac5e100e90a9e25385d7054d19ee03f859a8cef027c6a587ae81f70e2c183828101f60cea33ac5b30d1a027c3d78e8d047d023e1d29083223605dc69988b10822023a332c07f0e81198614282c6804f009c8038f228cab37a4129464d8d56465a318c6bd1d09162609f806687eb044405e83f5037e19ec2c4821b0ca90fd608883030b4d0eee09380ac860702f4310821b0222179431885a90c7e15443688127060604fc1fa8661206615c42a891230da10c0e05e81110c7e188410d86d10aa218c42d4830307761982181c1270ad202b413c83028c7f1d346414629863a02b2310c1110c4117ee18580ad815a206a1fac3f51035171e2bd87668b4b1bd41114589838606fc51b451b8d9e138c379844e821b441c0458c63026204d408681a686070c9c57441eb873e1d040f5830280d30dfc45486650652446c340870900fe01a428d863f197d15be2e086eb196d12ce89b866c894b0e4437f8588854b0a943c743f582020c841fa41118ea2044222acd7f130d0fae7f8833b86c20e2c1d442f386361a7a088c0fd0222394c17941118e9a0fac08885a5017a29046288b55037e17342a8833a87d71d34179811101fa02f45208c51037e154462889e30b82312c263908322360e94520817705ce2f4413b808e86ef116c22a83ea86771ebc3c8885906750bce28a8111822203f405e821a854b20fc7ad421b84f606320f3c78f03ce1e4a088c0fd017a044408ec11d06ee0e5c0bb90832236318c880865d0122090a08ed0c7072e05dc2f190832236441c8808d2b0cba0bbc10d814120be0a9408e4111822206fc0b1c74d0e5504463a680bd04f604442e685510b4a188c39587af0f2221640b185ea8223329c5338b750d1e20cc64840fd822203f41a082f30372171a179c11101fa0d042e3811101fa0d047b090410c760e140ba80bd094a1a9433e86790e9a314409b81270aa217442d285eb1216215c33b838707261e8c280835b172a067c179900a894b044470080fc86830e646a2808c81fb179407e85e8867704dc2f540fd8cea03f20b1c4a50add044638c81631e72171c05e874d1482314409b81270aa217440b985a50bd6) (ReplayFast.packedGroup 6 0xa407d880906f20eac67f8123031a05ec0f680b90b8a41b40e68699027e32e46918ea0817300640cd817b01ca193c34680b913e603b4562419b868200a20c6ca9d036228ba0c0c18102ca05446bd41819b52053c75840fb80520de425e80fa82530ca4142913f0cd614e432b857681f700a413c802901f63d4400c812900d20392094c02905e200a407d85c506f200647b380691ea204a42e28f5106f20e5400981cd22f241b42ca863b0d26125c69181ad0eda447455b812303a63e043898f750aea13ec25f908101c610fa0bdca1b03622a2a07dc02904f203ea094ca950362289a091ca770362280a07dc0290032003c1a0806901ca02e40918a8b157a2b1434680ed813216cc04f87bb0fe208fa05cc1b11436185452940a58aa6111204cc36d1eed00a6076802880c703846314029801e2d4c00c917d070a11c461c868d2032025c03180b90052119462485ab01323104253823f102e21b40ec86c4813331242b08aab17fe0494627813f0ae21bfc7628ec315123d8c352402980c60064007917d070a11c405c83a317fe40640528fe50b9205d40be8aab16a604a4014913506b6084404c8c4f0bbe113c23f84e9234502661c881730baa026205cc00f16a600648be838508e230e438e8aaa81330d9c14080b880c7003c00c917d15560e142388063073e05d404c828508ad0266007801922fa0e142388aab0132018e1c2847118721c745a9401980c600640078b5300d305dc804818d18c62d342e7406381f6018c034801882130c9c77a406982ee40240c680690b9e318a07dc01901db402413e40b98dfe04ac2ab83450fba1f8c3e588470b0a1482031c06305e200640318b4d0319018e0078bcf0666018c58240b18b8e1e0a046cedb109e3b5a031c1d3063e444202bd07d019a18bc3ce871104b90066007801900ae2d4c5408341073228348198b6f0206018c5a38391024a26f45b985df0e7a1bec18b833680c740cc1a08a81065241fc2b88b7307722b7c2ab8127064e3aaa02bc01900ae018c1a09033011a27cc565866d02061e4c3c384550bbe004c116408d80c60d0404685df002609e407d81a48143049418b8b3c811b006402b806320660d0410a827908a612cc36540678aae1182031c0570032003c5558bff072204940318b9300ce30e42e281151a72310411080a1189e1e7c2ab89bd0dfe095c81484a5189203fc29284c50dd60f8c28783cb185d019e007868d00ce07ac51f4067801e2ffc09283911a72019c627819b189216ac2b08c41088e129c2eb907d13021e7407f88171fc20652033c5c9024a0e442ab89bd1132095c2528c490f3a03fc2c184c50af6243437588170a1e025c1e04063801e02c4555405780320dfc142805706520d0483f856f077209e47c384b505660044002912480af0064142839f06fe003c5558067188236345c98115189e049c2ab8063147e0db45828d3922e23124375829b203e05ec34990bb0156015c3a081fd0b2a12e41de81e5058e03fc3fc816d15861e143388791097e33dc8404063955636345c98115189e155c09385d7073e0dfc0ba8063017212140768c4901fe042469c821f098e00840b681fb0f061e243d1883f10de067c7ad851f09261bec247905b0d8a0ae415d4067801e2aac00c8285073e0dfc61c8c41054e19d45c98a3f02ea115a00cc00f003217140338b5315022cfc7a8801322f228342e58b690daa02345a3827520f902367a88a0d02020da42e291790daa07345b98adf063a023459a809d05ce2dba046d07b1a9e1e741a18f8280cf0064007808d00ce2f3c13c83e480cf17140338f51039a45e436a818113e62a74080802d0f1611520c0c5c522f21b5400985cb039a3d441138289030208aa144c339183a09d63ce825d8fa200b2115cc1505aa323a113ca2f14ca1bfc066406795562ffc1858125044e28fc080832d0df2019a113c28106160d9c1c2848501fe31042eb907d019a18bc3ce87d10e220a82046c0190b8a003c0468bcf152a04a40e6836d07ca2fbc57a809d024e2fac866832722e1023600c85c5001e0d9c04682271f4e45e434386d5045629dc080831d03a60a8c3ea87d70f721d8c117866d04262b2c04e8a8a845717148bc86d51f4e1a1c0e6827902020d9c31686f5063a074c15187cf0faa1e8c3dc8437067e08ba113caab1882334c0c0c5d7064204041b381270aae095c056816d067a15ec3c187850f121e8c41f87910fa221bc0cf851f03020a74247849304561b12058cd8d1881023600c800f024602347a882790e5502360078123003228fc83f8321070a121407f8367189e049c2ab816d0f0a1edc3e880b116090066007801916a62d8c540808d04f203ea00cc019044e08b63798abc844f003c113827905260692113cc3903d719d46204019801e048c094801903d628fc5298a2f073203ec52d85d7019a1bec09e873d0d6e162c7d3910d22f107ae0078123003204a41a08c3917fe3d4c62082a70bae2e4c06686fb22c104a65e7808d144d048e555808d13e500660078019013209e451f4099a0fe0e7c0ba83851ea63d8482091610c2218ec53a86e3114e0d641db838104e90066395834118722e4c06d8c40801f003c3a78019190a026461081290245052e1c48361075213c43fa41299926175c1d181b70de2328c2ef81150e7a11cc5f940998e9e)) (q (ReplayFast.packedGroup 6 0x3c0bd827b04f2420c0f0911b0136042c30480fb18c607dc01a80dd01da1d0c59540ed8a4e1b0c6cd40dda106446c031803500fe2ca443c80b880d3003c076806901ba037c070800302f63d4413c827b001e06340e281d903d60da410987431656325456b81d3072606940d687c10d8644220d6c07b1ef2245a0c6c39916ee32a479d8bb9165229a42da81bb0d0e1c9c07d8cd920ea1cf41f381f70cba026c0cd8609031a19ac0124069801e01a4076d05317e901a6001817b1ea242fc13c827b001e03b425f80e7039607040348743192901a60ec90bf0d5e06b45958a7715be01a42da81e4835b07641b484a1217e06b40f5c74316f106b635781d3035a2b5c3458a4710e61b120d6c2130d5e0e4c06485d71b1a0694588848b0f8e15f42c3881d035a1f3414a8ca51845072e2508b7719522b545dc8b29192631d41b382130e460e4c06485d703961ab43e690cf18421f1c83f881d093a328a0e5cc7519263cec09e8c6b20ea14dc651858b0b2a0f8c2258e1e81db05ec0018f5104f6003c07681cb03b20da40f58b791656325456b821303a60e4c0d287c10f6e08bc34386c301f601ea0f5c74301d907961c981ac83c31db43039016835b1a2c10990cf035a1f020ecca6b141a27cc5018a5b06d61a2c10981d3072608bc3da81a4839703b40e2c17b04f2003c0e0c743177503b6001817b1ea242fc13c827b001e2ddc6548f3b15aa2ee45948a6919260d9c3918213072603242da81bb0d0e1c9c07d8e2903821f348678c210f8241fc3db80ed012e355a0e0c6ad027a426471241bb84260d9c11787b9061103b607680ea835b0dac391888312f506960648416817f06dc05f419b878a41741e98478804b00947bf41959b4e3bcc0ac8e668007066c0018063006a01fc883800f02f609ec80486a71962318c0d281951bca17fc6cd41a599621a9c56f8b1716522c742538e05013e431c5014195833e0654666860703c5066e0cd827b0665066e001910702160bd488d410ba20e0e940bb83ad18c6446c84180f9812203e201ac0df18c500967ca820b1b85000e007817b04f609e43538cb1004a066c08584f901c6037c074800302aa1bf401a8cb10d4e37c403d8f5508b6321c3a18c84800713e473d81ff0a7a00d400141559f563dec1048f92821705ec13d810b1bca009400786a7196209e46cd865b199a37940078cb10d4e00d47a38d9302aa3a6a0cfcfab033b3e4c1068dbe832b3dec7d5820f1b7d042e007817b04f632c43538279006a3dec33381e31cf2384430386090d7641d42c9858b0a1e327c7f54025801e05ec13d8cb10d4e0e6413c8035004a379476c810b01be03a40018c6b0a821824691410b8732364c691860b0c0e182435d813d18d61c34177814f1d350096007817b04f609e401a819b075a32c4353802509f2037c074800320fe0cba01ac19b038a3cec01a81d3032a2de45b18b35021603c45b4403597c20cac54a4025804a0e6401a819d0086078c0f086070c12001c35d822305c604f20cec26305be04f434090b4806b009467f80351ef6078c0f0860b0c12001c004899a83372b7c58b8a7715d62ca41538b1c80d701ac82c81c0832f391c71a81571ac906562448a80831b0f9c66186f682f7003c2f44123800e00142124083800e350a010c08301020082085ca81166a03245b440b981d634946c8406781e642b2007c00f0856019a047cf9703fe03aa03fc0dd18c5019e033800f011e003c13d800f04ee01fc69c8331024645fc0c680672066003c6998383021602e4779819503de05ec05780e707be3bb422c8ee882f73bcc6ea817b04a506561a88414817301fc0c680672066003c69983830d2a02e412481cb1cfe0d3c28482be831b04fc202417b88be33aa085c6d7155502e603f8125017103966f4801e80ff019c142800f07060e7c69980392112335c03f90df0c3500e62c8859707d600e205ccb8901722a72033c00f04f6019c13b800e8163366432a40678162019c5c98c390246003c5ff8c55147e16cc19680e522fa2f3c140830b1882111c25382d70822313a072cbcf147e04041b48281071e0c2c1c18185061a1e3c3c98c490fb61f4c2e08345005a313c36a84cb0e6a1a5434d818b01ca0bac08f85070a8e02b2072caab024a34040ce40678162019c5e08123144e06f418781f916fd02e66108c0f01b63052033c0b1065a0c6c007812301721b5c4f185c1023233e4208857100ce398a05cc12301620cb418d800f0706065c0db80b901ca1704399810b1322194477840b1801e02c40bd8c5517262f3c61c8c4115561abc7008a3f0b662d3438f8c4f0ba6272441188370dba31242e089e282f702c400781230e9e085c5f98ad514d2278c0de85c10a9502c60078197016231545c98c391882036c700917c81630e340bd874f042e32145f980b114d105ee00780b3032a03fc16e821681cb04640728e4121a6289a091ce01001d03ee33390d681db13e417240e5823233e472040b999721622058c5b30a0501a657580c9163900a605481ba803304040b680b10159003e00c8b2916ee003c62a834114d20db40149033193a01a41938ad503622cf409281271afa3082014c019001e315413c8bb919262ca45f9831f068229a41cc8b7700d2040456a81b1056a0e4c356825721ba328a00cc02900d200a413c80190336) (ReplayFast.packedGroup 6 0x6b42b180c50ad2049c3148aec818b044453c8829020210ac2e287930c9602e68bc87d3053101761bc860508ee0fd419a842b20da125c329813d0d5a1d3415a8a0e809b00a41cc807703fa17340b1855501a615441fa88270b5212842b483b104f6178c88d908301f2031403f8035034a0eb405c853e802701dc01481fd00ba04cc02681a1037e034c1fa842b002616543a685510b522a5c5e18b4117d226f4093839303ca043c5f6890b0f3a2f7425087910c3e42020d0c74d1451017601481fd0a26083410d821f1052040402e87930f0e1c6c0d0421f866a11dc3a68400841b064c0b1805d837e16a402e408b836a0b52014c74d0ea200a202ec551041900a610f80770a2a07f42e68bd114822e542a883f50b52209c2b4820d09422ab460081770b8a07f452085e32236420c0458709092e0b9c39681b900ba00a42678f42843f07f410ec74d038706fc0e18a40842f0f3c82180dc842b0c8400c4211892a083e08081051475083609585fa83fb07f41a0820983fa3fa409b41fd83fa1882088c111157d07f67a8851483731d3462541ad837206b20fdc5570da500a62df802883a316ac0e8419795e2065a052c5d3014902c66f580b082530dcc09441f986da19da0f9c5ad093107662ae81d883df16bc69b41eb8b5a1b820f2c1b9174101de147807680730a3c01c40c3851e030a088c451022107662588300839b10a4248407980f21ce20e5c3e3081d033e34780ce83933f6c7db845f1c0504e609c8b94835f06bc50a41c58ce23c620e0c12f140906be0648a38834726f4600416d88723f6201cc16d04ee068c31081a3051e05b41bf81af050a0e8c01c91350d2e0fd20d7c1a3017a0a3c0b683f50d2e3d4c38341a3851e05b42f281a304f217a20d1c28f02da17941bf903320da171434982910ac6045435c857122c2195c78c41938e9a269a0c2d14f228227e46d9410d86aa0d2c81140a98076421a039c073015101de0618133009a05b408683990aa206fc0dc85130bca0ec41338cff2066351409f81a322ae15c403b89e6821b070c0dc85e5021a0444551416d83260dcc25e80c3026601340c981c10a2604fc0d7839309c21e74093855102da11941cc86210f220e4c0b983730bca058c2d4890b094207140e48cf119e609ec2d485bf0f22188c109836d030a1f2c07f827f22662ccc1ad83d3090e19f435141c9839215d20e2c5a9038907261e585bf210242442ca86b482db18842a28f5102d9070602680c30a2604fc0c981af024e15442f28630835f099c1d890330a2617942b8813f0aa23a140d1c12b03431d3454f41938a2a09f421581378222169a090c74d0d2103f60dc81bf13e1030e090804d018606e423140c3826e09ec0268137018611441d380fc8187013409981370242118c11b863f20660dcc2e2906d22f21a1c36a8f51032611a42d485e508c217443a68c9b1922043c061419394ce282c6c68a58824306bc09b80bd1ea204840da80bd0bbe004c0b14121826e04840d7410f8ba241ec254810e82db1d140b181f3174204943ce879f0f221e1c13d816c8243070409940c7a26e179a061c36d04260e4c0b981030cda1e3c3ca87930f461ee441c81a3034241f410c84e70186031c09085850992064c3aa82830392200c15484f3006208d20e0c0bd1ea217441cc85df002641fc6358541089219e430b879d0f461e4442b81630ac616a40e085eb0a8a128482e81c5812e02dc8aa8622838319b40ddc27b0c4506be09b804d031a0ec20d6c1bf13e9063614580bc827341ec6214137826601341f0874d0d221d442f285e92066312c2d18559027229040da818d0ba205e409b88b8831b17942f48139148206d41bf85c5085641b4349817901ee0a444c886ad056903c606480f08273007405e413382661d345c04133809a04cc2aa866f20660d040dc860507ea16a421585c5039a45e436a874d175e2cdc5da8d110cd904ce3a88534821b00748bf40c580c60312026c04d026604e405e818d043604320c6c74902222f8a09cc04d0266178c00980d2826701343a880ba82272a2449440d38e8a1d345fb40bb8e9a2f42054c06f0d9224a2026c04d01520dec0c640a9817602f2026cc6301a2441c2f183a502ee013405483f501a60dcc00980fb050a0ca411880cb1666408c206822300c60994304807f20ba1f6207dcc6301a20e942f18d2b220e050407d800d11ca3b2a069c04d015206b41fa40a99ca6318c06883a50bc634ac069404d98c603441d285e31a56441c0bb80bd026601d405481af06e604e42df8de70996044c1ea8b330a1e0aac01a804c827302f42f18013074a0dcc09c8853220e318c0bb85450a7e420c88d83af0ab602440d28533055e00d47c7416d837e156c081866d02da0c5c5a541af817a06b62f2857f0bd1069669490ec831b0e940bb90832236026c32e821d048505fe1e183b502fe1392086c11117c902ee88d90830cba178c1d28177031a1c0c24f85410c120874883803500c602ec29d8533087a0f7440640d3821a034c2f183a51a56441c0a088e518c60df42328a1701f6190a0c6cde7089215020bdc4bf01aa069c05483b282730e940d7853d0e1604e40fb84b8821718743d740fb82ee1de42d2835a817f0e3405f40f982ee0e94841911b18c603e488340dd8726382a034cdf3045d000e001806900c6)))) (q (q (q (ReplayFast.packedGroup 6 0x4c611419380262b2a0c6c0131945062e0098ad48307004c62a417f80262fca0bdc01316f105e60098b7682c7004c575413d80262caa09bc013141904d60098a4a8267004c594412d80263252090c0131771046e0098c848223004c534410f80263272085c013184103f60098ad68187004c63b40b580262fcc2de85db01863d8405a8bf12032335423a811a816b004c5f98b9b17a2030c1c2826117860c3c1768b81071a02d427087a30fe60cec70e8b408187004c5f98b9b01862f4205ac01317e606dc5cd8bd081570ccc306843b14de3902027c441009e10fa045c1bd0362444c55184a71559021e52081b713e9013e2b68de8808f176c2fb80470be901063a3874f14d900e601781b7037a27da017c013009e315c01c8b971a4e2abc1d180ab005e314c2b38c4d0a8e41fc3248c4518061bec2eb8391008218ac5e980ff020603dc521404f8026315c01c8b971a4e2abc1d180ab005e314c2b38c4d010e30cc0d88a431c3a013c2608c3d052e1a9c045907f0c920f0c6018533024a3ada01cc013010e30cc62b8c5900721f144378c4509561abc05a80fd16ae097c3628aaf0efe022a07ec01318ae02ac0178c531c3a290c0d883fd155d02d600980391026316462b80ab005e314c2b38c4d010e30cc05a84c1187a076403e8b08816b31640438c33188a12ac3388f10807331143d0802f18a600e455780dd024a41fc6014039815600bc1fe8c52805f004c0558547010e30cc62b802f155e05dc2ee8d27172e02d461e8c59188a0f8c2e986af0bc22094408902902220f0c62685b718c6441c08f80a50a3e1bec2628039125102d60098c57005e1dfc557402f8026049c2ea80ab010e30cc62b8c4507c602d442288490ec21e9406e8b97005e17842ed890f187902d6009854718ae149437d86ff0b36300a055c087186602d46298553002631140438c3318b212ac0558aaf016a314c1f18c57024e03f4260810b1e0a06c45218e1d0d4e022c7e7410b87e20fbc32c8ec081fb3f241f88ebc8157004c62b85dd1e9630f407e8c4d0b5602d462984c7010e02ac62284471a4e2e5c2e98c3318b21abc2f08823102e042c0e88a431c3a022a07ec01318ae177444540b58026315c2ec80b51e9630f404380fc805f004c62b86ad005d02d6009829f18ad02562eb82168043025401040878026315c1e4801318ae130c629810f0ada31340908aaf024e04b461e8133010e290c81f81b1219233a405a8e82810f004c62b84c3010d04ce0098c53021e315c2b68c4d02422abc0968c3d098604cc0438a42826706c40818e4519be02d2096c013083e315a090c01318ae130c2ee81210be901ce0688073074a04c4065802102f610741e641218026315c629810f0ada313462c85b9187a318c883911b2106030408f8c450df61ab436840b5820616bc2a684c70baa05cc0f383770241013e0098c4d18ae38745ab804f07f202d461e83d9078604b462c40b58026315c05a83f9009e16f40998f33078d04ce0098c570b7a02d41688482825b12c434686a71f71021e0098c570bb604ca027c013009e2abc62b85bd000e0024002813718a604d4096808717a60ef409384db0d560c841998eb2826f004c62b85d90267004c7ff8c56809f004c0278c56824306c40c141118956072a087c01312d6315a085c171088e205c41b87e902fe343207ec0131866315c626855f08a20f0c07e810f1c3a042a087c08b0d4e3efa085cc33189a0f0c62c855f08a203f42588fb51df6290c0d88063155d03f60098c33189a157c62b8759052e419469e8a4281f30d8c7ae8a3081ef16f442a40d3871a2b4a001c013000503363a38ca6818b029463c40c38e8e2fda02cc0130706003c17683830b761ccc3988695156e01643b68014817b1a3455140bb81762c8c36d8af281771b6436f8af6804b00943938042817317648d340ab98661524626408b98b22d5c3468c3c80ef01dc3a38cb480ef2cb43a78b0880bb1d0c54640558e862ab2026c68b0d122d3a011c307004501060668c0280470d7c7b5401b872e008a009c0410036004c02a80d3031a013202ac2790185013602080130e9a2fc2020c01b008201344044041803614fc0208077032602f47a881630b5206fc35481ba809b0a3c009832f009a41fc02e404d80ee006c009907f0682086c07e804d060620a4080842b0b8a1e4c05c805480ef41fc020405d8e9a2c9202ac01308d1013600982ac80831d1400981ce8073138c2cf401b8ea217942f4801307da006c09b80bb022a030a00dc01307da41fc09b80390412006c09085d10e9a158c360862708f5006e10485e50bd204dc2e2828f00260fb483f85df02ee446c1d2832d09ba010400d81190ac6083c73186b50a660e82020c6990d26062a01cc5e50bd23fa410e40298082074c19f81f880271d340098279005207f402681c3007101363a88bd08053004c13c874d0026402409085e50bd207f42e681790d8206d4014847b04ee03dc02a809d0b4e153c026405582f217942f483a30b9a153c02685a70b8a017466886d50e5a1cc434c84970a021cf4055859300a901763a881b8809b16a4085402983fa022c360401380ee00a40fe8513002601341bc821b00ba03140df813307ea10ac8368497027a1ab43a68a9716820ad45f440c58e9a07f40148013009a144c10d805d0b52) (ReplayFast.packedGroup 6 0x35c02c418f84620294097826704f2119c5cd818e814b119408880a5148105ce2db82b0825f043c6258b9b14c503de08d85b10e4617540db81b102e604bc520818301ee03fc62184470db2460a097c1b104ce09e4233818f173604cc0978120831f070450e41318642095a08dc1311876046c02d89a119121bec0c7916f023e064400982291b960ac463e85330b6e320c64085d303d60b347ad4191826230ec08d818f0eae03048b7811f13421bec2ed90750d5a0e641b9826720120ebc58c8c11174a0c14870418f823604c461d8b9b14aa268437d805b19122afc0d8818f002609643c787db13fe304483f8c830baa049c117418f823604c461d8b9b14aa2afc0d8805b19120dc411482b104ce16dc60880a1190104c608d81950a8e072c0c78c810ace320c1928131157e06444c34131832a046c0c78c810ada078c098418f89ae063c0e58363037a065408d856b0e8e32240f1907f157e028460841cb832a295401b8c830e8e046c70e85bd0bb632247a981d70d7a1ce20cac11b1e8204c20c8c74703de32220c7c0c5190505a61b1841882631d1c64441058ce23bc2062c037001a0d8c19280be801b05a4062800d159a27d42ab821b037a28c4081819505ce1e4c1cf801310721a7c0f98ad8801b144c006821d02090036006826b043503160be803782d2003428983a7006e119c09f8195061e1bfc06289f502621194009832d1d6a2a2466a8ad921961b6c75941318a261d1c10e8ad8818b06dc16e82d5137a03fc00980f7008240cc5314037801a00dc2de839f059203140c880ff05ba059a062c39f0592176c1be80130262063c09391510f3e1d1c814873d1346325c37d80c4831f0e7c1648166826304c40b3c74715b104c610581058e8e328201bc9f5064a00dc0204073802604145314037873e059c1ae80be801b144c0b4813102d201cc2898747194229b401b91070282003463180d1074a17742de818f0a3505a600781ca80e701cc0078747037101ce2898169026201cc020413190860782039c39d195a04c426b85130bba349c0c384d51ede05dc2de807282d3144c3a385dd1a4e05dc1d28c63220e085c068814114da05a403f8e268463003c0dc4019803215e4056422f8aae0852116c267002507f600781fd0bd108ae6e08fd107fe3f0210fc11d01761d3c74a81e3a20e3d0488d853303c3318c1d28d270bba05dc2dd81671fce3d0486a84c113fa15cc2718679077d057e2db85f4823b003c6e840bb81761d5c8b789a10d9e08aa05dc221023a1d5c8b78d2702ee130c10f846b134209ec4fe877f18ba0f9c0f0809103ee18247b180df10f208c437781e305de364408c815f087602ec4ce873a8457018c02342278a5a11aa110c7570bba0384167421f8bba268a10ecf411fce130c2b9421b837a0d8c4a742198b7606ae3a1802e80e7167c03984e3210501ce1ce8f6f0bba06ac5a684c108de01cc2b942178b761ad47a0420d801e05ea105c54d041504de09b8a090e9e283a09bca0f026e016c3a18a10804704940db80230b861fcc2c08cca84170c6c082898683f709e40fd4209813e38220cfcab31ef2379427c819e83fb099c00141fb8242003c0fcc743037d07be08090330025079e0f38b370d1e2e920f3c68b0d122cc20b1cae70986058a0f2c60f14fe1a2c56041d9941e18d452a4195824e04ac54f417f995e3374659814919cd0476312811c82d736e40a78ebe82bf06540af8d8702b635b20afc15f02ca392a0abc69d101905161058ee50bfe051429c8e151e3618cc31b86711e4e3c0421184591aa63c2c3ff848f106206ea0a2c16b02ae3bd48618e88816b0dfc39886d5016a016c6218c4b1876314426385d300b220fc0fd8261180101662d588351c1a07bc02c40d78f4603741768b94816b151c1bf87310daa1ccc34385d90ad617d4049c4a10452310c6258c3b186216ac1e18f31103220e46a8821900b3290407f80f6802705fc0098a9702ee177402c8bf70b7601845e889c122de1d5c8c28717059e262c14f852b01262914236844e80c301845f68013152e158419280b501ae28a41b1826b22e1035e02c8bf70026394c54b40b580b22fdc0098a97037a394c514406182fe004c54b80610efe2f8a030c013152e05fc6938b810716177402c8bf7064a16ec2f988cf074a041c51480d7168101660bf8013152e018402c8a2880c305fc3a38bd100c202962db8fae80c305fc0098a970e8e2f442da837100c22fc43928bed0db207bc41c88870e5209ec3bf873a80c305fc030817f00262a5c3a38bd122de0294514810309ae046439286ab0ac21b6426c8e74814b004c54b817f00b3051402c4013816a28a40d8801280c30a7c5f640598e8e2f42009c01317a20e3405a8a2902fe07645a0805917e213843ce879f0f2240a45188bed0b6e2fa4739812702fe15b45ee8747014a2fdc37f8061178501660bf829f0e8e01645fb41d9816a28a40bf81d917e2176414f890f17da04645f18103013e37341e48be317da2f746f582c283b3004c5e8838d016a28a40bf84e10f3a1e443d7841f17c5004e13d817f0452176c02d82b1121e2fdc2db86a70e7619345f6400f8026003a0e8c0131961073e0098ce48397004c67741c38026443a0dfc013177506ee00984b68373004c65441b58026321a0d6c01314d506960098c088343)) (q (ReplayFast.packedGroup 6 0x21e4788408d832a046a028c2770116330c70e80e901ce038426084c300c60142041c163161a2c4c06d8a7080a3213c6c28ddb1c26014420584eb01523c62028c84f1b0a0144112808308be3c7c1248511011a2b0c0e340a9a1ea40f48bd8567207e0522045cf15098619c479040839732316c0648ab080eb0514790407188b2116c793824f1bbd01ae0b089ed037a2a8a033c08b010e27bc25389ed036e28da01fc3fb007d012e0ad815102ca39b475c804b1b6101960ad815100ce019473b84bb1cdd019e76384bb1d75012e079803b00ca268c08b40498a8e05740a991871ce202a475f403f8ce23f4201ec181007a0fe4203840907f636f48bd8db4807b060425080051c3a09dc13d80251346009c446807120c210fa013c181004e05640b28e691f1603cc08b8119015e07746ff8f4908b600f2013c181044a36746d4815b1ade03cc08b8119015e07746af8d9508b604ea012c48b043e29340de8c30802f223400b83f90ce208aa00bc017225605ac07084c322ed005e0c08f7d05ee005c6dc81651f49005e07084c308f9001e5378672800b00142fb8e1d04f6012c013856d085e001c08c833300cd001e013842f0ada012c00280071c3a09ec0128fe70bb6005c1f4832700ed005e0248435229242b400b835705b603d432087d90c260af405b81e12369005e1bd8277215a40fc00b80f501b20b0412380ea804b009c217856d000a001c70e827704f6009421a90ad207e005c06c80eb047600ca012c27b004e0cc42b6800504ee00943208fe70bb6061c3774025804e15b413d8331007e0014012824910be37a201fc0b7015e091c8a98024804f012c00280071c3a09ec01380e3007e426c3c080830b6e13f403583310666009412483c720a101ae33884fd213601d41bd8f3f01620c9c0358ef0816329bc08280a7864a134a03ac6710a1a1a1403a8a6f1de101d633880748107009c01f80e3000a03bc1ec40758a4601ae73281471d59019e34283e88097012c70e80671ee20014003827704f615b42b5842d027e0ef403a80b700d603aa03acde922a60f7c012860701560ccc6668d9080973dc4013c005000e09dc013808307b237ac0914027a1ce011a012c37b0cc10016003827701ce13042619051004e17b4002804b0ace0ef4807802507b5012e01385ed0982130c82880e704ee076c1eb802583c2137a002c0270bda130c26081f50bde414407380e9000e387413b827b0096076c1eb83d90a0a41940e68607000a080c0128ac30155012e428817f20a213bc025824d0c7a076416282c7050a0cc2025c1e10c9241cc39f40278982130c0748027029a3b3c3ac40278982130c82880e701d2001c70e827704f6012c80783d907b616dc30386090c6e190466685f3053e06cc2c9813f004a142c28384d106f6009c160404b80920ef40a1829f0a0a0cca003c5dd000e039c07084c109863dbc0d482e920a20d440f0839d0162403c14f8140800f01d43bf804b0bba05dc13d800706620ccc0f4839d06f60a140248cd7058e113c3208fe703de45b427a861280eb01fc053827b01be17dc06a80070efe012c2ee82771fce057c88383a50bba01d408783d7083615ac0a0859b040e364403b410f8c1227f203ac3a503d20f7c03a8cc30225029e2ee80eb03e606a2003c007002e029c068810f01d607ce7b885f680cf13f4033404b8bba191402585f90be900ce1988033066507be1cf866483d707dc73d80ea83c30d1c67640ab823202aa0ecc33303b21a142b6856b02320f7c1de83e883b30ccc42883d707b61a141f485670779009653780250071052674381491c91075e0ec80390e86075a0cbc19706c6078453d80bf164d07861b181e10e9629e20f0c0bf0e962c920cbca01140e065c4f040e5848e092407241d9837a01020ebc1c11481072e04381c1837a06c455641b99f363e8c22d8dfc82c306dc0b0419786ca02fa0b0c1b1146d05365788197029a05240b08e84829b360c0a68d70834f330c42741958e963182041c4c1016e1dfc075808301dd06463a1811a831f227c0c7840907f636ca0c7cdaf08063eca062c0c518e102d605a802e82cf1d3c0b3412f8ee243d400a410f834e44b207bcc31184e2e3c61480951541009e177802681e3163c16840ef8b72243c66c85951e6d035e1018522816b30c4613895515422e3c57d80f1185102ce13d80a5801e17a2049ca41006e299a02cc1b1036e01640528093022206340c1800f0462119413c8267021e0484233813303da049418980d70ac21b641cc8c6b0bbe4124097827b01de03a412582b703a2010a049c0a500b206dc0d8811b0452130c5208c51186211942de8e1d0bb2312c2f98b55016a157c067802f0db2024a052c059036e06c4052826704f2119c09280b30222299c5028a1d1b9617640f682cf0732268413d90490a6607643538ea2816706c40db8059014a02cc5cd818c816711940d881b700b202941338467024a09e407b858b0b9216f40dc81330242043c18981ed016645d406b82b90ac21b64097c39920921cf475285331f21035e13d86a703a23aba059c5bd0b9206e42d080970166074406b817881ef046c81887a7012e3d6400782310242043c0e881790b62035e1098e32814b29040c184cd18a1016609381b70362046c052812f01ee08c40c78c5914820e1482086d51886) (ReplayFast.packedGroup 6 0x87c60540499816087c54d81a5180e176c4878c0501b62e1c1768385070628b433a8b448083302c10f848b04f22e1c0248c05043e0102024c41f0349010654d80db180d00f60be81d51a622f7a01cc743000500b601c80128037406c0164003800607f400980410036060c0de81b70222062c0ba837d04e6178c8838c63074a017c695814114a20a1c0489082803707f40858013008200f40c581330626006c804812104f6446c4fe8179007e3d8a020c013014a006c1b981fd021609e40998121062607b41cc8cff000a39f40bc803f01f604fa01fc3990bbe31ac39e86ad0df61c64331401b83fa042c08f81250256062c00d818c80070a3c001403d836201647a8811080731b6c36f8ca0806706c41dd4031806200cc8b58b1a80671a2c3448adc8063046c570868f165900ae108820f1441009e630868d16c10096009810100e5007e6058a4d186231b41c480f8802f06f407c4007814a001c00787430279001e001800f000e005c13d874302f5001e1b98c6301a2441c80485e3001e032c454832902520014031807f006a088c0488265021a10343048683000e3b4c3ec905d03a2067200bd009001e07e41128c630182441c08f90090bc60e5c00781770e8604b40d0838f082e1f0c3ef800306e604f40e7831504aa0b4c37d827f04e21d0200ac11906663992005cfab1f4211746fd40079f5a3eac35f8fa0800b02cc00b80051c3a09dc13d8025004e005400386710bb63f9c4d1800b016e445c40690910d3a10e411e82490c0619ac20d80330c2634748a580aa8017001c33885db134600547f383f9004e09ec13b8e1d000a005c01286ad044a002c01c803f064a03940cb853d0ad60cc47778ee91d9a1584300400b8ce2176c4d18fe7064e002c3a781aa8017002c0178aad0272312c0638a4080170104256836307521fcc3fa87a30f2228c45668baf20f63232003c015004e09ec13b8e1d000a005c01286ad0bb600ac071803d1346002c01c80311fce00fc192801f032e092c29e856b0662001a005c02b007a020407180151fce09ec13b8e1d000a005c01280510016007c08d8f110d7e3c7a005c23d0492002c28e803301ad00f601580150bb609ec13b8e1d000a005c01286ad007a0124193804a809300f4028802b01c600547f3802704f609dc70e8005002e009405a83230091014601580e30bb6005413d82771c3a001400b80250d5a236440680d50d3a07bc0ff4049811a007c11e800b0091012e778833306620a1429e839f030e44a43a084210a2e1c24019834d0ae623c411e8646807b00ac07180151fce09ec13b8e1d000a005c012808b007200f401f8325003e08f428e83f3084201260198ef0807b00ac071801504f609dc70e8005002e0094018c80d212208f4019803080732bfc58386af15c900ae00b86ad04f609dc70e8025002a176c077827704f600e4057808f01d60e7c6928740802b009c13d82771c3a001400b80250d5a03a426084c30ce200ac01e84ed0aca3c643b88014807f046c3a78afc807b020c585402b8bb600e401584f721b100ae2ed803904720914687802b073e0be43a0402b8bb600aa01ccac31a36092411c8333066200cc0ef859d03dd00c61928ef0804f22d400b40258d5a420c012808713de1abc4f281b7142900960e081b1037a444c3578a86802f00c413d8e1d000a0094261801704ee330c43c80b118c63f9c0eb4025802e09dc66188790062001470e827b004a009c07480e70982018c0358a6f00fa32f46d78d5d08be36fc11e82490a2200cc6c8402784f638740188025002e09dc6618879000a3f9c01380350862063a013c27b004a00e4013803d038212ac889403d810e12ac4f7402784f629bc03e82771b6e037c7168027036e06c40d7402784f6009c0de8054804f021c3a589e8802f005c01880051c3a09ec01f84c3004e00f47ee815700cd00fe012803f006a10c4115403f804a29bc03e8fc11b8203a47ee803f07f644a4032853d06623eb2013c017000a130c7ee8fc1000a005c261803d0062387413d802700cd00f601a910712520fdc21f4027802e00c42ed8e1d04f623640f78331007a00d453783271f59005e01885db000a387413d80170ce2106c261835106a60e940198a6f064e3e747d28067007a10e47a540178c6618e401885db000a387413d86710986203400b804b1f763e740338331202a441a00bc671098600c42ed80051c3a09dc112802700f6005c024816c802f130c1fc80171b723e3402984ae804f176c33889a307f200c470e827704f6019c6318035220e24a40368701004d00c62ed800504ee09ec028810501e6044c0188f2100e2022431c8edb09e601d43ff8d8901ea20c406f848103750226689841b06a200cc084403189423f9c13b827b044a330c43c8d0f01b240ac78f8459015e07ac6ed80310a321ffc3ba80a30112384c06f8ac30152346a089cf011dfa043e6618878820b0fe40828f01034e3bf2082c3f908120fec07a8cc3020a213c6c24105909e430478340f59e42362425d8f0a81e7014413d84a101df3f9c03b40d9816e07ac06ac00504f62034848823d049200cc29140b181be10fc221865f0ad6347a057c27b01c608ec12390d91a1e00ca054c2390065022e57d8b130e962c52028c00504ee01447808ef91986130c4278efc80a309dc0458cc300a2))) (q (q (ReplayFast.packedGroup 6 0x10e02d8002807b0c9c338803f1b490006001803d0012010c000811b00b611ac5cd8faf165a1ab453685a10b6e027c1b6804703121e3c3ca87bf0f72198c6ab8c2503a608b2023c05b19422e6c0818a6c80030024021803d0236000c1148279000a1c94353868f0e4a011c38786d9000205cc01682671642089c60d820118ba19c40f68f92808f16c434782130fce08cc0348881012e027c3df87db1b8e28140e989a108d6004c37d86ad04ce096c2334043800600f408d822904f200145b5844700b611ac5cd8faf16f60f9c0878cc3026e16842db87230dde05c45b886d9008631745ba8103011d010e01883d71f8500f620f8002806b06c401e4033807e36ea004c0330012000c13c80051736021c01a856720fe0ff402e8743143a2ebc0368b8a806b09e403080050066000c20f81e70e4a1a9c23589a10e8608a45768a8d008e1d5c037803503ee043c027804280c3001401980031736021c13c874313421bec5cd8bb5143a3ebc2ea8127036216dc0118bae806700242a3800304f200140308717177a2ce40038a8f083e26845cd8ba7143e1a342d9836d01222edc5778327036200cc7798f1f17060ca468440918ace41fc5d8806d17190186001805b0006001420f86a68013000c13c80051b9617dc4b58ce101ce03a426086710e860244353861106f246144c5863b0bb21a9403086190cfa403c71183d70012050c81983ab06b60a34170814c8123371c38b8a1f16722e9c3468208811f174c8c14049809200fc0b7408d959a02343a78aa6811b2b340c9805b0e862b3a045c36d1d3902261e48002810f0dc41b78136810b0c8c00b408386c202fa040ccbb202501fe2fb8002803f12ac00f407d8946007a03dc409003d01e61ff801e80eb0fec00f4067837a019a039c1bd02d101c61b386c680db06c40504065837a0192003c0bb000d003e34f800e80d30dbc0344065861e052a01dc5bd1c4e00ec42e40638f2e037202bc00504f901262af801e803706c40808391024a006c2bc805680370c8400d80ad0e220812001c0490005018600f866907de0612008c0090022021202fc4b1003d014e22e8cda8093003c2f48743001e001c07e800503f609e41068049025a06c415381ad1ea206d2028c3e3003d01260968d8d037d009e1b8802680830c9c053403f80fa007a01cc1b91bee11646fc40318786007a014c565003d009e59e871500470a9469f401f803e009c74c801f004e40842ed85bb07a200c461380230916466c2a185f5220e420c88d85470182138c250811f0d5a1bec2998c290b3e30b422385d3098a126c4f585208047008c024801f004e00c461385b3204200a48198bc50072151c2b38c2d06420eec0288aa08053007c0138c2b007e00a45e2403f803e009c01890210d3e0e8c1cf83a500822a8409280f68073007c0138f41204100a600f80270046012418682e7008241fc61640278052009c030848a804f00a401c85b7004e014c88a4039804e00e40118049007e179c10f8c6c807f00a40138221043e31e2013c02900b6009a01ec1010261009e01c80230092009c12c881b0b6631848258c6f064204040318029003e017c1c9842704ae31ca013c02700c600e40148023009200f42db827916fa2f5c20f8faf01b62f52018c41f0051009e014826700820c5c0318125006209ec013403184f2089a013c02900ca19c4133804104f2176448786a71e3e009c0188b9d007e2d7a032c05b0051018e01c8029004601240318abb04b2179c5498ab504f2099c366406391a200a201cc02900b6018c3c787a3005200e42db80650e863eba032cabb18d2007c83d805e8073018c01c87930f0e0e640328bdf18de0dcc1338561075e0104182806c80cb0194246802880cb00a403187930f0e17dc2a3857320fe010418b806500db008c0248abb18de049489c4065805217dc2b9907f00820c5c4d085330a5e1bec031874315721e3c3ed87a320fa04942eb8e811d06070c16c4063805201868b789a100c214cc02985f680c3011c029c21f045100e601c87930f0e00a4030805b00a5018601c87930f0e00a401180490b6a1d0c63883210aae17c41dd811f22de2ae2029c0290046012463985570be2047c093916f157500e6014828f004600e402981190ce2392201cc29f0053003c01c80c2804700a47a880228053007c011841f2041008e00f8029004630c2014cb9b0006008e011811c804f009c344868b16b1008e70e801f173625c474c8f61208218ec164839f0b76176c35286111ea601e439c85291ec5007e3a780631faa008c062907f00820c446338029173a01941d3801f03c6387455c81f116bd008e7ea802900ca018c2ed9033064a01b425084c1173a078c0308ab90236319c1af80bf004609440388c7080db018c7f38fd480cf0c9407c40298746018c01482c91fc500a6024874f00ca019c031806d098201cc1d18c7902361a7c0308029162501ce03684a100c6019c032874b0b6a130408d8c670d1e1ebc04f8e8e80db1d1c03640718e160102036c74f00c63f9c63c406780ce018c1d181071fc5019e3a78b5e80cb122c10f81bd0092394c7ea4063801e1d1c061405f973e09e4619405381fe104c0ea4051843e30c2025caa9036228f2024ce2b146a04d4024805b149d01263a18a4c8083012460680410e8e2fe2024c0490916) (ReplayFast.packedGroup 6 0xa478c400b809a0004001856b0ace005400580e901ce002400c801d1c9e0034583401d800615ac2b38015001603a407380190982002408d804d0002000c01180ab16420ccc14b80311dd10066004804d0002000c01f80191c9e406419986ab005a36aa00cc671007e072c6c2400b8006002c2dc8f588017002c004c3270011002e00580010031002e00a80030ace15ac00e90651b3237ac005811a803b000c2b5801f003a3bb477480751de212ec775401d803e000c2b58d81003a3bb200fc0150006159c2b585d9009a00040028021003e038c013811a8043008408d80e3009a000400280278072072c80c86a68043013400080210396009c5568c4b00b200c4029867f1b3e053c7534027809a01f40db8ac680472c1c0db8a788043013400080031ffe01aa00ac001002a015a00fcda11f32053c03c8ea90a623e7a00ec07b1dd1006e3a780010355005600180010e9e005410c8f58802b000c2b58671002a00fc193800101d200646d240118006038c008803a802b1d3c00a4019a0fe0cc200ac0030ad600042b38b01002a006400f8afe802b000c2b38001160201340028adb0ad600243388a6f13f601dc57f81030cea005408a8afc803319c4000801901ce406403b4019801200047d08333003a011457e80311f6d00365908a0514f20e3400b4009864a0c14003800100ae01043428b0307360a1438582ff0a79001e0268001000a000c01b8007001227a45568a7d00aa0db401785db00c640cc5488101121e2a9402d8aa3013e16cc74b823e8013001c01b8557009a00040028003064a1d3c0b3800d1506072c4fa90330bb6004c0328a9f073e09842cd86a106921bec00c811f001212b413682fc80131c2438280030bfa01cc08d80970982125c0cd4007806e0014021800100121d0c01780370a26000c2ed800703623f9c02e89a301d240cc4fd83330079001e00080090e8600bc01b8007003628ac16a89bd144240cc51d401b8006176c09385d50aae006c01a8215070e3fba00dc513009a001c09f800100121d0c01781270aae000c00d9033177e137419686ff1d563ad42b680211d59006e00080090e86018c0174007800200243a1802f024e175401b855700060e7c130859b001e0d7437d8007004600ac09385d50aae288451d832104d23d6a003c0030b3600040048743005e176c2dd80370a26006c4d18a3918be0204003401b8006166c37d800100121d0c017839f001e176c09385d50aae085400080051676000c4878bc90cea2f1a004c1270baa00dc289804d0002001400181cb0126176c00d8013001200bc0138c4b00d230042cd890f1346310c62f86a7008e014478440698002013401b81cb0a26024c2ea80030036004c004802f0bb600145aa907d0f3a1e443d7890f032100261bf903304c2002200dc1270baa155c00d821505963002021c325008602fa011c21500462f2a031c51300bb08740014037810e01c401b806900de018c00185bd0a2600040028c43010600bc36d85db12e217d448784c301ce1a9c023857300a2017471384ff1fa5020e00180050105021e01b806900de018c0018001000a1d0c01780839fd240647b0904101ce29d446785f680e300dc034806f00c6004c00080030e8640145e9406f864a020a034c0630002001403480130e9e2cea034c03700020014190806916aa00dc1908069000600040028743200a2d5a034c35f017d00de0be80690e9e00da034c001009a2ab400190050355018e0018e4f01ce3fd2030d0050005017e5e686df188d0176097800280a71aac00286a70002011c26d805280b729f405e8aac80a73f146e2807b1fbd013e4b58002809b00048048056807306e40298038808f0004002802f009a2d5434580cf0235010e1b18361026d0086544901280132ab40d18c4a800f01447834001800e1d0c00040078006107c010811f00860004004800500be001c5b38c7f00c6097a003c0070086001402f8021023e0004004868d00b9001e027805f008e008408f80430012000c003886b10da1e8c3df87db0f6e03744d0846b0df61ab412d805b0426022c0388c1304ce2f9202dc043000a2db2003c0470086001435380210002001c00182790bb62684235839905f61ab436284a10bee21a41d78373033e03b40aa843900b5017e02780430002001c004800503ca2a1456085b30132027c3dd87f1047e2b22027c0430002001c001804f173627da02ec0950b31013e0028003009e2e6c09b404f8006010c00080091736295c1538a5e808f010c00080070012001453d804f15c5008600180210d5a11aa010c04300420024000800714f60014571805d008e281a02ec00714f63d44027cb1f054e2c6a023c2130362090458f4021800609e402385db00ba130c62e896b0ada03c42fa858d0b7a013c07180df1986089c133867b02321a047488020809f000c4b5856d098631744d080030002010c00282790bb6243c35385db0bea16f42c8810f0136089c027868104ce04640a48e39075a0b8a02ec043000a000c2ed890f0d4e0004003867100b60174070803f1af236146df8d610332079202ec0010ce2010c00280030bb6243c353803f009d016e3388043000a000c48786a70002001c00480e901c6037c2fa85b710e2016c5608c7f0192007c716405b80be0722027cdb70d8636fa023c46b0005)) (q (ReplayFast.packedGroup 4 0x348198013192201940f88c1f013a2ed2002c0050006002c003800e80230184001874f001b000c00580070199000e004800d2066020c001400d800e002c00081ab18a1000e003800b000228f4026801518a200145a880030bb630fc4878675186d00260058003001216f4006857309860ac2007c74f16e9002600780090016001c0268011002e0232008c00f0012002c003838d00222c940428c9a80231d3c004400f8012001c005843280130134003800b0002005451e8007000a002c0008b51188e19b43c9875f06da0134554800d0a8e000c628800900da1d0c5fe802f0b360e7c37d800f00be1c82006c04f0052003400c81c4801b013c003800b0002003401480110ce200cc5814019836e002c003804d089900360058007009a00040068015809606dc0de89f0801b003402780090016001c0008005002a2d4451e836d00922c0a00ac00d0016001c0268015002e27c200ac009071a1d3c00a400d800e002c0008c47009a02340db804f0019005e033874f01a5005600580070002326c00b80928017000c2ec800b002a17cc2dd801a802b0054005807e802b0134000801d0396005400580030986006408c80250052391a00ec00b0172000a00ac00b0006176400a826f01ce393a00cc29f00050056044800b009a00040e5800d8ce2) (ReplayFast.packedGroup 1 0x61d3c0018009064a0014026800700160004008801514ce2b4c1c685fd0236))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27451 : (runProg 6 (evenMask 217) (s27451,get4 s27451 0) p27451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [12, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h52 h60 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27451 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z984 u84 84),(R Z5082 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1823,(R Z5659 u120 120),Z1823,Z1823⟩,⟨(R u49 Z2494 49),Z7004,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3873,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1255 29),Z5217,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R Z5798 u120 120),Z1971,Z1971⟩,⟨(R u113 Z2720 113),(R Z7298 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4307 u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1409,(R Z5366 u84 84),Z1409,Z1409⟩,⟨Z2179,(R Z6307 u80 80),Z2179,Z2179⟩,⟨(R Z3025 u63 63),(R Z7449 u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z692,Z4564,Z692,Z692⟩,⟨(R u93 Z1534 93),(R Z5517 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2304 45),(R Z6782 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3390,(R Z7555 u52 52),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),Z5116,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,(R Z5698 u120 120),Z1851,Z1851⟩,⟨(R u113 Z2519 113),Z7087,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4151,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1330,Z5258,Z1330,Z1330⟩,⟨Z2030,(R Z5848 u120 120),Z2030,Z2030⟩,⟨(R Z2781 u120 120),(R Z7326 u52 52),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u12 Z513 12),Z4363,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5399 u84 84) u120 120),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2212,(R Z6378 u52 52),Z2212,Z2212⟩,⟨(R u60 (R Z3076 u52 52) 60),(R (R Z7475 u52 52) u80 80),(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩,⟨⟨Z747,(R Z4608 u120 120),Z747,Z747⟩,⟨(R u93 Z1593 93),(R Z5551 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2329,Z6831,Z2329,Z2329⟩,⟨Z3464,(R Z7706 u52 52),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R Z5144 u120 120),Z1128,Z1128⟩,⟨Z1869,(R Z5727 u103 103),Z1869,Z1869⟩,⟨(R u113 Z2556 113),(R Z7191 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z4182,Z300,Z300⟩,⟨Z1355,Z5283,Z1355,Z1355⟩,⟨(R u72 Z2071 72),Z6014,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u64 Z2848 64),(R Z7377 u52 52),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4455 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1476 29),(R Z5439 u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2239,Z6582,Z2239,Z2239⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7514,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z793,(R Z4660 u120 120),Z793,Z793⟩,⟨Z1712,Z5593,Z1712,Z1712⟩,⟨(R u109 Z2361 109),(R Z6870 u52 52),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3538,(R Z7755 u52 52),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1173 u24 24),Z5173,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1945,Z5759,Z1945,Z1945⟩,⟨(R u113 Z2614 113),Z7240,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4231,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1389,(R (R Z5323 u84 84) u120 120),Z1389,Z1389⟩,⟨Z2156,Z6190,Z2156,Z2156⟩,⟨Z2965,(R Z7416 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u12 Z580 12),(R Z4524 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1502 29),Z5471,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6742 u52 52),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3335,(R Z7533 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R Z930 u84 84),(R Z5057 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1765,Z5620,Z1765,Z1765⟩,⟨(R u109 Z2421 109),(R Z6944 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3577,Z7810,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,Z5091,Z991,Z991⟩,⟨Z1831,Z5667,Z1831,Z1831⟩,⟨(R u113 Z2507 113),(R Z7022 u52 52),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3877,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1287 93),(R Z5227 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1975,(R Z5812 u120 120),Z1975,Z1975⟩,⟨Z2748,(R Z7303 u80 80),Z2748,Z2748⟩⟩,⟨⟨Z491,Z4334,Z491,Z491⟩,⟨Z1415,(R Z5371 u84 84),Z1415,Z1415⟩,⟨Z2184,(R Z6318 u80 80),Z2184,Z2184⟩,⟨(R u127 Z3043 127),(R Z7456 u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z696,Z4583,Z696,Z696⟩,⟨(R u29 Z1554 29),Z5527,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2312 45),(R Z6789 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3436,Z7583,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3686,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z5123 u120 120),Z1105,Z1105⟩,⟨Z1855,(R Z5709 u103 103),Z1855,Z1855⟩,⟨(R u49 Z2528 49),Z7092,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4158 u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1341,Z5262,Z1341,Z1341⟩,⟨Z2035,(R Z5864 u120 120),Z2035,Z2035⟩,⟨Z2785,Z7345,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z521 12),(R Z4390 u103 103),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1440,(R (R Z5408 u84 84) u120 120),Z1440,Z1440⟩,⟨Z2218,(R Z6426 u52 52),Z2218,Z2218⟩,⟨Z3183,(R Z7480 u80 80),Z3183,Z3183⟩⟩,⟨⟨(R Z772 u80 80),(R Z4623 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1627 u24 24),(R Z5561 u103 103),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u45 Z2333 45),Z6835,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3495,Z7715,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1134 88),Z5150,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1905 109),Z5733,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2575,(R (R Z7196 u52 52) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z320,Z4202,Z320,Z320⟩,⟨Z1359,(R Z5290 u103 103),Z1359,Z1359⟩,⟨(R u45 Z2089 45),Z6082,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u49 Z2895 49),Z7390,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z567 12),Z4491,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1485 93),(R Z5450 u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2244,(R Z6630 u52 52),Z2244,Z2244⟩,⟨(R u64 Z3278 64),Z7518,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4680 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R Z5600 u103 103),Z1736,Z1736⟩,⟨(R u109 Z2365 109),Z6887,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3543,Z7769,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3824,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1179 88),(R Z5183 u120 120),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1949,(R Z5766 u103 103),Z1949,Z1949⟩,⟨(R (R Z2675 u120 120) u124 124),Z7244,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z4239 u120 120),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1393,(R Z5331 u84 84),Z1393,Z1393⟩,⟨Z2160,(R Z6235 u80 80),Z2160,Z2160⟩,⟨Z2990,(R Z7434 u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z584 12),Z4535,(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R u29 Z1506 29),(R Z5483 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2270,Z6756,Z2270,Z2270⟩,⟨Z3351,Z7539,Z3351,Z3351⟩⟩,⟨⟨Z934,Z5062,Z934,Z934⟩,⟨Z1789,(R (R Z5628 u103 103) u120 120),Z1789,Z1789⟩,⟨(R u64 Z2455 64),Z6950,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3591,Z7825,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z5100,Z1042,Z1042⟩,⟨Z1840,(R Z5676 u120 120),Z1840,Z1840⟩,⟨(R u113 Z2511 113),(R Z7068 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4124,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1309,Z5236,Z1309,Z1309⟩,⟨Z1987,(R (R Z5824 u103 103) u120 120),Z1987,Z1987⟩,⟨Z2757,Z7310,Z2757,Z2757⟩⟩,⟨⟨Z504,Z4347,Z504,Z504⟩,⟨(R u60 Z1420 60),(R Z5377 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2188,(R Z6330 u80 80),Z2188,Z2188⟩,⟨(R u60 Z3055 60),(R (R Z7462 u52 52) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4592 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1565 29),Z5533,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2317 109),(R Z6800 u52 52),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3452,Z7615,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1118 u24 24),(R Z5134 u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1860,(R Z5713 u120 120),Z1860,Z1860⟩,⟨(R u49 Z2532 49),Z7164,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z286 72),Z4164,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1345,Z5268,Z1345,Z1345⟩,⟨Z2042,Z5966,Z2042,Z2042⟩,⟨Z2803,Z7349,Z2803,Z2803⟩⟩,⟨⟨Z550,Z4415,Z550,Z550⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5422,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2224,Z6506,Z2224,Z2224⟩,⟨(R (R Z3207 u125 125) u128 128),Z7491,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z778 12),(R Z4632 u103 103),(R u12 Z778 12),(R u12 Z778 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5570,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2337 45),Z6844,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3505,Z7734,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,(R Z5157 u103 103),Z1140,Z1140⟩,⟨Z1924,(R Z5739 u120 120),Z1924,Z1924⟩,⟨(R u49 Z2590 49),Z7204,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z328 72),Z4214,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1380,Z5298,Z1380,Z1380⟩,⟨(R u109 Z2121 109),Z6134,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R Z7402 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z571 12),(R Z4499 u120 120),(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u93 Z1490 93),Z5458,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u12 Z2249 12),(R Z6662 u52 52),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7524,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4695 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,(R Z5604 u120 120),Z1753,Z1753⟩,⟨(R u45 Z2386 45),Z6918,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3564,(R Z7783 u52 52),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,(R Z5198 u84 84),Z1190,Z1190⟩,⟨Z1956,(R Z5775 u120 120),Z1956,Z1956⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7268,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z421 1),Z4248,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1400,(R Z5341 u84 84),Z1400,Z1400⟩,⟨Z2165,Z6266,Z2165,Z2165⟩,⟨(R Z2994 u124 124),(R (R Z7438 u52 52) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4540 u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1510 29),(R Z5490 u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6764 u80 80),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3372,Z7543,Z3372,Z3372⟩⟩,⟨⟨Z943,Z5067,Z943,Z943⟩,⟨(R Z1813 u103 103),(R Z5639 u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2483 u80 80),Z6954,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3674,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),Z5108,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R Z5685 u103 103),Z1847,Z1847⟩,⟨(R u113 Z2515 113),Z7082,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z255,Z4146,Z255,Z255⟩,⟨Z1322,Z5247,Z1322,Z1322⟩,⟨Z2000,Z5838,Z2000,Z2000⟩,⟨Z2777,(R Z7314 u52 52),Z2777,Z2777⟩⟩,⟨⟨(R Z508 u76 76),(R Z4354 u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1424,(R (R Z5386 u84 84) u120 120),Z1424,Z1424⟩,⟨Z2199,(R Z6343 u80 80),Z2199,Z2199⟩,⟨(R u64 (R u60 Z3064 60) 64),(R (R Z7468 u52 52) u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z729,Z4603,Z729,Z729⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5542,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2322 109),(R Z6812 u52 52),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3458,Z7689,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1122 88),(R Z5140 u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1864,Z5720,Z1864,Z1864⟩,⟨(R u113 Z2552 113),Z7177,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z291,Z4172,Z291,Z291⟩,⟨Z1349,(R Z5273 u120 120),Z1349,Z1349⟩,⟨(R Z2053 u8 8),Z5986,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u127 Z2831 127),Z7358,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z557,(R Z4438 u103 103),Z557,Z557⟩,⟨(R u29 Z1470 29),Z5429,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2233,(R Z6546 u52 52),Z2233,Z2233⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7495 u52 52),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z784 12),Z4651,(R u12 Z784 12),(R u12 Z784 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5577 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2357 109),Z6859,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3531,Z7743,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R Z5166 u103 103),Z1167,Z1167⟩,⟨Z1936,(R Z5748 u120 120),Z1936,Z1936⟩,⟨(R u113 Z2604 113),Z7211,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4222 u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1384,(R Z5308 u120 120),Z1384,Z1384⟩,⟨Z2144,Z6154,Z2144,Z2144⟩,⟨(R u60 Z2958 60),(R Z7406 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u12 Z576 12),Z4516,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u93 Z1496 93),Z5464,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2254 60),Z6682,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3320,Z7528,Z3320,Z3320⟩⟩,⟨⟨Z907,Z4704,Z907,Z907⟩,⟨Z1760,Z5610,Z1760,Z1760⟩,⟨(R u109 Z2409 109),(R Z6938 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3570,Z7799,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R Z5204 u84 84) u120 120),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1963,(R Z5784 u120 120),Z1963,Z1963⟩,⟨(R u113 Z2708 113),Z7285,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4295 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,(R Z5352 u84 84),Z1404,Z1404⟩,⟨Z2175,Z6278,Z2175,Z2175⟩,⟨(R Z2998 u124 124),(R Z7445 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4555,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z5501,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2297 45),(R Z6773 u52 52),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3380,Z7550,Z3380,Z3380⟩⟩,⟨⟨Z962,(R Z5075 u84 84),Z962,Z962⟩,⟨Z1818,Z5653,Z1818,Z1818⟩,⟨(R (R Z2487 u80 80) u128 128),Z6984,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z985 u84 84),(R Z5083 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1825,Z5661,Z1825,Z1825⟩,⟨(R u49 Z2497 49),(R Z7010 u52 52),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3874,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1278,(R Z5218 u120 120),Z1278,Z1278⟩,⟨Z1972,(R Z5803 u120 120),Z1972,Z1972⟩,⟨(R u113 Z2726 113),(R Z7299 u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z472 12),Z4326,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1412,(R Z5367 u84 84),Z1412,Z1412⟩,⟨Z2180,(R Z6309 u80 80),Z2180,Z2180⟩,⟨(R u127 Z3037 127),(R Z7451 u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z693,Z4567,Z693,Z693⟩,⟨(R u93 Z1535 93),Z5519,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2306 45),(R Z6786 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3432,Z7559,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3682,Z35,Z35⟩,⟨Z1091,Z5117,Z1091,Z1091⟩,⟨Z1852,Z5700,Z1852,Z1852⟩,⟨(R u113 Z2521 113),Z7088,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4152,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1333,Z5259,Z1333,Z1333⟩,⟨Z2031,(R Z5853 u120 120),Z2031,Z2031⟩,⟨(R Z2782 u120 120),Z7327,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u12 Z516 12),Z4364,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u12 Z1430 12),(R Z5401 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2213,Z6382,Z2213,Z2213⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7476 u52 52) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z748,Z4614,Z748,Z748⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5554,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2330 45),Z6832,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3465,Z7707,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,Z5146,Z1131,Z1131⟩,⟨Z1870,(R (R Z5728 u103 103) u120 120),Z1870,Z1870⟩,⟨(R u113 Z2557 113),(R Z7192 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z314,Z4183,Z314,Z314⟩,⟨Z1356,(R Z5286 u103 103),Z1356,Z1356⟩,⟨(R u72 Z2074 72),(R Z6042 u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u64 Z2854 64),Z7378,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z563 u76 76),Z4463,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1477 29),Z5441,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2240,Z6586,Z2240,Z2240⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7515,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨(R u12 Z796 12),Z4667,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨Z1723,(R Z5594 u120 120),Z1723,Z1723⟩,⟨(R u109 Z2362 109),(R Z6871 u52 52),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3539,(R Z7756 u52 52),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1175 88),(R Z5174 u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1946,(R Z5762 u103 103),Z1946,Z1946⟩,⟨(R u113 Z2615 113),Z7241,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4235,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1390,(R Z5325 u84 84),Z1390,Z1390⟩,⟨Z2157,(R Z6210 u52 52),Z2157,Z2157⟩,⟨Z2978,(R (R Z7417 u52 52) u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z581 12),Z4527,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1503 29),Z5476,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6748,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3337,Z7534,Z3337,Z3337⟩⟩,⟨⟨(R Z931 u84 84),Z5058,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1770,(R Z5621 u120 120),Z1770,Z1770⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6946,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3578,(R Z7818 u52 52),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z5096,Z992,Z992⟩,⟨Z1833,(R Z5668 u120 120),Z1833,Z1833⟩,⟨(R u113 Z2508 113),Z7029,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),Z5230,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1976,(R Z5818 u103 103),Z1976,Z1976⟩,⟨Z2749,(R Z7305 u80 80),Z2749,Z2749⟩⟩,⟨⟨Z492,Z4336,Z492,Z492⟩,⟨(R u12 Z1416 12),(R Z5373 u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2185,(R Z6321 u80 80),Z2185,Z2185⟩,⟨(R u127 Z3044 127),(R Z7457 u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z714,Z4584,Z714,Z714⟩,⟨(R u29 Z1555 29),(R Z5528 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2313 109),(R Z6791 u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3437,Z7584,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,Z5127,Z1114,Z1114⟩,⟨Z1856,Z5710,Z1856,Z1856⟩,⟨(R u49 Z2529 49),Z7093,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z282,(R Z4159 u103 103),Z282,Z282⟩,⟨Z1342,Z5263,Z1342,Z1342⟩,⟨Z2036,Z5927,Z2036,Z2036⟩,⟨(R Z2786 u120 120),Z7346,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u12 Z522 12),Z4403,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5410 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2219,Z6430,Z2219,Z2219⟩,⟨Z3202,(R Z7481 u80 80),Z3202,Z3202⟩⟩,⟨⟨(R Z773 u80 80),(R Z4624 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1637 88),(R (R Z5562 u103 103) u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2334 45),Z6836,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3498,(R Z7718 u52 52),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1135 88),Z5152,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1906 109),(R Z5734 u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2587 49),(R Z7197 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z322 u8 8),Z4210,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1360,Z5293,Z1360,Z1360⟩,⟨(R u109 Z2110 109),Z6106,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2901 49),(R Z7398 u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u12 Z568 12),Z4495,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1486 93),Z5452,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2245 60),Z6634,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 Z3279 64),Z7520,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4687,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,Z5601,Z1749,Z1749⟩,⟨Z2382,Z6898,Z2382,Z2382⟩,⟨Z3560,(R Z7770 u52 52),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3826,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1180 88),Z5185,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1950,Z5769,Z1950,Z1950⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7245,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z4240 u120 120),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1394,(R Z5335 u84 84),Z1394,Z1394⟩,⟨Z2161,Z6242,Z2161,Z2161⟩,⟨Z2991,(R Z7435 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u12 Z585 12),Z4536,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1507 29),(R (R Z5484 u103 103) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2273,Z6757,Z2273,Z2273⟩,⟨Z3352,(R Z7540 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z936,Z5063,Z936,Z936⟩,⟨Z1791,Z5633,Z1791,Z1791⟩,⟨Z2457,Z6951,Z2457,Z2457⟩,⟨Z3593,(R Z7834 u52 52),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z5103,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1843 u52 52),Z5678,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2512 113),(R (R Z7076 u52 52) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4130,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1315,Z5237,Z1315,Z1315⟩,⟨Z1996,(R (R Z5828 u103 103) u120 120),Z1996,Z1996⟩,⟨Z2768,Z7311,Z2768,Z2768⟩⟩,⟨⟨Z505,Z4350,Z505,Z505⟩,⟨(R u12 Z1421 12),(R (R Z5378 u84 84) u120 120),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2189,(R Z6334 u80 80),Z2189,Z2189⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7463 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4595,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),Z5537,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2318 109),Z6801,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3454,(R Z7618 u52 52),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3696,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1119 u24 24),Z5136,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1861,Z5715,Z1861,Z1861⟩,⟨(R u113 Z2549 113),Z7165,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z287 72),Z4167,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1346,(R Z5269 u103 103),Z1346,Z1346⟩,⟨Z2044,(R Z5970 u80 80),Z2044,Z2044⟩,⟨Z2806,Z7350,Z2806,Z2806⟩⟩,⟨⟨Z551,Z4427,Z551,Z551⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5423 u103 103),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2225,(R Z6510 u52 52),Z2225,Z2225⟩,⟨(R (R Z3208 u125 125) u128 128),Z7492,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z780,(R (R Z4635 u103 103) u120 120),Z780,Z780⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5572,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2338 45),(R Z6850 u52 52),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3506,(R Z7735 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1146,Z5160,Z1146,Z1146⟩,⟨Z1925,Z5741,Z1925,Z1925⟩,⟨(R u49 Z2591 49),Z7206,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z329 72),Z4215,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1381,(R Z5299 u120 120),Z1381,Z1381⟩,⟨(R u109 Z2122 109),Z6138,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2942 u125 125),(R Z7403 u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u12 Z572 12),Z4507,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u93 Z1491 93),Z5459,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2250 60),Z6674,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 Z3284 64),(R Z7525 u52 52),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z894,(R Z4696 u120 120),Z894,Z894⟩,⟨Z1755,Z5606,Z1755,Z1755⟩,⟨(R u45 Z2393 45),(R Z6932 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3566,Z7788,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1193,(R Z5199 u84 84),Z1193,Z1193⟩,⟨Z1957,Z5777,Z1957,Z1957⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7272 u52 52),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4270 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,(R Z5345 u84 84),Z1401,Z1401⟩,⟨Z2166,Z6267,Z2166,Z2166⟩,⟨(R Z2995 u124 124),(R Z7439 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4546,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),Z5494,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z6768,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3373,Z7544,Z3373,Z3373⟩⟩,⟨⟨Z957,Z5068,Z957,Z957⟩,⟨(R Z1814 u103 103),(R Z5643 u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6955,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),Z5110,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R Z5689 u120 120),Z1848,Z1848⟩,⟨(R u113 Z2516 113),Z7084,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z256,Z4147,Z256,Z256⟩,⟨Z1327,Z5248,Z1327,Z1327⟩,⟨Z2001,(R Z5839 u120 120),Z2001,Z2001⟩,⟨Z2778,Z7315,Z2778,Z2778⟩⟩,⟨⟨(R Z509 u76 76),(R Z4355 u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1425 12),(R Z5388 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2209,Z6350,Z2209,Z2209⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7470 u80 80),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z731,Z4604,Z731,Z731⟩,⟨(R u93 Z1590 93),Z5546,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2324 109),Z6813,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3460,Z7692,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1124 88),Z5141,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1865,(R Z5721 u120 120),Z1865,Z1865⟩,⟨(R u113 Z2553 113),Z7180,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z292,(R Z4174 u120 120),Z292,Z292⟩,⟨Z1352,Z5275,Z1352,Z1352⟩,⟨(R Z2055 u8 8),Z5998,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7366,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z559 u76 76),Z4451,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1472 29),Z5432,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2235,Z6550,Z2235,Z2235⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7496,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z787,Z4655,Z787,Z787⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5579,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2358 109),(R Z6863 u52 52),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3533,Z7744,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3760,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1170 u24 24),(R Z5167 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,(R Z5753 u103 103),Z1937,Z1937⟩,⟨(R u113 Z2605 113),Z7216,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4223 u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1385,(R Z5316 u84 84),Z1385,Z1385⟩,⟨Z2150,Z6170,Z2150,Z2150⟩,⟨(R u60 Z2959 60),(R Z7407 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u12 Z577 12),Z4519,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5467,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u12 Z2255 12),Z6683,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3325,Z7529,Z3325,Z3325⟩⟩,⟨⟨Z908,(R Z4714 u120 120),Z908,Z908⟩,⟨Z1761,Z5611,Z1761,Z1761⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6940 u52 52) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3572,(R Z7803 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3861,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z5206 u84 84),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1966,(R Z5791 u103 103),Z1966,Z1966⟩,⟨(R u113 Z2713 113),(R Z7293 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4296 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,(R Z5363 u84 84),Z1406,Z1406⟩,⟨Z2176,(R Z6294 u80 80),Z2176,Z2176⟩,⟨Z2999,(R Z7446 u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4556,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5504 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2298 45),Z6775,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3382,(R Z7552 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z979,(R Z5077 u84 84),Z979,Z979⟩,⟨Z1819,(R Z5655 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2490 49),(R Z6986 u52 52),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z986 u84 84),(R (R Z5084 u84 84) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1827,Z5663,Z1827,Z1827⟩,⟨(R u49 Z2505 49),Z7011,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3875,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1281 93),Z5220,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1973,(R Z5807 u120 120),Z1973,Z1973⟩,⟨(R Z2731 u125 125),(R Z7300 u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u12 Z475 12),Z4327,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1413,(R Z5368 u84 84),Z1413,Z1413⟩,⟨Z2182,(R Z6313 u80 80),Z2182,Z2182⟩,⟨(R u127 Z3038 127),(R Z7454 u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z694,Z4571,Z694,Z694⟩,⟨(R u93 Z1536 93),Z5521,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2307 45),(R (R Z6787 u52 52) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3433,Z7580,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R Z5119 u103 103),Z1095,Z1095⟩,⟨Z1853,(R Z5703 u120 120),Z1853,Z1853⟩,⟨Z2522,(R Z7089 u52 52),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z275 72),Z4155,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1335,(R Z5260 u103 103),Z1335,Z1335⟩,⟨Z2032,Z5855,Z2032,Z2032⟩,⟨(R Z2783 u120 120),Z7329,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u12 Z518 12),Z4370,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5404 u84 84) u120 120),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2214,Z6406,Z2214,Z2214⟩,⟨Z3158,(R (R Z7477 u52 52) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z750,Z4615,Z750,Z750⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5555 u120 120),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2331 45),(R Z6833 u52 52),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3467,Z7708,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1132 88),Z5148,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1871,(R Z5730 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2558 113),(R Z7194 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z316,Z4184,Z316,Z316⟩,⟨Z1357,(R Z5287 u103 103),Z1357,Z1357⟩,⟨Z2083,Z6058,Z2083,Z2083⟩,⟨(R (R Z2863 u24 24) u52 52),Z7381,(R (R Z2863 u24 24) u52 52),(R (R Z2863 u24 24) u52 52)⟩⟩,⟨⟨Z564,Z4471,Z564,Z564⟩,⟨(R u29 Z1483 29),Z5444,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2241,(R Z6606 u52 52),Z2241,Z2241⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7516 u52 52),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4675,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1734,Z5598,Z1734,Z1734⟩,⟨(R u109 Z2363 109),Z6875,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3540,Z7760,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1177 88),Z5178,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1947,(R Z5763 u103 103),Z1947,Z1947⟩,⟨(R u113 Z2616 113),(R Z7242 u52 52),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4236,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1391,(R Z5329 u84 84),Z1391,Z1391⟩,⟨Z2158,Z6214,Z2158,Z2158⟩,⟨Z2979,(R Z7419 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z582 12),Z4531,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R u29 Z1504 29),(R Z5477 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6749 u80 80),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3339,Z7535,Z3339,Z3339⟩⟩,⟨⟨(R Z932 u84 84),Z5059,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1787,Z5623,Z1787,Z1787⟩,⟨Z2435,Z6948,Z2435,Z2435⟩,⟨Z3579,(R Z7820 u52 52),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z997,Z5097,Z997,Z997⟩,⟨Z1836,Z5670,Z1836,Z1836⟩,⟨(R u113 Z2509 113),Z7039,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,(R Z5231 u120 120),Z1304,Z1304⟩,⟨Z1983,(R (R Z5819 u103 103) u120 120),Z1983,Z1983⟩,⟨Z2750,Z7307,Z2750,Z2750⟩⟩,⟨⟨Z502,(R Z4338 u103 103),Z502,Z502⟩,⟨(R u60 Z1417 60),(R (R Z5374 u84 84) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2186,(R Z6323 u80 80),Z2186,Z2186⟩,⟨(R Z3049 u124 124),(R Z7459 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4590 u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1556 29),Z5530,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2314 109),Z6795,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3439,Z7608,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1116 u24 24),Z5128,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1858,Z5711,Z1858,Z1858⟩,⟨(R u49 Z2530 49),(R Z7146 u52 52),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4160 u103 103),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1343,(R Z5264 u120 120),Z1343,Z1343⟩,⟨Z2038,Z5958,Z2038,Z2038⟩,⟨Z2787,(R Z7347 u52 52),Z2787,Z2787⟩⟩,⟨⟨Z528,Z4404,Z528,Z528⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5413 u84 84) u120 120),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2222,Z6498,Z2222,Z2222⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7484 u80 80),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4627 u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u88 Z1643 88),Z5567,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2335 45),Z6841,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3500,(R Z7719 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z87,Z3735,Z87,Z87⟩,⟨(R u88 Z1136 88),(R Z5153 u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1917 109),Z5736,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2588 49),(R Z7200 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u8 8),Z4211,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1365,(R Z5294 u120 120),Z1365,Z1365⟩,⟨(R u109 Z2115 109),(R Z6110 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),(R Z7400 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z569 12),Z4496,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1487 93),Z5454,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u12 Z2246 12),(R Z6654 u52 52),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7522,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4693 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1751,Z5602,Z1751,Z1751⟩,⟨(R u45 Z2383 45),(R Z6902 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3561,(R Z7776 u52 52),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1181 88),(R Z5188 u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1953,(R Z5770 u120 120),Z1953,Z1953⟩,⟨(R (R Z2677 u84 84) u120 120),Z7253,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z406,Z4246,Z406,Z406⟩,⟨Z1395,(R (R Z5336 u84 84) u120 120),Z1395,Z1395⟩,⟨Z2162,Z6250,Z2162,Z2162⟩,⟨Z2992,(R Z7436 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z588 12),(R Z4538 u120 120),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u29 Z1508 29),(R Z5486 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2279,Z6759,Z2279,Z2279⟩,⟨Z3357,Z7541,Z3357,Z3357⟩⟩,⟨⟨Z941,Z5064,Z941,Z941⟩,⟨Z1800,(R Z5634 u120 120),Z1800,Z1800⟩,⟨Z2466,Z6952,Z2466,Z2466⟩,⟨Z3594,(R Z7835 u52 52),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1056 29),Z5104,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1844 u52 52),(R Z5682 u103 103),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2513 113),(R Z7078 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z4131,Z244,Z244⟩,⟨Z1316,Z5242,Z1316,Z1316⟩,⟨Z1998,(R Z5830 u103 103),Z1998,Z1998⟩,⟨Z2769,Z7312,Z2769,Z2769⟩⟩,⟨⟨(R Z506 u76 76),Z4351,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u60 Z1422 60),(R Z5380 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2197,(R Z6341 u80 80),Z2197,Z2197⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7464 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z722,Z4596,Z722,Z722⟩,⟨(R u93 Z1580 93),(R Z5538 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2319 109),Z6802,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3455,(R Z7620 u52 52),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1120,Z5138,Z1120,Z1120⟩,⟨Z1862,(R Z5717 u103 103),Z1862,Z1862⟩,⟨(R u113 Z2550 113),(R Z7173 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z288 72),Z4170,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1347,Z5270,Z1347,Z1347⟩,⟨Z2047,Z5974,Z2047,Z2047⟩,⟨Z2810,Z7351,Z2810,Z2810⟩⟩,⟨⟨Z555,Z4431,Z555,Z555⟩,⟨(R u29 Z1468 29),Z5426,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2231,Z6514,Z2231,Z2231⟩,⟨(R Z3209 u125 125),Z7493,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z781,(R (R Z4636 u103 103) u120 120),Z781,Z781⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5573 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2339 45),Z6852,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3527,Z7741,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R Z5161 u120 120),Z1148,Z1148⟩,⟨Z1928,(R Z5743 u120 120),Z1928,Z1928⟩,⟨(R u113 Z2602 113),Z7207,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4216,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1382,(R Z5303 u120 120),Z1382,Z1382⟩,⟨Z2133,(R Z6146 u52 52),Z2133,Z2133⟩,⟨Z2946,(R Z7404 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z573 12),Z4513,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1493 93),(R Z5460 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u12 Z2251 12),Z6678,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3317,Z7526,Z3317,Z3317⟩⟩,⟨⟨Z904,Z4702,Z904,Z904⟩,⟨Z1756,Z5608,Z1756,Z1756⟩,⟨(R u45 Z2395 45),(R Z6935 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3568,Z7789,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,(R (R Z5200 u84 84) u103 103),Z1200,Z1200⟩,⟨Z1960,(R Z5779 u120 120),Z1960,Z1960⟩,⟨Z2681,Z7275,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z440 65),(R Z4280 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1402,(R Z5347 u84 84),Z1402,Z1402⟩,⟨Z2170,(R Z6270 u52 52),Z2170,Z2170⟩,⟨(R Z2996 u124 124),(R Z7440 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4547,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5495 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6771,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3375,(R Z7546 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z959,(R Z5069 u120 120),Z959,Z959⟩,⟨Z1815,Z5645,Z1815,Z1815⟩,⟨(R (R Z2485 u80 80) u128 128),Z6957,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3677,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),(R Z5111 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1849,Z5693,Z1849,Z1849⟩,⟨(R u113 Z2517 113),Z7085,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z264,Z4148,Z264,Z264⟩,⟨Z1328,Z5253,Z1328,Z1328⟩,⟨Z2002,(R Z5843 u120 120),Z2002,Z2002⟩,⟨Z2779,Z7316,Z2779,Z2779⟩⟩,⟨⟨(R Z511 u76 76),(R Z4356 u120 120),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u12 Z1427 12),(R (R Z5392 u84 84) u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2210,Z6358,Z2210,Z2210⟩,⟨(R u60 Z3068 60),(R Z7472 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z745,(R Z4606 u120 120),Z745,Z745⟩,⟨(R u93 Z1591 93),(R Z5547 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2326 109),Z6814,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,Z7693,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1125 88),Z5142,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1866,Z5723,Z1866,Z1866⟩,⟨(R u113 Z2554 113),Z7181,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z293,(R Z4175 u120 120),Z293,Z293⟩,⟨Z1353,Z5280,Z1353,Z1353⟩,⟨Z2067,(R Z6006 u52 52),Z2067,Z2067⟩,⟨(R u64 Z2842 64),Z7370,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z560 u76 76),Z4452,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1473 29),Z5434,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2236,Z6558,Z2236,Z2236⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7512,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z789 12),Z4656,(R u12 Z789 12),(R u12 Z789 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5582 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2359 109),Z6865,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3534,(R Z7748 u52 52),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1171 u24 24),(R (R Z5168 u103 103) u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,Z5756,Z1940,Z1940⟩,⟨(R u113 Z2612 113),Z7220,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z4224 u103 103),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1386,(R Z5318 u84 84),Z1386,Z1386⟩,⟨Z2151,(R Z6174 u80 80),Z2151,Z2151⟩,⟨(R u60 Z2961 60),(R Z7409 u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u12 Z578 12),Z4520,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨Z1500,Z5468,Z1500,Z1500⟩,⟨(R u60 Z2256 60),(R Z6725 u52 52),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3327,Z7531,Z3327,Z3327⟩⟩,⟨⟨Z926,(R Z4715 u120 120),Z926,Z926⟩,⟨Z1762,(R Z5613 u120 120),Z1762,Z1762⟩,⟨(R u109 Z2412 109),(R Z6941 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3574,(R Z7804 u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3866,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z5211,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1967,(R (R Z5792 u103 103) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z7294 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,(R (R Z4298 u84 84) u120 120),Z455,Z455⟩,⟨Z1407,(R Z5364 u84 84),Z1407,Z1407⟩,⟨Z2177,(R Z6298 u80 80),Z2177,Z2177⟩,⟨(R u60 Z3002 60),(R (R Z7447 u52 52) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z671,(R Z4559 u103 103),Z671,Z671⟩,⟨(R u93 Z1532 93),Z5511,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2299 45),(R Z6779 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3384,(R Z7553 u52 52),Z3384,Z3384⟩⟩,⟨⟨Z980,(R Z5079 u84 84),Z980,Z980⟩,⟨Z1820,Z5657,Z1820,Z1820⟩,⟨(R u49 Z2492 49),Z6987,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z988,(R Z5086 u84 84),Z988,Z988⟩,⟨Z1829,(R Z5664 u103 103),Z1829,Z1829⟩,⟨(R u113 Z2506 113),Z7017,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3876,Z194,Z194⟩,⟨(R u93 Z1286 93),Z5224,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1974,Z5809,Z1974,Z1974⟩,⟨Z2734,(R (R Z7301 u52 52) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z478,Z4332,Z478,Z478⟩,⟨Z1414,(R (R Z5369 u84 84) u120 120),Z1414,Z1414⟩,⟨Z2183,(R Z6314 u80 80),Z2183,Z2183⟩,⟨(R u127 Z3042 127),(R (R Z7455 u52 52) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z695,(R Z4576 u120 120),Z695,Z695⟩,⟨Z1553,Z5522,Z1553,Z1553⟩,⟨(R u45 Z2309 45),(R Z6788 u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3434,(R Z7582 u52 52),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,Z5122,Z1101,Z1101⟩,⟨Z1854,Z5708,Z1854,Z1854⟩,⟨(R u49 Z2527 49),Z7091,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z276 72),Z4156,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1337,Z5261,Z1337,Z1337⟩,⟨Z2033,(R Z5858 u120 120),Z2033,Z2033⟩,⟨(R Z2784 u120 120),Z7343,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u12 Z519 12),Z4384,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5406 u84 84),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2215,Z6410,Z2215,Z2215⟩,⟨(R u64 Z3169 64),(R Z7479 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4616,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,Z5557,Z1606,Z1606⟩,⟨(R u45 Z2332 45),Z6834,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3489,Z7713,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1133 88),(R Z5149 u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u45 Z1873 45),Z5732,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2574,(R Z7195 u80 80),Z2574,Z2574⟩⟩,⟨⟨Z317,Z4194,Z317,Z317⟩,⟨Z1358,(R (R Z5288 u103 103) u120 120),Z1358,Z1358⟩,⟨(R u45 Z2084 45),(R Z6078 u52 52),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,(R Z7384 u52 52),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z566 12),Z4487,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u93 Z1484 93),Z5449,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2242,Z6610,Z2242,Z2242⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7517,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4679 u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,Z5599,Z1735,Z1735⟩,⟨(R u109 Z2364 109),Z6876,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3542,Z7761,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1178 88),(R Z5179 u120 120),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1948,(R (R Z5764 u103 103) u120 120),Z1948,Z1948⟩,⟨(R u113 Z2617 113),Z7243,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4238 u120 120),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1392,(R Z5330 u84 84),Z1392,Z1392⟩,⟨Z2159,(R Z6234 u80 80),Z2159,Z2159⟩,⟨Z2989,(R Z7421 u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z583 12),Z4534,(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R u29 Z1505 29),Z5479,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2269,Z6753,Z2269,Z2269⟩,⟨Z3341,Z7536,Z3341,Z3341⟩⟩,⟨⟨(R Z933 u84 84),Z5061,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1788,(R Z5627 u103 103),Z1788,Z1788⟩,⟨Z2453,Z6949,Z2453,Z2453⟩,⟨Z3589,Z7824,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3652,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1003,(R Z5098 u120 120),Z1003,Z1003⟩,⟨(R Z1839 u52 52),Z5675,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2510 113),Z7054,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4123,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z5233,Z1307,Z1307⟩,⟨Z1984,(R Z5823 u103 103),Z1984,Z1984⟩,⟨Z2754,Z7309,Z2754,Z2754⟩⟩,⟨⟨Z503,Z4344,Z503,Z503⟩,⟨(R u12 Z1419 12),(R Z5376 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2187,(R (R Z6326 u52 52) u80 80),Z2187,Z2187⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7461 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4591 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1564 29),Z5532,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2315 109),Z6798,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3451,(R Z7612 u52 52),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1117 u24 24),Z5133,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1859,Z5712,Z1859,Z1859⟩,⟨(R u49 Z2531 49),Z7148,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z285 72),Z4163,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1344,Z5266,Z1344,Z1344⟩,⟨Z2041,Z5962,Z2041,Z2041⟩,⟨Z2797,Z7348,Z2797,Z2797⟩⟩,⟨⟨Z531,(R Z4407 u120 120),Z531,Z531⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5419,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2223,Z6502,Z2223,Z2223⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7486 u80 80),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z776,(R Z4631 u103 103),Z776,Z776⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5568 u120 120),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2336 45),(R Z6842 u52 52),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3501,Z7725,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨(R u88 Z1137 88),Z5155,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1920 u103 103),Z5738,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2589 49),Z7202,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z325 u8 8),Z4212,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1368,Z5296,Z1368,Z1368⟩,⟨(R u109 Z2116 109),Z6126,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2928 113),(R Z7401 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z570 12),(R Z4498 u120 120),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u93 Z1489 93),Z5455,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 Z2248 60),(R Z6658 u52 52),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7523,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4694 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1752,Z5603,Z1752,Z1752⟩,⟨(R u45 Z2384 45),Z6906,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3563,Z7777,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1184 88),(R Z5197 u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1954,Z5772,Z1954,Z1954⟩,⟨(R (R Z2678 u84 84) u124 124),Z7261,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4247,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1396,(R Z5338 u84 84),Z1396,Z1396⟩,⟨Z2164,Z6258,Z2164,Z2164⟩,⟨(R Z2993 u124 124),(R Z7437 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u12 Z591 12),(R Z4539 u120 120),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u29 Z1509 29),Z5489,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2289 u124 124),Z6760,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3359,Z7542,Z3359,Z3359⟩⟩,⟨⟨Z942,(R Z5065 u103 103),Z942,Z942⟩,⟨(R Z1812 u103 103),Z5638,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2472,(R Z6953 u52 52),Z2472,Z2472⟩,⟨Z3595,Z7844,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3672,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1057 29),(R Z5107 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1846,(R (R Z5683 u103 103) u120 120),Z1846,Z1846⟩,⟨(R u113 Z2514 113),(R Z7080 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z4139,Z247,Z247⟩,⟨Z1318,(R Z5243 u120 120),Z1318,Z1318⟩,⟨Z1999,(R (R Z5833 u103 103) u120 120),Z1999,Z1999⟩,⟨Z2770,Z7313,Z2770,Z2770⟩⟩,⟨⟨(R Z507 u76 76),Z4352,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5385 u84 84),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2198,(R Z6342 u80 80),Z2198,Z2198⟩,⟨(R u60 Z3062 60),(R Z7466 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z724,Z4599,Z724,Z724⟩,⟨(R u93 Z1582 93),Z5540,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2321 109),Z6810,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3456,Z7625,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1121 u24 24),Z5139,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1863,Z5719,Z1863,Z1863⟩,⟨(R u113 Z2551 113),Z7174,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4171,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1348,Z5272,Z1348,Z1348⟩,⟨(R Z2052 u8 8),Z5978,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u127 Z2828 127),Z7357,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z556,Z4434,Z556,Z556⟩,⟨(R u29 Z1469 29),(R Z5427 u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2232,Z6518,Z2232,Z2232⟩,⟨(R u127 Z3255 127),Z7494,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u12 Z783 12),(R Z4643 u103 103),(R u12 Z783 12),(R u12 Z783 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5575,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2356 109),(R Z6857 u52 52),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3528,(R Z7742 u52 52),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1160,Z5163,Z1160,Z1160⟩,⟨Z1931,Z5745,Z1931,Z1931⟩,⟨(R u113 Z2603 113),(R Z7209 u52 52),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4219,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1383,Z5305,Z1383,Z1383⟩,⟨Z2136,Z6150,Z2136,Z2136⟩,⟨(R u60 Z2950 60),(R (R Z7405 u52 52) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u12 Z574 12),Z4515,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1494 93),Z5462,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6681,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3319,Z7527,Z3319,Z3319⟩⟩,⟨⟨Z906,Z4703,Z906,Z906⟩,⟨Z1759,(R Z5609 u103 103),Z1759,Z1759⟩,⟨(R u45 Z2397 45),(R Z6936 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3569,(R Z7797 u52 52),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z139,Z3856,Z139,Z139⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z5203 u84 84),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1962,Z5781,Z1962,Z1962⟩,⟨(R u49 Z2682 49),(R Z7279 u52 52),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4294 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1403,(R Z5350 u84 84),Z1403,Z1403⟩,⟨Z2174,Z6274,Z2174,Z2174⟩,⟨Z2997,(R Z7442 u80 80),Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4548,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5499 u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6772,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3378,Z7548,Z3378,Z3378⟩⟩,⟨⟨Z960,Z5071,Z960,Z960⟩,⟨(R Z1817 u103 103),(R Z5648 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6982,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3679,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),Z5113,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,(R Z5694 u120 120),Z1850,Z1850⟩,⟨(R u113 Z2518 113),Z7086,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z267,Z4150,Z267,Z267⟩,⟨Z1329,(R Z5254 u120 120),Z1329,Z1329⟩,⟨Z2003,Z5845,Z2003,Z2003⟩,⟨Z2780,Z7325,Z2780,Z2780⟩⟩,⟨⟨Z512,Z4362,Z512,Z512⟩,⟨(R u60 Z1428 60),(R (R Z5395 u84 84) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2211,Z6370,Z2211,Z2211⟩,⟨(R u64 (R u60 Z3071 60) 64),(R (R Z7474 u52 52) u80 80),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z746,(R Z4607 u120 120),Z746,Z746⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5549,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6829,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3463,Z7697,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,Z5143,Z1127,Z1127⟩,⟨Z1867,(R Z5726 u103 103),Z1867,Z1867⟩,⟨(R u113 Z2555 113),(R Z7189 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z298,(R Z4176 u120 120),Z298,Z298⟩,⟨Z1354,(R Z5281 u120 120),Z1354,Z1354⟩,⟨(R u72 Z2069 72),Z6010,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2843,Z7373,Z2843,Z2843⟩⟩,⟨⟨(R Z561 u76 76),(R Z4454 u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1474 29),Z5438,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2238,(R Z6578 u52 52),Z2238,Z2238⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7513,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u12 Z790 12),(R Z4659 u120 120),(R u12 Z790 12),(R u12 Z790 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5587,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2360 109),(R Z6869 u52 52),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3536,Z7749,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1172 u24 24),(R Z5170 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,(R Z5757 u120 120),Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z7238,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4227,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1388,(R Z5322 u84 84),Z1388,Z1388⟩,⟨Z2152,(R Z6175 u80 80),Z2152,Z2152⟩,⟨(R u60 Z2962 60),(R Z7412 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4523 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1501 29),(R Z5469 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u12 Z2257 12),Z6727,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3333,Z7532,Z3333,Z3333⟩⟩,⟨⟨Z927,(R Z4716 u120 120),Z927,Z927⟩,⟨Z1763,Z5615,Z1763,Z1763⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6942 u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3575,Z7809,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3868,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1254,Z5213,Z1254,Z1254⟩,⟨Z1969,(R Z5794 u103 103),Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R Z7296 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,(R Z4306 u84 84),Z459,Z459⟩,⟨Z1408,(R (R Z5365 u84 84) u103 103),Z1408,Z1408⟩,⟨Z2178,(R Z6306 u80 80),Z2178,Z2178⟩,⟨(R u60 Z3009 60),(R Z7448 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z682,(R Z4560 u103 103),Z682,Z682⟩,⟨(R u93 Z1533 93),Z5516,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2300 45),(R Z6780 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3385,(R Z7554 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z983 u84 84),(R Z5081 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1822,Z5658,Z1822,Z1822⟩,⟨(R u49 Z2493 49),Z6988,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27451 ok27451)
