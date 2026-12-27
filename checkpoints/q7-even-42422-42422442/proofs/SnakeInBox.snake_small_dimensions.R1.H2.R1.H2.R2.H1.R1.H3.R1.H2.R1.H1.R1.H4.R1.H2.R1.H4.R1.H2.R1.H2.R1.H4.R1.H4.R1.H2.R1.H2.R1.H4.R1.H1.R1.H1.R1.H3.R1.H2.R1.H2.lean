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
private def s19267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135017065582231619) (lf 57349) (lf 57349)) (node (lf 134152768102564) (lf 7084360466799689891884) (lf 134152768102564) (lf 134152768102564)) (lf 8389369933) (lf 1157564759124345056)) (node (node (lf 756683911430455428) (lf 9297969740255699828752) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 21475369020) (lf 107761266884616) (lf 21475369020) (lf 21475369020)) (lf 16443613413) (lf 3473729)) (node (node (lf 14295670933) (lf 123156980039726) (lf 14295670933) (lf 14295670933)) (node (lf 42336231399437) (lf 7969822193439333613606) (lf 42336231399437) (lf 42336231399437)) (lf 9298240007368015970476) (lf 3408255)) (node (node (lf 127004935774343) (lf 138554572243056) (lf 127004935774343) (lf 127004935774343)) (lf 9002984002601856041108) (lf 1103514964915290292) (lf 16913031292))) (node (node (node (lf 1204363) (lf 1080980471888609364) (lf 1204363) (lf 1204363)) (node (lf 12416639127) (lf 7822284277342989189172) (lf 12416639127) (lf 12416639127)) (lf 8523603999) (lf 3547567)) (node (node (lf 13758472331) (lf 92369580261406) (lf 13758472331) (lf 13758472331)) (node (lf 97926681079912863791333380) (lf 90169349013516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040911015) (lf 3424599)) (node (node (lf 963870386419851398) (lf 112162400469046) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1827015) (lf 118760544075846) (lf 1827015) (lf 1827015)) (lf 17114734831) (lf 10940039198)) (node (node (lf 57728185999369) (lf 7895990176750040891422) (lf 57728185999369) (lf 57728185999369)) (lf 118211661586583) (lf 140204310192311) (lf 864783498371137576))) (node (node (node (lf 13221601413) (lf 1144052854756982908) (lf 13221601413) (lf 13221601413)) (node (lf 101717107974313) (lf 9298077853035035983936) (lf 101717107974313) (lf 101717107974313)) (lf 193520556802136) (lf 3277079)) (node (node (lf 9731956875) (lf 98967321215016) (lf 9731956875) (lf 9731956875)) (node (lf 15503777927) (lf 127552879132686) (lf 15503777927) (lf 15503777927)) (lf 1080992019110461608) (lf 3228003)) (node (node (lf 1843359) (lf 139650862661696) (lf 1843359) (lf 1843359)) (node (lf 1974497) (lf 1153040264211398712) (lf 1974497) (lf 1974497)) (lf 16175177961) (lf 12214362166)) (node (node (lf 11068532865973856059428) (lf 9298077834343338311710) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 66526426865737) (lf 13872496543863466164280) (lf 1135014320024813612))) (node (node (node (lf 11208302727) (lf 138548129792016) (lf 11208302727) (lf 11208302727)) (node (lf 8389107765) (lf 9298239994716249522262) (lf 8389107765) (lf 8389107765)) (lf 1892515) (lf 3457325)) (node (node (lf 1187977) (lf 109962706092076) (lf 1187977) (lf 1187977)) (node (lf 15638012103) (lf 135249997512726) (lf 15638012103) (lf 15638012103)) (lf 132507057873069) (lf 3252619)) (node (node (lf 88255274378863047984037892) (lf 117661971955796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8929188018558074372242) (lf 1153055659521900632) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 66528305913909) (lf 14362632278)) (node (node (lf 11745419407) (lf 8855220874082240544808) (lf 11745419407) (lf 11745419407)) (lf 1007711) (lf 2089087) (lf 900827140743299136)))) (node (node (node (node (lf 548871) (lf 954875276826345539) (lf 548871) (lf 548871)) (node (lf 1499191) (lf 8855446056262632734764) (lf 1499191) (lf 1499191)) (lf 14832804045) (lf 1157563658807279808)) (node (node (lf 900812294115631238) (lf 7527136352371890192400) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 2105537) (lf 17180983304) (lf 2105537) (lf 2105537)) (lf 16443547813) (lf 3195205)) (node (node (lf 47830836371475) (lf 139649654702126) (lf 47830836371475) (lf 47830836371475)) (node (lf 12249124504285601153036) (lf 107764488110136) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 62129856929839) (lf 1335363)) (node (node (lf 8486285992611741450374) (lf 139654889193596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 65426915254295) (lf 66528440377399) (lf 774708756708950046))) (node (node (node (lf 1597587) (lf 1080981571400237142) (lf 1597587) (lf 1597587)) (node (lf 135801968320663) (lf 900818889574252596) (lf 135801968320663) (lf 135801968320663)) (lf 1827031) (lf 3293449)) (node (node (lf 112711552868493) (lf 100066161770526) (lf 112711552868493) (lf 112711552868493)) (node (lf 8412670172896167502018) (lf 129751768203276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9076870068535266164902) (lf 3359067)) (node (node (lf 1810573) (lf 131953610063926) (lf 1810573) (lf 1810573)) (node (lf 1958031) (lf 129756868477016) (lf 1958031) (lf 1958031)) (lf 16040911023) (lf 11543085091)) (node (node (lf 1044936279962468516) (lf 810734802398773278) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 8191327264458147414166) (lf 1144050111280234678) (lf 783720904101576748))) (node (node (node (lf 7231862348606289805445) (lf 94567664025616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105565532897448) (lf 9371954901322555981888) (lf 105565532897448) (lf 105565532897448)) (lf 17248821465) (lf 3408159)) (node (node (lf 10671480967) (lf 112161460944936) (lf 10671480967) (lf 10671480967)) (node (lf 57729259987013) (lf 17181032462) (lf 57729259987013) (lf 57729259987013)) (lf 15906726091) (lf 3211625)) (node (node (lf 1843393) (lf 123158724870216) (lf 1843393) (lf 1843393)) (node (lf 16174915785) (lf 1153056756886061112) (lf 16174915785) (lf 16174915785)) (lf 7986913395) (lf 13087801408)) (node (node (lf 130303739076749) (lf 9298113863140357341214) (lf 130303739076749) (lf 130303739076749)) (lf 119311441764553) (lf 1040507) (lf 900827139535339566))) (node (node (node (lf 11208417415) (lf 6715326490739862650896) (lf 11208417415) (lf 11208417415)) (node (lf 1581215) (lf 972885277557686299) (lf 1581215) (lf 1581215)) (lf 1990851) (lf 3391797)) (node (node (lf 10134659219) (lf 123156845821996) (lf 10134659219) (lf 10134659219)) (node (lf 15638143177) (lf 91270471270436) (lf 15638143177) (lf 15638143177)) (lf 139104396091621) (lf 3539321)) (node (node (lf 125905692598437) (lf 138552693194836) (lf 125905692598437) (lf 125905692598437)) (lf 64327135043605) (lf 112434676557187077582258228) (lf 15033172035)) (node (node (lf 7717969971) (lf 8264961092519480180776) (lf 7717969971) (lf 7717969971)) (lf 1810643) (lf 14093884496544902529118) (lf 1080971125838446656)))) (node (node (node (node (lf 1138821) (lf 1008918479804039244) (lf 1138821) (lf 1138821)) (node (lf 65424767508503) (lf 7896125293534955274286) (lf 65424767508503) (lf 65424767508503)) (lf 1810637) (lf 3285391)) (node (node (lf 111060205011083) (lf 9298077826646756917264) (lf 111060205011083) (lf 111060205011083)) (node (lf 614467) (lf 8560172030501967134728) (lf 614467) (lf 614467)) (lf 7047274567) (lf 3408201)) (node (node (lf 118208171532435) (lf 117659824472116) (lf 118208171532435) (lf 118208171532435)) (node (lf 130305886871693) (lf 129754720993336) (lf 130305886871693) (lf 130305886871693)) (lf 69826438324271) (lf 900827137522073616)) (node (node (lf 22542605918217) (lf 756691606870229022) (lf 22542605918217) (lf 22542605918217)) (lf 103366625961301253300994070) (lf 66528440148023) (lf 954870333990141982))) (node (node (node (lf 4630585349) (lf 123156242038880) (lf 4630585349) (lf 4630585349)) (node (lf 66524279136309) (lf 7379562420672666271798) (lf 66524279136309) (lf 66524279136309)) (lf 1826975) (lf 3408145)) (node (node (lf 7527046280383705464964) (lf 116558836432926) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8412670172895966150788) (lf 6124994650483552600078) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642313) (lf 3375457)) (node (node (lf 10551960965571011592206) (lf 109964048269376) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1071978770662473870) (lf 17181769832) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 202317723713644) (lf 11678277678)) (node (node (lf 1044936279962452104) (lf 819742001653530654) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 9076798001593970114710) (lf 66528440393785) (lf 918841537910636588))) (node (node (node (lf 2617319431) (lf 105562780467216) (lf 2617319431) (lf 2617319431)) (node (lf 499739) (lf 954875279242330188) (lf 499739) (lf 499739)) (lf 1892581) (lf 3522847)) (node (node (lf 9346855575561) (lf 131952670539816) (lf 9346855575561) (lf 9346855575561)) (node (lf 57729259986953) (lf 17181081620) (lf 57729259986953) (lf 57729259986953)) (lf 62129722662989) (lf 3285391)) (node (node (lf 352291) (lf 139651399532616) (lf 352291) (lf 352291)) (node (lf 16174882961) (lf 8560262135479863541828) (lf 16174882961) (lf 16174882961)) (lf 16577880275) (lf 13690830883)) (node (node (lf 129753983254668) (lf 9298122870339612098590) (lf 129753983254668) (lf 129753983254668)) (lf 123159866687700) (lf 14020088513050675347516) (lf 1135014320159031342))) (node (node (node (lf 22541129293831) (lf 9297870661063897497616) (lf 22541129293831) (lf 22541129293831)) (node (lf 2089143) (lf 82472499068936) (lf 2089143) (lf 2089143)) (lf 7047258149) (lf 3424567)) (node (node (lf 1243039678052057092) (lf 139649520484396) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1663051) (lf 17181212708) (lf 1663051) (lf 1663051)) (lf 132507057627309) (lf 3391869)) (node (node (lf 125905692565637) (lf 14362280022) (lf 125905692565637) (lf 125905692565637)) (lf 102762974726248130400518164) (lf 134706483601589) (lf 16107044931)) (node (node (lf 64325255864357) (lf 900812292504485928) (lf 64325255864357) (lf 64325255864357)) (lf 1728715) (lf 1153061708850118878) (lf 918844288233209928)))) (node (node (node (node (lf 1138823) (lf 1135019269370642508) (lf 1138823) (lf 1138823)) (node (lf 65424633159703) (lf 9371909855430677545006) (lf 65424633159703) (lf 65424633159703)) (lf 8523620447) (lf 3416479)) (node (node (lf 42334217707533) (lf 9371900831738748370960) (lf 42334217707533) (lf 42334217707533)) (node (lf 1663171) (lf 1153030365385375752) (lf 1663171) (lf 1663171)) (lf 15638257863) (lf 3457357)) (node (node (lf 118209782145159) (lf 138550545711156) (lf 118209782145159) (lf 118209782145159)) (node (lf 8707854107422429315212) (lf 108864805060676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735787) (lf 1080971122617221136)) (node (node (lf 57727112241161) (lf 7084324430306089467934) (lf 57727112241161) (lf 57727112241161)) (lf 122610110881991) (lf 69826975031351) (lf 1144021518340046878))) (node (node (node (lf 10000343173) (lf 1144046259834699888) (lf 10000343173) (lf 10000343173)) (node (lf 35737953542185) (lf 9371810780636921724982) (lf 35737953542185) (lf 35737953542185)) (lf 1585320401457348696) (lf 3195157)) (node (node (lf 17043571204103) (lf 10604183582) (lf 17043571204103) (lf 17043571204103)) (node (lf 15503794375) (lf 101164599672846) (lf 15503794375) (lf 15503794375)) (lf 128108608430249) (lf 3490145)) (node (node (lf 1302679) (lf 123158187999296) (lf 1302679) (lf 1302679)) (node (lf 1679505) (lf 17181884534) (lf 1679505) (lf 1679505)) (lf 141303419363561) (lf 12080144436)) (node (node (lf 1417261) (lf 7896107270340352737310) (lf 1417261) (lf 1417261)) (lf 66526963769431) (lf 66528306077785) (lf 1008900885470511148))) (node (node (node (lf 4764917767) (lf 117657408552976) (lf 4764917767) (lf 4764917767)) (node (lf 4362575925) (lf 8855446073854818779212) (lf 4362575925) (lf 4362575925)) (lf 1876131) (lf 3309861)) (node (node (lf 149534722326536) (lf 95669054717996) (lf 149534722326536) (lf 149534722326536)) (node (lf 57730333745161) (lf 101165136543766) (lf 57730333745161) (lf 57730333745161)) (lf 68726792429645) (lf 3482023)) (node (node (lf 1351717) (lf 131955086458956) (lf 1351717) (lf 1351717)) (node (lf 16309199059) (lf 9003056061838852423768) (lf 16309199059) (lf 16309199059)) (lf 66528306159669) (lf 14228414548)) (node (node (lf 61026049777679) (lf 1144001175227400222) (lf 61026049777679) (lf 61026049777679)) (lf 761939) (lf 141304224719085) (lf 918834390481076278))) (node (node (node (lf 9740205152082650513412) (lf 9297942718657935556624) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1581121) (lf 91268592222216) (lf 1581121) (lf 1581121)) (lf 15906709733) (lf 3350935)) (node (node (lf 14295408787) (lf 109962840309806) (lf 14295408787) (lf 14295408787)) (node (lf 1925323) (lf 108862791794726) (lf 1925323) (lf 1925323)) (lf 139104127393965) (lf 3506557)) (node (node (lf 1368103) (lf 15033368672) (lf 1368103) (lf 1368103)) (lf 134704470204565) (lf 134705544077493) (lf 1597560)) (node (node (lf 134702591025317) (lf 1008898683561574440) (lf 134702591025317) (lf 134702591025317)) (lf 6510321741) (lf 141304358904001) (lf 963880284506996808))))) (node (node (node (node (node (lf 155653) (lf 1135017070347386952) (lf 155653) (lf 155653)) (node (lf 134152768102548) (lf 9297969755648862617644) (lf 134152768102548) (lf 134152768102548)) (lf 15101305045) (lf 1157564759124213952)) (node (node (lf 900799099506311300) (lf 819734305072136208) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 21475369016) (lf 108860778528776) (lf 21475369016) (lf 21475369016)) (lf 15906676933) (lf 3506497)) (node (node (lf 954862087049461892) (lf 131953073193006) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 59928551661581) (lf 1153022670817132582) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007367613317292) (lf 3473791)) (node (node (lf 127005338427527) (lf 139654083887216) (lf 127005338427527) (lf 127005338427527)) (lf 9003002017000365523092) (lf 1135041811574325428) (lf 17046986878))) (node (node (node (lf 1335435) (lf 116559172272212) (lf 1335435) (lf 1335435)) (node (lf 16577405111) (lf 864790092555223092) (lf 16577405111) (lf 16577405111)) (lf 15101321431) (lf 3383707)) (node (node (lf 9731940485) (lf 94568603549726) (lf 9731940485) (lf 9731940485)) (node (lf 97926681115941660810297348) (lf 91268860657676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781959) (lf 3490135)) (node (node (lf 253979) (lf 116560447045686) (lf 253979) (lf 253979)) (node (lf 1958087) (lf 127556637229126) (lf 1958087) (lf 1958087)) (lf 17114718443) (lf 10603749406)) (node (node (lf 10920724715757726105608) (lf 8855220868584682405918) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 135804653068487) (lf 135805189939383) (lf 918826693899681832))) (node (node (node (lf 11074183301) (lf 1144052856904466556) (lf 11074183301) (lf 11074183301)) (node (lf 106115288719529) (lf 954868682172563520) (lf 106115288719529) (lf 106115288719529)) (lf 1843423) (lf 3293463)) (node (node (lf 10671497359) (lf 100066832859176) (lf 10671497359) (lf 10671497359)) (node (lf 8486466154191170060422) (lf 129751902421006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1049465172316979368) (lf 3309923)) (node (node (lf 12953313425) (lf 112163608428616) (lf 12953313425) (lf 12953313425)) (node (lf 1843345) (lf 1153049060304551992) (lf 1843345) (lf 1843345)) (lf 17248952557) (lf 12885426211)) (node (node (lf 11068532857727317475340) (lf 7896161313535881281566) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 66526963769417) (lf 13872496543863466033208) (lf 1144008874291871788))) (node (node (node (lf 13355786375) (lf 139647641436176) (lf 13355786375) (lf 13355786375)) (node (lf 8389107757) (lf 14496522328) (lf 8389107757) (lf 8389107757)) (lf 1990891) (lf 3359023)) (node (node (lf 1204243) (lf 112161729380396) (lf 1204243) (lf 1204243)) (node (lf 14564270277) (lf 17181098006) (lf 14564270277) (lf 14564270277)) (lf 139104127639757) (lf 3342711)) (node (node (lf 88255274414891845003001860) (lf 123159530176596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1744981) (lf 1153056759033544792) (lf 1744981) (lf 1744981)) (lf 68727329300565) (lf 14362001475)) (node (node (lf 130853629116558) (lf 783718702192640040) (lf 130853629116558) (lf 130853629116558)) (lf 778267) (lf 1720444884832141422) (lf 918841539252813888)))) (node (node (node (node (lf 286739) (lf 963882483530252364) (lf 286739) (lf 286739)) (node (lf 31339772796967) (lf 1008900882584829996) (lf 31339772796967) (lf 31339772796967)) (lf 16980353237) (lf 3162371)) (node (node (lf 900812294115631236) (lf 864770301345923088) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 17248559289) (lf 1153022668803866632) (lf 17248559289) (lf 17248559289)) (lf 15369543845) (lf 3260741)) (node (node (lf 47832447049751) (lf 100067638165556) (lf 47832447049751) (lf 47832447049751)) (node (lf 12249124504285601103884) (lf 108863999754296) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 69826572574823) (lf 10939924496)) (node (node (lf 8486322024707295297670) (lf 7527028273677414498334) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 65426781003799) (lf 69827109511271) (lf 878296495940796446))) (node (node (node (lf 7158066364012550996100) (lf 117658683899990) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1107986675685179542) (lf 7896125296833490157620) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 17114587351) (lf 3326217)) (node (node (lf 11610988677) (lf 105563719991326) (lf 11610988677) (lf 11610988677)) (node (lf 7822338331541218279556) (lf 17181016076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1908841) (lf 3391835)) (node (node (lf 14765162636) (lf 12214796342) (lf 14765162636) (lf 14765162636)) (node (lf 16040681671) (lf 135254426697816) (lf 16040681671) (lf 16040681671)) (lf 17114718383) (lf 11544059948)) (node (node (lf 1044928033423917192) (lf 9371756724247253647390) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 9076798002144061571222) (lf 1112522164304265398) (lf 810742501865848876))) (node (node (node (lf 1105927) (lf 95667175669776) (lf 1105927) (lf 1105927)) (node (lf 105565532881064) (lf 1135012667536113728) (lf 105565532881064) (lf 105565532881064)) (lf 2105569) (lf 3440927)) (node (node (lf 11745222791) (lf 116559507521576) (lf 11745222791) (lf 11745222791)) (node (lf 40136939708425) (lf 1153022669206519822) (lf 40136939708425) (lf 40136939708425)) (lf 130857723322570) (lf 3342697)) (node (node (lf 123158188507280) (lf 131954818023496) (lf 123158188507280) (lf 123158188507280)) (node (lf 13758963857) (lf 7969885260326791331908) (lf 13758963857) (lf 13758963857)) (lf 111830139851395719213236274) (lf 13423108168)) (node (node (lf 11611177100) (lf 9371900839435329765406) (lf 11611177100) (lf 11611177100)) (lf 123709622509769) (lf 1007731) (lf 918841538044854318))) (node (node (node (lf 13356032135) (lf 7084261372214724771856) (lf 13356032135) (lf 13356032135)) (node (lf 2089153) (lf 76974940848136) (lf 2089153) (lf 2089153)) (lf 1990819) (lf 3424565)) (node (node (lf 115458788458643) (lf 131952938975276) (lf 115458788458643) (lf 115458788458643)) (node (lf 14564270217) (lf 1153012775078117412) (lf 14564270217) (lf 14564270217)) (lf 132507057823917) (lf 3187075)) (node (node (lf 99517145063557) (lf 139652204838996) (lf 99517145063557) (lf 99517145063557)) (lf 102762974726248130400632900) (lf 112434676557187076642734132) (lf 15033983072)) (node (node (lf 1482805) (lf 819747499211669544) (lf 1482805) (lf 1482805)) (lf 1810635) (lf 141304358953199) (lf 107215269593152)))) (node (node (node (node (lf 1204357) (lf 1080976073842098252) (lf 1204357) (lf 1204357)) (node (lf 30239992635415) (lf 9298077843139431333934) (lf 30239992635415) (lf 30239992635415)) (lf 2072797) (lf 3293443)) (node (node (lf 1155085) (lf 8855391997673941401616) (lf 1155085) (lf 1155085)) (node (lf 680003) (lf 1153029265873731592) (lf 680003) (lf 680003)) (lf 7986864231) (lf 3244363)) (node (node (lf 118209782145171) (lf 123157382692916) (lf 118209782145171) (lf 118209782145171)) (node (lf 14832738501) (lf 134152767569976) (lf 14832738501) (lf 14832738501)) (lf 69826438291503) (lf 918841536031588368)) (node (node (lf 57727112241189) (lf 9297915704756752678942) (lf 57727112241189) (lf 57727112241189)) (lf 103367511432038939215151126) (lf 69826975260759) (lf 1080971123556745246))) (node (node (node (lf 4630618117) (lf 1135030262339436640) (lf 4630618117) (lf 4630618117)) (node (lf 35737953558569) (lf 7822284278442500816950) (lf 35737953558569) (lf 35737953558569)) (lf 17114587295) (lf 3457297)) (node (node (lf 1171471) (lf 117658348077086) (lf 1171471) (lf 1171471)) (node (lf 12027736542807803314182) (lf 82472901722126) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 66528037642281) (lf 3408225)) (node (node (lf 1288081172555055126) (lf 112163071557696) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1679561) (lf 17181802604) (lf 1679561) (lf 1679561)) (lf 202317723713640) (lf 11677491246)) (node (node (lf 3154485291) (lf 7527136360068471586846) (lf 3154485291) (lf 3154485291)) (lf 1777753) (lf 66528440295513) (lf 954857684640227372))) (node (node (node (lf 4764803079) (lf 109960827043856) (lf 4764803079) (lf 4764803079)) (node (lf 1007677) (lf 9298113888429124780108) (lf 1007677) (lf 1007677)) (lf 1925349) (lf 3178789)) (node (node (lf 1224988445433233416) (lf 11275272232) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 57730333745221) (lf 1153040261795479572) (lf 57730333745221) (lf 57730333745221)) (lf 68727060930637) (lf 3375473)) (node (node (lf 417827) (lf 116561923440716) (lf 417827) (lf 417827)) (node (lf 1080987069563076752) (lf 1153040265016705092) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 135256306770130) (lf 13691543628)) (node (node (lf 129753983254668) (lf 9371909846634584522782) (lf 129753983254668) (lf 129753983254668)) (lf 123159866687688) (lf 14020088513050675216444) (lf 1144009973803499566))) (node (node (node (lf 40133315338247) (lf 9371657637358869921808) (lf 40133315338247) (lf 40133315338247)) (node (lf 1433759) (lf 7305586267904576503816) (lf 1433759) (lf 1433759)) (lf 7852630117) (lf 3359035)) (node (node (lf 1243039680132456466) (lf 98967723868206) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 12175328511995280900106) (lf 1153022670682914852) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 139104127590605) (lf 3416479)) (node (node (lf 8412490009117514285188) (lf 138552827412566) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 134704738771155) (lf 139104664461525) (lf 16107724912)) (node (node (lf 93091568025198314593337380) (lf 9371846801737359360040) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 122060556353738) (lf 141304359002353) (lf 954873083104755784)))) (node (node (node (node (lf 1204359) (lf 1144026468625399884) (lf 1204359) (lf 1204359)) (node (lf 11437512781245968695334) (lf 7084369478396991160372) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 6510338079) (lf 3449251)) (node (node (lf 9887652990688889487364) (lf 1080943083460100112) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1728707) (lf 8560262102494514708488) (lf 1728707) (lf 1728707)) (lf 15638257831) (lf 3490125)) (node (node (lf 819742003734659206) (lf 139650057355316) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1663175) (lf 118760409858116) (lf 1663175) (lf 1663175)) (lf 16175194347) (lf 107212048367632)) (node (node (lf 31338833158153) (lf 9371720695450234617886) (lf 31338833158153) (lf 31338833158153)) (lf 122610110881943) (lf 113038991888536552793096246) (lf 774711505823563816))) (node (node (node (lf 11074084997) (lf 138549404860536) (lf 11074084997) (lf 11074084997)) (node (lf 66524816023605) (lf 900819989085880374) (lf 66524816023605) (lf 66524816023605)) (lf 1585320401457348696) (lf 3277077)) (node (node (lf 25840603766799) (lf 138549069316126) (lf 25840603766799) (lf 25840603766799)) (node (lf 118210990497927) (lf 107761669537806) (lf 118210990497927) (lf 118210990497927)) (lf 132506789388457) (lf 3514795)) (node (node (lf 1302671) (lf 131954281152576) (lf 1302671) (lf 1302671)) (node (lf 1843401) (lf 1153029269094957112) (lf 1843401) (lf 1843401)) (lf 16175194345) (lf 13087703092)) (node (node (lf 24741897609229) (lf 7822338308443889827870) (lf 24741897609229) (lf 24741897609229)) (lf 66526426882121) (lf 66528306077753) (lf 1080971124496269356))) (node (node (node (lf 4765048839) (lf 123154966773776) (lf 4765048839) (lf 4765048839)) (node (lf 4362575917) (lf 1144026463994839116) (lf 4362575917) (lf 4362575917)) (lf 1925351) (lf 3457321)) (node (node (lf 9731956877) (lf 98967589650476) (lf 9731956877) (lf 9731956877)) (node (lf 12101532535098123534404) (lf 108861718052886) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 68726792429613) (lf 3391859)) (node (node (lf 29140078370853) (lf 13691191372) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295916691) (lf 1153049062452035672) (lf 14295916691) (lf 14295916691)) (lf 68727597867093) (lf 14227767363)) (node (node (lf 1360112928808026126) (lf 9372080983420424912926) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 761931) (lf 140754468896988) (lf 954863187500105782))) (node (node (node (lf 110512261111943) (lf 9371729694952907980816) (lf 110512261111943) (lf 110512261111943)) (node (lf 175926223011896) (lf 7305658325498614562824) (lf 175926223011896) (lf 175926223011896)) (lf 16443580645) (lf 3375425)) (node (node (lf 117110136283283) (lf 112161863598126) (lf 117110136283283) (lf 117110136283283)) (node (lf 1663115) (lf 127554489745446) (lf 1663115) (lf 1663115)) (lf 9298240007368016167116) (lf 3539325)) (node (node (lf 30239724216359) (lf 138553498501216) (lf 30239724216359) (lf 30239724216359)) (lf 9003002018649834406084) (lf 1135041812513980628) (lf 16912449571)) (node (node (lf 134702591025301) (lf 9371954888128416448552) (lf 134702591025301) (lf 134702591025301)) (lf 8389402717) (lf 141304224686305) (lf 109962102505544))))) (node (node (node (node (node (lf 155655) (lf 1144024264971190339) (lf 155655) (lf 155655)) (node (lf 134152566636692) (lf 8264961094718503436332) (lf 134152566636692) (lf 134152566636692)) (lf 16980386013) (lf 9482770506746634698944)) (node (node (lf 7379454313395251101828) (lf 9297978747454954586128) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1581241) (lf 118756383326216) (lf 1581241) (lf 1581241)) (lf 15906676901) (lf 3522881)) (node (node (lf 1237015) (lf 11677925422) (lf 1237015) (lf 1237015)) (node (lf 12249124504285601153092) (lf 1153040263003439142) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1957999) (lf 3506559)) (node (node (lf 6715398561535624495238) (lf 16912449656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9003002018649834291348) (lf 2023543) (lf 17046683715))) (node (node (node (lf 1597579) (lf 1135023667417153620) (lf 1597579) (lf 1597579)) (node (lf 101717107859607) (lf 9298023803242437673012) (lf 101717107859607) (lf 101717107859607)) (lf 1843423) (lf 3178761)) (node (node (lf 11611021453) (lf 95668115193886) (lf 11611021453) (lf 11611021453)) (node (lf 117111747322053) (lf 101164465455116) (lf 117111747322053) (lf 117111747322053)) (lf 16577781927) (lf 3539287)) (node (node (lf 1220749) (lf 117659958689846) (lf 1220749) (lf 1220749)) (node (lf 1630351) (lf 17181491270) (lf 1630351) (lf 1630351)) (lf 16040943791) (lf 13087522846)) (node (node (lf 10920940896786378440740) (lf 7527082316872943042590) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 135804116066455) (lf 1144050111280365782) (lf 1008898686447255592))) (node (node (node (lf 13221666949) (lf 86871082516496) (lf 13221666949) (lf 13221666949)) (node (lf 106115288703145) (lf 9298113881832055013440) (lf 106115288703145) (lf 106115288703145)) (lf 1843421) (lf 3326231)) (node (node (lf 10671480971) (lf 105564391079976) (lf 10671480971) (lf 10671480971)) (node (lf 1646665) (lf 134149948997646) (lf 1646665) (lf 1646665)) (lf 7449976939) (lf 3342691)) (node (node (lf 1581201) (lf 116561655005256) (lf 1581201) (lf 1581201)) (node (lf 1974417) (lf 9076897063737167347768) (lf 1974417) (lf 1974417)) (lf 17248952553) (lf 12886237248)) (node (node (lf 11068532865973856059404) (lf 8855392005370522796062) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 12691900403601495457864) (lf 13872496542763149099064) (lf 1144021519279570988))) (node (node (node (lf 10134610055) (lf 6420178585559972954128) (lf 10134610055) (lf 10134610055)) (node (lf 1581239) (lf 140749836845083) (lf 1581239) (lf 1581239)) (lf 1925315) (lf 3457327)) (node (node (lf 1543675923) (lf 116559775957036) (lf 1543675923) (lf 1543675923)) (node (lf 15638012101) (lf 7969822184643240591382) (lf 15638012101) (lf 15638012101)) (lf 139104127639725) (lf 3424633)) (node (node (lf 99517413531813) (lf 131955623329876) (lf 99517413531813) (lf 99517413531813)) (node (lf 64327403610181) (lf 1153055660864077932) (lf 64327403610181) (lf 64327403610181)) (lf 68727329300533) (lf 14362894422)) (node (node (lf 3691421747) (lf 9297942731852075089960) (lf 3691421747) (lf 3691421747)) (lf 104576584825608356753915930) (lf 1720444884832141406) (lf 954870336271843392)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008918477656555596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339772698647) (lf 7896017207143898185774) (lf 31339772698647) (lf 31339772698647)) (lf 1810645) (lf 3195139)) (node (node (lf 5033287691) (lf 9298023783451228373008) (lf 5033287691) (lf 5033287691)) (node (lf 565315) (lf 7305793433487435923464) (lf 565315) (lf 565315)) (lf 1892455) (lf 3162439)) (node (node (lf 10256777031044682629126) (lf 105565196386356) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13758980237) (lf 118759604551736) (lf 13758980237) (lf 13758980237)) (lf 62129856897071) (lf 9664225296)) (node (node (lf 1384489) (lf 7822176178857304195102) (lf 1384489) (lf 1384489)) (lf 65426780905495) (lf 69827109511255) (lf 900827138461597726))) (node (node (node (lf 1409359877) (lf 1135024764781297750) (lf 1409359877) (lf 1409359877)) (node (lf 1515577) (lf 9371909858729212428340) (lf 1515577) (lf 1515577)) (lf 14967038111) (lf 3178765)) (node (node (lf 13758472325) (lf 109961766567966) (lf 13758472325) (lf 13758472325)) (node (lf 8412634141899923931268) (lf 1153022669072302092) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66528037642343) (lf 3490139)) (node (node (lf 1302559) (lf 138550679928886) (lf 1302559) (lf 1302559)) (node (lf 13624729743) (lf 17181638744) (lf 13624729743) (lf 13624729743)) (lf 9372026984762366017710) (lf 11543273516)) (node (node (lf 8560118005452542083208) (lf 7896026205547059920926) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9076770979996205891734) (lf 1144050110474928310) (lf 819749701120606252))) (node (node (node (lf 1006706695) (lf 98965710602256) (lf 1006706695) (lf 1006706695)) (node (lf 499763) (lf 9298113886230101524552) (lf 499763) (lf 499763)) (lf 942181) (lf 3473695)) (node (node (lf 6420178585566483398790) (lf 117659019165736) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 57730333745223) (lf 82473304375316) (lf 57730333745223) (lf 57730333745223)) (lf 1941613) (lf 3162479)) (node (node (lf 1335331) (lf 13422755912) (lf 1335331) (lf 1335331)) (node (lf 16175079629) (lf 8560181070686570725444) (lf 16175079629) (lf 16175079629)) (lf 16577896691) (lf 13422362691)) (node (node (lf 15839109284) (lf 8855401012569777553438) (lf 15839109284) (lf 15839109284)) (lf 123709622493385) (lf 2072701) (lf 954870335063883822))) (node (node (node (lf 7305658333200028598407) (lf 8855148803294062952464) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1499311) (lf 78074452492296) (lf 1499311) (lf 1499311)) (lf 8929278100447367282850) (lf 3359031)) (node (node (lf 1220629) (lf 11543707692) (lf 1220629) (lf 1220629)) (node (lf 15638012041) (lf 101166076067876) (lf 15638012041) (lf 15638012041)) (lf 139104396091597) (lf 3219847)) (node (node (lf 99517413499013) (lf 123159664394326) (lf 99517413499013) (lf 99517413499013)) (lf 102762089264516544363790356) (lf 139104664576213) (lf 16107044899)) (node (node (lf 31339638579237) (lf 8265006128515753967656) (lf 31339638579237) (lf 31339638579237)) (lf 1827027) (lf 141304358953183) (lf 1135014321366990912)))) (node (node (node (node (lf 1335429) (lf 112158239719491) (lf 1335429) (lf 1335429)) (node (lf 65424633258023) (lf 9298113871936450363438) (lf 65424633258023) (lf 65424633258023)) (lf 1826911) (lf 3318163)) (node (node (lf 42332338626571) (lf 954842293893496848) (lf 42332338626571) (lf 42332338626571)) (node (lf 1614019) (lf 7969885227341442498568) (lf 1614019) (lf 1614019)) (lf 16040927463) (lf 3293515)) (node (node (lf 118208171532423) (lf 131953475846196) (lf 118208171532423) (lf 118208171532423)) (node (lf 15906480269) (lf 135252279214136) (lf 15906480269) (lf 15906480269)) (lf 13503521126143666995246) (lf 954870333050617872)) (node (node (lf 31338833174537) (lf 9371702681051725103134) (lf 31338833174537) (lf 31338833174537)) (lf 119311441748167) (lf 69826975260727) (lf 107212987891742))) (node (node (node (lf 4630814725) (lf 131954482544752) (lf 4630814725) (lf 4630814725)) (node (lf 66524816023607) (lf 8265006136212335362102) (lf 66524816023607) (lf 66524816023607)) (lf 1843297) (lf 3490065)) (node (node (lf 17043571204107) (lf 123155906297886) (lf 17043571204107) (lf 17043571204107)) (node (lf 98531217821732469624815622) (lf 90169483231246) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 108807456308923179341512744) (lf 3440993)) (node (node (lf 1288081172555055118) (lf 116561118134336) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1843405) (lf 17181818990) (lf 1843405) (lf 1843405)) (lf 202317723697256) (lf 13087653934)) (node (node (lf 7181017131) (lf 864777997927317534) (lf 7181017131) (lf 7181017131)) (lf 53332287348821) (lf 66528440295481) (lf 954870334929666092))) (node (node (node (lf 1543626759) (lf 112159850332176) (lf 1543626759) (lf 1543626759)) (node (lf 417835) (lf 9371900864724097204300) (lf 417835) (lf 417835)) (lf 1990885) (lf 3195173)) (node (node (lf 149534722342924) (lf 138549740404776) (lf 149534722342924) (lf 149534722342924)) (node (lf 48933166948361) (lf 91269531746326) (lf 48933166948361) (lf 48933166948361)) (lf 68727060930605) (lf 3408241)) (node (node (lf 1351843) (lf 117661435084876) (lf 1351843) (lf 1351843)) (node (lf 5839167571) (lf 8560262136579375169606) (lf 5839167571) (lf 5839167571)) (lf 2007157) (lf 13690830915)) (node (node (lf 1433647) (lf 1080950780041494558) (lf 1433647) (lf 1433647)) (lf 123159866671304) (lf 14020088513050138345532) (lf 918833285130903604))) (node (node (node (lf 40134926016521) (lf 7084324422609508073488) (lf 40134926016521) (lf 40134926016521)) (node (lf 2089135) (lf 90169080578056) (lf 2089135) (lf 2089135)) (lf 7315693605) (lf 3391803)) (node (node (lf 1243039680132456452) (lf 100067235512366) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1679563) (lf 1153049058962374692) (lf 1679563) (lf 1679563)) (lf 139104127590573) (lf 3441021)) (node (node (lf 8412526037914533249156) (lf 139652339056726) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 134704738771141) (lf 139104664461493) (lf 1335416)) (node (node (lf 93091568025198314593337364) (lf 8265096200508301541416) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810525) (lf 141304359002337) (lf 954873077803057219)))) (node (node (node (node (lf 1335431) (lf 963886879429279828) (lf 1335431) (lf 1335431)) (node (lf 11437512781245968695318) (lf 7379517383576880857140) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 8523604055) (lf 3482023)) (node (node (lf 9731940491) (lf 9298239956233342550032) (lf 9731940491) (lf 9731940491)) (node (lf 46734412161093) (lf 1153040260990173192) (lf 46734412161093) (lf 46734412161093)) (lf 16577847527) (lf 3539277)) (node (node (lf 963857191810515078) (lf 105565330604086) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1958091) (lf 127556503011396) (lf 1958091) (lf 1958091)) (lf 16175194343) (lf 1135014318145765392)) (node (node (lf 57728185999397) (lf 7379481342685233922078) (lf 57728185999397) (lf 57728185999397)) (lf 119311441649815) (lf 140204310421719) (lf 783718705078321192))) (node (node (node (lf 13221568645) (lf 138551552344184) (lf 13221568645) (lf 13221568645)) (node (lf 66524279119913) (lf 900825486644019264) (lf 66524279119913) (lf 66524279119913)) (lf 193520556818524) (lf 3293461)) (node (node (lf 25840603750411) (lf 139648580960286) (lf 25840603750411) (lf 25840603750411)) (node (lf 15503909063) (lf 108861181181966) (lf 15503909063) (lf 15503909063)) (lf 132506789159081) (lf 3539297)) (node (node (lf 1302673) (lf 12885884992) (lf 1302673) (lf 1302673)) (node (lf 1974473) (lf 9002983986652628320312) (lf 1974473) (lf 1974473)) (lf 17248952559) (lf 12214255651)) (node (node (lf 59926403915789) (lf 7896125284738862252062) (lf 59926403915789) (lf 59926403915789)) (lf 53332287332425) (lf 66528305946681) (lf 107213927415852))) (node (node (node (lf 9597689991) (lf 131951059927056) (lf 9597689991) (lf 9597689991)) (node (lf 8389140541) (lf 9298239993616737894484) (lf 8389140541) (lf 8389140541)) (lf 1990887) (lf 3375405)) (node (node (lf 9731940489) (lf 100067101294636) (lf 9731940489) (lf 9731940489)) (node (lf 13490512069) (lf 118757322850326) (lf 13490512069) (lf 13490512069)) (lf 68726792233005) (lf 3309941)) (node (node (lf 29140078338053) (lf 138552156323916) (lf 29140078338053) (lf 29140078338053)) (node (lf 16309215443) (lf 9003074076237361938520) (lf 16309215443) (lf 16309215443)) (lf 68727597867061) (lf 14228676692)) (node (node (lf 1360147563759878182) (lf 7527055300772736909352) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 778323) (lf 140754468831452) (lf 1080963977066709046))) (node (node (node (lf 110512261111941) (lf 6715425569931664982032) (lf 110512261111941) (lf 110512261111941)) (node (lf 175926223011896) (lf 1153012773199069192) (lf 175926223011896) (lf 175926223011896)) (lf 15638241477) (lf 3408193)) (node (node (lf 12147925125) (lf 116559910174766) (lf 12147925125) (lf 12147925125)) (node (lf 1679437) (lf 135251071254566) (lf 1679437) (lf 1679437)) (lf 9298240007368016167084) (lf 3359103)) (node (node (lf 100617059377319) (lf 139653010145376) (lf 100617059377319) (lf 100617059377319)) (lf 8117540287063797563540) (lf 1135041812513980596) (lf 16912769148)) (node (node (lf 134702322458773) (lf 9297942734051098345516) (lf 134702322458773) (lf 134702322458773)) (lf 6241820749) (lf 141304224686273) (lf 109959216431171))))) (node (node (node (node (node (lf 286727) (lf 1144024269602144328) (lf 286727) (lf 286727)) (node (lf 1098979476296204436) (lf 8265060173910305767468) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1843421) (lf 1157564758318907584)) (node (node (lf 900812293645844612) (lf 9371765723749927010320) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 17248559289) (lf 127552476479496) (lf 17248559289) (lf 17248559289)) (lf 16443547845) (lf 3547567)) (node (node (lf 30238650327059) (lf 138550143057966) (lf 30238650327059) (lf 30238650327059)) (node (lf 12249124496039062568972) (lf 1153049059096592422) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 69826572574827) (lf 3539327)) (node (node (lf 8486322024707362447522) (lf 17046683768) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1761367) (lf 69827109511283) (lf 17047249022))) (node (node (node (lf 1335443) (lf 1144030862041055299) (lf 1335443) (lf 1335443)) (node (lf 12282290327) (lf 9371810779537410097204) (lf 12282290327) (lf 12282290327)) (lf 17114603743) (lf 3211529)) (node (node (lf 13758505101) (lf 98966650126366) (lf 13758505101) (lf 13758505101)) (node (lf 117111478853765) (lf 118756651761676) (lf 117111478853765) (lf 117111478853765)) (lf 15503777959) (lf 3211609)) (node (node (lf 1810581) (lf 123157516910646) (lf 1810581) (lf 1810581)) (node (lf 1958111) (lf 127557845188696) (lf 1958111) (lf 1958111)) (lf 17114718439) (lf 11275624488)) (node (node (lf 828755251310133384) (lf 8855247890182446678046) (lf 828755251310133384) (lf 828755251310133384)) (lf 9076798002144061571270) (lf 1144050111280365750) (lf 1144006675268616232))) (node (node (node (lf 13221798021) (lf 92368640737296) (lf 13221798021) (lf 13221798021)) (node (lf 105565532897460) (lf 1008911877701107776) (lf 105565532897460) (lf 105565532897460)) (lf 1843417) (lf 3359007)) (node (node (lf 11745222795) (lf 109962437656616) (lf 11745222795) (lf 11745222795)) (node (lf 48933166964805) (lf 135249460641806) (lf 48933166964805) (lf 48933166964805)) (lf 16040960235) (lf 3178857)) (node (node (lf 1843345) (lf 117661166649416) (lf 1843345) (lf 1843345)) (node (lf 15101173961) (lf 1153055657374416952) (lf 15101173961) (lf 15101173961)) (lf 1153054011731837160) (lf 12885450816)) (node (node (lf 11068532865973856010252) (lf 954849990474891294) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 123709622509781) (lf 1024123) (lf 819750800632234030))) (node (node (node (lf 11208351879) (lf 6641539514444890226704) (lf 11208351879) (lf 11208351879)) (node (lf 1581231) (lf 891820483057057819) (lf 1581231) (lf 1581231)) (lf 1925283) (lf 3506479)) (node (node (lf 5570224147) (lf 117659287601196) (lf 5570224147) (lf 5570224147)) (node (lf 13490495625) (lf 1153040261929697302) (lf 13490495625) (lf 13490495625)) (lf 130307900154029) (lf 3449251)) (node (node (lf 95119098552453) (lf 14228062292) (lf 95119098552453) (lf 95119098552453)) (lf 48933972254741) (lf 68727329169461) (lf 15033720928)) (node (node (lf 3557187603) (lf 9371729708147047514152) (lf 3557187603) (lf 3557187603)) (lf 1827037) (lf 1720444884832075870) (lf 1008911880586788928)))) (node (node (node (node (lf 1106053) (lf 1008918473160097859) (lf 1106053) (lf 1106053)) (node (lf 65424767508519) (lf 8265006131814288850990) (lf 65424767508519) (lf 65424767508519)) (lf 16980353229) (lf 3219847)) (node (node (lf 13624254603) (lf 7822320286348798918672) (lf 13624254603) (lf 13624254603)) (node (lf 581699) (lf 7969876220142187741192) (lf 581699) (lf 581699)) (lf 7986815079) (lf 3260743)) (node (node (lf 10256777044238822162438) (lf 112162266251316) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 112713566560397) (lf 127555697705016) (lf 112713566560397) (lf 112713566560397)) (lf 69826572574767) (lf 878297594512916496)) (node (node (lf 31338833174565) (lf 8855193846986918133790) (lf 31338833174565) (lf 31338833174565)) (lf 103367511432038939215151174) (lf 69827109511223) (lf 918841536971112478))) (node (node (node (lf 2483101701) (lf 1135024766928781398) (lf 2483101701) (lf 2483101701)) (node (lf 35737953558581) (lf 1135006070466347060) (lf 35737953558581) (lf 35737953558581)) (lf 2089183) (lf 3375377)) (node (node (lf 13758734477) (lf 112160789856286) (lf 13758734477) (lf 13758734477)) (node (lf 8412670170696942895236) (lf 81373390077966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 66528037642341) (lf 3318163)) (node (node (lf 1288046537603203086) (lf 139650191573046) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 14966907023) (lf 135255500439656) (lf 14966907023) (lf 14966907023)) (lf 1974385) (lf 13087637548)) (node (node (lf 1044936279962468488) (lf 8855256897381701435422) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 9076798002144061472918) (lf 66528440393833) (lf 900827139401121836))) (node (node (node (lf 1543577607) (lf 100065222246416) (lf 1543577607) (lf 1543577607)) (node (lf 499755) (lf 8265096220299510841420) (lf 499755) (lf 499755)) (lf 106994141370981130044981282) (lf 3490079)) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (node (lf 48933166964745) (lf 101165002326036) (lf 48933166964745) (lf 48933166964745)) (lf 68726792478797) (lf 3244399)) (node (node (lf 303139) (lf 138551887888456) (lf 303139) (lf 303139)) (node (lf 16175079625) (lf 1153030369411907652) (lf 16175079625) (lf 16175079625)) (lf 16443662547) (lf 13423370312)) (node (node (lf 15839109260) (lf 963857189729648670) (lf 15839109260) (lf 15839109260)) (lf 1008925627905638600) (lf 14020088513050675347548) (lf 107214061633582))) (node (node (node (lf 1122313) (lf 711647914015047696) (lf 1122313) (lf 1122313)) (node (lf 1499295) (lf 6124994647185017716744) (lf 1499295) (lf 1499295)) (lf 7047258181) (lf 3408183)) (node (node (lf 1243022085866012676) (lf 138550008840236) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8560262138234951729288) (lf 127554355527716) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104396091565) (lf 3375485)) (node (node (lf 125906229502117) (lf 131955757547606) (lf 125906229502117) (lf 125906229502117)) (lf 102762974726248130400632852) (lf 139104664576181) (lf 16107462768)) (node (node (lf 64325255864371) (lf 7822320299542938452008) (lf 64325255864371) (lf 64325255864371)) (lf 1827019) (lf 141304358887647) (lf 1144021520621748288)))) (node (node (node (node (lf 1597573) (lf 112163273244748) (lf 1597573) (lf 1597573)) (node (lf 65424633258007) (lf 9298122879135705120814) (lf 65424633258007) (lf 65424633258007)) (lf 6510338135) (lf 3326211)) (node (node (lf 42332338626565) (lf 9298113855443775946768) (lf 42332338626565) (lf 42332338626565)) (node (lf 1630403) (lf 8560181037701221892104) (lf 1630403) (lf 1630403)) (lf 16577798375) (lf 3391821)) (node (node (lf 118209782210711) (lf 12080578612) (lf 118209782210711) (lf 118209782210711)) (node (lf 130305886822541) (lf 17181376568) (lf 130305886822541) (lf 130305886822541)) (lf 13503584176538450182190) (lf 963877532305375248)) (node (node (lf 57728185999399) (lf 6420241643651337650206) (lf 57728185999399) (lf 57728185999399)) (lf 119311441748119) (lf 69826975162455) (lf 1135014319085289502))) (node (node (node (lf 9463472261) (lf 1135039060579942512) (lf 9463472261) (lf 9463472261)) (node (lf 66524279136297) (lf 9298023804341949300790) (lf 66524279136297) (lf 66524279136297)) (lf 1585320401457348696) (lf 3522833)) (node (node (lf 25839664226315) (lf 131951999451166) (lf 25839664226315) (lf 25839664226315)) (node (lf 14430052551) (lf 91268994875406) (lf 14430052551) (lf 14430052551)) (lf 108807751456828358694338600) (lf 3473761)) (node (node (lf 10671546511) (lf 117660629778496) (lf 10671546511) (lf 10671546511)) (node (lf 1974477) (lf 17181868148) (lf 1974477) (lf 1974477)) (lf 16175194349) (lf 12080930868)) (node (node (lf 7181033515) (lf 9298023791147809767454) (lf 7181033515) (lf 7181033515)) (lf 53332287348809) (lf 66528440164409) (lf 963877534184423468))) (node (node (node (lf 2617434119) (lf 116557896908816) (lf 2617434119) (lf 2617434119)) (node (lf 11585104750432842235930) (lf 9371909871923351961676) (lf 11585104750432842235930) (lf 11585104750432842235930)) (lf 1876163) (lf 3260709)) (node (node (lf 149534722342920) (lf 139649252048936) (lf 149534722342920) (lf 149534722342920)) (node (lf 57729259970569) (lf 7305658333195195957270) (lf 57729259970569) (lf 57729259970569)) (lf 62129722466349) (lf 3457393)) (node (node (lf 1368227) (lf 123158993305676) (lf 1368227) (lf 1368227)) (node (lf 14430150867) (lf 1153040265150922822) (lf 14430150867) (lf 14430150867)) (lf 66528306159701) (lf 13691805772)) (node (node (lf 61026049810471) (lf 9298239963929923944478) (lf 61026049810471) (lf 61026049810471)) (lf 778333) (lf 114852565098911132447113276) (lf 900819985864613942))) (node (node (node (lf 9740061023700435124228) (lf 6715398548333900709904) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2089119) (lf 1153011673687425032) (lf 2089119) (lf 2089119)) (lf 6778560549) (lf 3522875)) (node (node (lf 12147925139) (lf 105564793733166) (lf 12147925139) (lf 12147925139)) (node (lf 13758980235) (lf 101166210285606) (lf 13758980235) (lf 13758980235)) (lf 130307497500845) (lf 3473789)) (node (node (lf 8412526040113556504708) (lf 131956428636256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 134704738771093) (lf 139104664330421) (lf 983107)) (node (node (lf 93091568025198314593222676) (lf 9298113868637915480104) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 6510321749) (lf 141304359002305) (lf 954873085252239432)))) (node (node (node (node (lf 1597575) (lf 1008922871206674499) (lf 1597575) (lf 1597575)) (node (lf 11437512781245968597014) (lf 7379562419573154644020) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 6376054815) (lf 3514795)) (node (node (lf 11610988683) (lf 9372080975723843518480) (lf 11610988683) (lf 11610988683)) (node (lf 97926090784102505085681668) (lf 1153049057083326472) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040911047) (lf 3391829)) (node (node (lf 963870386419851410) (lf 109963377180726) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1663119) (lf 17181474884) (lf 1663119) (lf 1663119)) (lf 132507192058031) (lf 1144021517400522768)) (node (node (lf 57727112224777) (lf 7822203200455068467230) (lf 57727112224777) (lf 57727112224777)) (lf 135804116164807) (lf 140204310323415) (lf 819747502097350696))) (node (node (node (lf 11074117765) (lf 139646433427523) (lf 11074117765) (lf 11074117765)) (node (lf 66524816023593) (lf 918839885153534016) (lf 66524816023593) (lf 66524816023593)) (lf 193520556818520) (lf 3211543)) (node (node (lf 25840603750407) (lf 95668786282536) (lf 25840603750407) (lf 25840603750407)) (node (lf 14430036103) (lf 118756785979406) (lf 14430036103) (lf 14430036103)) (lf 1080992019110461640) (lf 3195235)) (node (node (lf 1581215) (lf 138551351017536) (lf 1581215) (lf 1581215)) (node (lf 1646737) (lf 9076770962947600744504) (lf 1646737) (lf 1646737)) (lf 141303419347177) (lf 12215148598)) (node (node (lf 11068316684945203691532) (lf 918821193455861790) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 66526963769429) (lf 66527500640313) (lf 1135001675037114412))) (node (node (node (lf 10134560903) (lf 9664659472) (lf 10134560903) (lf 10134560903)) (node (lf 4094074925) (lf 9372081013107238862932) (lf 4094074925) (lf 4094074925)) (lf 1892547) (lf 3391789)) (node (node (lf 1187981) (lf 105564659515436) (lf 1187981) (lf 1187981)) (node (lf 14564270279) (lf 134150485868566) (lf 14564270279) (lf 14564270279)) (lf 139104396091627) (lf 3211639)) (node (node (lf 55528894341157) (lf 139651667968076) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430134419) (lf 9076897081329353392216) (lf 14430134419) (lf 14430134419)) (lf 66528306044981) (lf 14362001443)) (node (node (lf 1360147563759878158) (lf 7822203205952626606120) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 778315) (lf 139104597410012) (lf 1135007172595253302))) (node (node (node (lf 110512261177481) (lf 7822230214356251344912) (lf 110512261177481) (lf 110512261177481)) (node (lf 175926223011896) (lf 101164197019656) (lf 175926223011896) (lf 175926223011896)) (lf 15638241445) (lf 3440961)) (node (node (lf 14295408773) (lf 117659421818926) (lf 14295408773) (lf 14295408773)) (node (lf 59928551710789) (lf 17181229094) (lf 59928551710789) (lf 59928551710789)) (lf 8855504637150434525356) (lf 3383707)) (node (node (lf 96218610196615) (lf 16107110512) (lf 96218610196615) (lf 96218610196615)) (lf 9003002018649834406036) (lf 1135041812513849524) (lf 16912449603)) (node (node (lf 101167217803412) (lf 9371729710346070769708) (lf 101167217803412) (lf 101167217803412)) (lf 8389369941) (lf 141304224555201) (lf 109964249989192))))))
set_option maxRecDepth 524288 in
private def p19267 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x61a0bbc15502ed05d60aa817482e705540b9418582ae0612158c29505610b0e14b82c286c30a6c1b042ad852a0ab2154c295055101ae0358b9e85c30a5417046df881e2e1a365c4830d951b3e1f883b08d4f0dac34fc6b30c7b1bcc34f422980d2055c114863c8cab031c015462b8caa18aa1d1c3a30d4d0cbe19783f2844f106411346bf877a259a005c493001519ce37086ce8c8b10bc5c1459b8dfe19cc12b400b898a166c36f86e30dda19e435f8645089e002c08748818072020a43fc37707a90e1601c808087030e041f48384855f0a5415743ef87e20fbc1d346f1806e037404046e5806e037404146d187e20e9a365c29500821b2a366c1fb06ee1602365c31705591b1e02780788d4f0e7c1f9461988520fca2b9c6190d990ebe37686bf089d0e6e231852c872f0e6c1cb83f2856712dc15985730d8d0eb61d683ed075d1a3e1ab83aa8c830f5415b83d0856b0a545bf4031806201e2086c28f056a0434320868e8c531abc31446a18026003c08d46418da21902346c1230b9210642f28b6d0265160e21482b7074d140e21785210be104860908a2504c62802090c25d04b2096c501411f8242006c08f42398472140a2bfc41b0641140e48b823f121911562c184550afd140628184530a011a2e2e3840101320e8426e81c50d131bdc330c6d90cc115862ae8561148919de2a684870af9062e1378273031519c622884530a59195633c86ca8b5b040410145a98b5211742d6465382ae18f6252818a8c771c1c31cc2570d0e19da2dfc6e70ce10d662c8858d125d07861ac855282fb05f40f045bb803a11b2159c28f056516e62df85bb0b722cfa2dfcb450b7e2d7a312c157094211b230dc61b1102156c43f461b8aba158444b46198dd6189230ac4950981183e00686530dd6182a306c6f10c321acc21d45d18c361b922e7c3fb08f915ce375868c82c3053c0b0454f8b8e1742253c05f010511f62e385ce888b153c1f943db8aee176a190c32108750e962b9856d08d90e8613184dd0ba90e7612e83fb082e0e4e21e832185020c2e35c86bb0d050c1e18383db06150c4e1fb83bd086d0c3620084d316f10b7e1c986a10c950b7620785dc8117176c2ee854d090211b2044c08b001e0222155c04505550a8e313800d0c1e1832047c08f061a02c2113c43d0bce08965b586b083c32c9c58785b7165d05f60be8b0d0b6a2caa0bec5bf0b662c52078c37707a1013630a863c80031114028805300022be40008053009a2af402580cf044e07841d24073880e052a000c00100a2013416f4071808a040a004c25d050100062538297054601c4039804d00de012c192800115760b74161831b06420e841f9831305c2247c4638225036211f420682a88003013419284a7052e01c4039804b00122e7c1128229158e03c400082c281e30c8418d839d07420adc1f9812701e10026026807300e2129c1928297009605f41618001158e08a40258121027e00220bec07300e20a8c15b891f02fa231a151c2a3088b013c029804d15650a8e02880530546111457c461186ae0fca222c2a30412033c029804d088a2af402583a4888b0a8c029804d03c22af2151c051009a0b7c02584a7054601cc0268325052e024c55d82dd05860c6c19083a107e60c4c4a182e10132072c47043c58dda18e21b2c31b06420e841f942e18916011c15642a38412013c02982a305c22b6c0278051009a012c5cf836485c30a8c10480cf00a6013402583a505c22af21d2c1370236008406642e184120a8c025804d00a20b821b2c32515610c0e376865485c32e7c16fc325156d0a8e1048267001301cc067804f00a2014c026804b1566024c0048abd026e052c5d582a1880e04aa004c297064a2adc2538009157e0e7416f82c280130c94190831b052e002416183a107e6049c2068aaf053f0d9c4a240098676001e139814a80030024003800105be0b8455f8ac108de123c15085b3013212dc364860f0caa1a240b082a3156a0d8c1b38365155e2b14074804303fa040a078c073019e0144026804b052e0c6c1928321156e2ae455f8aaf094e0d9c1618387074a0e8456383f30b6e111414f82fd06060d4c56180f10a822b02078c46f0012001400082a30d121a2c30786110d4e18ec1e280f10b7e2b3a323cba70c8d188e3238623175f1ac421e4ab395b60c9455942a18b66123c1504bad82ae062a5d5c0e902352ea60a088aa974f1bfc35840f981fe03e40154ba588c615f25d1c40906f92e865cd843c973f055c253818a973b1b4431d465f8de6197a5cdcb750d651a8e35d86a28d43186c3504b99917a2e5e09f8940972b103c18c429f8012000414f83c50d121bb435342a18012000423782a1096e1a2437686c89727157413085d297231b5c2984b8f8cd61b9c37a4b8d88a2169a5c5c4cd039d1bf624e85a68daf1bf437f86d28c3b187436b4b8996d61bba5c3c4f90bbd09f65c0827c8c6b1a0c06a861f8c3e18d25c2c165039519a6379866897070a6414d83f296ef2ddc29a4b8196ea19f25bfc487055d2df65b382828d0b09f4310c6210d09199636c86648cc71bfc3314b7b86ae0dfa5bcc5310baa2dde36a8b758de61bc25b9c123050204d45b8c67b16df1bfc3234b6d8e0a193e35d864e96d71bfc37e4b6985022d9e37e86ff0cf51106091841b026510fe22083d7087d) (ReplayFast.packedGroup 6 0x4ba60dc4110255304e0b982048c3f187c341450192260cf42804b33817604d252cc041056115462a8846c8a03140449c4a0982f62bfa503c061030914065038c1306661402503c25d045a182460982830cfa2dd45998a090cce13541998a0694132824605833314b1304e12e822d050619f45ba8979182629bc4b18c1988122f6260bc3c915893056080812a982725dc3338956971313745c44c1184ee052a607c41f0269303605781ce981709741d08c098df6188414046618cc22872603c10b083e04ca602c16504092f6608080af0255199e2698666971302640e2451d8a3614742364b3d82ca06c235cc2b70759089e2e4822682eb10340ba429f85aa0a7a159c25d17b10abe16482b2847b121c157415b847a056a2e5c3c30d71152e2e5854a85e70a44179460b8522182a2ebc4210bc916e61ff8b888b67098c2eb45af8b7216bc2da85b3167911be243846e89e7104c2ed44e38bbe13cc27183f306ba11b2601cb6f16d610842f281330b0a04141d54c0187f210f25ffc2e10d96072a0bac173090a05d407fc0ff02552ff63108008940710745014bfb84b609ea157c2a908220aba5fcc42116de2dac09982110bc92fde20c843a85bf0b7c099421596d6179c2f183e3042a166a5fac23305052fce21d8bf1844a17925f7c30b08792fb612e8a6e97d713e416e4be9886a052a5f3c6230269082e12a827b0416076a237c04508dd2ade20482f50c312ad655a8ab7032229b25f2c0630105058601a847702c116ee00f85ba97432e842ea4173807e05ca5eec47917b905ce24281c902e52f8e210813497c32dc413f4bdf8cc21a025eec53f09812ac62108ab0974b2e9427e46f580861bd25edc4c70c490bbe14a829705dd2f1e20d8bc687b7102c1ed4bd987f609f42ea4bd7822204540154bd5875a0ec41ab83d497a70d5c1e4837c8deb07f437a437386e60f42274c4e909be11b25e8c56f0aea11b25e7c41917262f36112843a9797117422885808c6f18dc35e42af890e0ad41578bc9815a04aa5e3c135038f191c21d41c3838e093c0e14bc596d62dbc5d981350a0a2f0e05983308d9f10a4367833097830d5c21482b70792160c1d4868d8b0a04143464a7b84d228ee13b86068d27171c3494a298826177250ec25b14f51bd62448176888b10a415f833086c311141b046938d261752335c66b145208d450e466b847608bc51d415b8aba098c26a854f0dea1bdc335866102b52efe0858ae0977b12940c34bbb87f61a1a5dcc1b30d152ede1af80ea80cf019c0c24bb58a1e2ece21085e697632c442ec8b1297530bec048462b890218ac27f439b88ba0e6a333c4010ba912de0d984b68c7717242c781e50c76179232ec59b0cba07020f9c1df0c9e199a0adc15b038209540f94ba787ee0efc21b4b9f891212142ef4b938832280253dc1b30389175e26e84010bad0e8620083a08acf159c53d4b9181da0db2060c2fb018202425c7c5d903a513ae30986a889c313ac270846c95b7107456d4b5f8aba2d7a5c4c2610ace174a5c3c50f0bcd2dfe24182ae8d271a4c37c4b79884228025bbcb810ba919e633c830496bf079453dc26114f6174a098c41f02161644098821d16bb16fc3254b458942061a597cb6b0bcd2be60c88afa8dd318843744adb8b1a1792259c4b30a692b5e5bb847c958f05941004ac586ae0ea2561c50f15752af627785dc815313c405481ce95772e442f34ab3877210fa558c5e516da04d2557c4450b0129ee5c781f494e71c045ba868694df0ffc2ad85d2948b0f7c1844a259712174a501c5990bc928062c785e48d471a8c38246798cf21be234cc55b16b9016e37b86990611016602286ae80af026405d8053826a014606a86330c99013e027805100b601645374051809e29ec02b8a72809f013c028805315ad1bfe23f84c08c57118c2c044b78b3619740e2448b8c5612da1ccc48b07311bce021848903fa05d2023c48b008e0ac2376c46308a616021ccc047055d0e5618d832f87320e541f942b5808a0ad2196c32d065d1bae17580e101111b9e07080828dc712240ba46e181c2220230cc3570c3100ee01d80828db710a41d34491887619d4359446f86f20ac2159c49108de0aca36cc97f077225ba362c26f02951b0e02f80808d830ee442c46bb84220e2449240fb81f603aa356c6ad15d90ad61bc82b485ef0bdc04846b98772251a357c4830559027604e802a8d5b2bbc0cb8ae885871264161410d80b20432186c5c706191a2e131868a847309e411c43a18b8e0e82355c149175104be091812e826b048c09a45d78b8e175a0b1c14f02c504ce09181328263048c09845e38b92178a2f4c5c90bd117962e485e48d0f171c5c945d38b8e174a2eac5c70ba9179e2e485e68ca31a1c32846378d0e18da349c6bb0d251a6e35d86b88cf31aec34d46178cf2185a305c6af0c15184e35786128c871abc32146998db21a6232dc6d90cb518ce36c86328cd71b9c335454b8de6152a33ac6f30ce9095e37982568d2f1bcc34b43e58dfe0f92336c6ff0cd90bce37082f2801b1bac006454b8db6152a227c6c5089d1aa6361844e8d2b1b0422743e58d520f92349c6ad07c919d635583e485e71a4c179460b8d2a0bca12bc67504ad0036305800c8c27184c00646178c2e00320c5c15703150aae14a82aa8313055c0c4418782ae)) (q (ReplayFast.packedGroup 6 0x4fc48081a303661a2c02389390a1219ec33e8b6b16ea280c4bc895712da2fb455b8962948f0e14628812a93eb034c0678285029520462a68b8d0af5034e069827713e91a8e1ab838306fe0f2436540d393ea09bc069438f8d460e3a24dc35f07e5034e48080d31022104c57480470c0e24e4614849b0cdb177c33684cd148d126e0698ae9008e204448081a3036624e412d8c29159e19f42aa865f08262ec424d812b154a1bd40de8aec83bb17240d9893912ee249c12d8acf0a1e077433d4ae9827e27d606789f502952b3e12d828093eb204406985fd0bee31322d6c5770b59204606988110c1209ac4fa4a09812630544b149f581a62824408813f0c0920464bd890113ea068a406c80d102200aa4fac1b30d1627d2504c0cf029609944fdc9fb120112260ff84890405034e06980cf14122c5c0a5826f185129262c283b0948f23a44ab81b304b62fec04c8bdf038928d619e83d49413034c49c449b8126049461040d384d604fc45a890101a6314c4be40d3827e24045048a29008e03cc45a88e9099a02ec0d9897d12ae085404c86490c9a197c31986650386034c0ed815900de126c0bc81a6941309ac50441f3817607cc10a4a09941204fc6264a0984d6068c09f8a08941f098c5374a0992f624044be88b504c606cc10a86490cbe2e244fa4a07835206c40308bac93f725f44bc8927116a163c05d8ab093eb0cdc4ab466d881e13b42ef41dd8cc60772032c0650235075e5b5866d03ae166a24dc8cf0322076a151c4b10a69068e02388e8833b0a8c03c40b7833a2bea03acb6f0429011e03a8413008e177c27784f314f6126c52740478936033c0038075008e02dc27c8bd8816f126c067814b04ee27d403a85750aee104c0d181fb025602ac15880cf0936052c0238165031a06e4303813902762bc458f8ad115c62b24480814f051a058401a805501ca02da0d1c49b019e1b1403a89fb0bb2068c6148b1693f701d44fa849b13f510ce2198b8293f728a406789f994f6052a4fac075008e059462b49ed8d2e18cc18480d505e22f0a16fc41f05bd148e2918a06808f033c24d814b008e27a613782488cb7196c5778af9150d196e6228199033e2ba2246c2750c0d069615b83a8808f011c24d860e8347126c49c40478936033c36280cf0936052c50482770272011c53d410d81a229fa023c0cf0936052c0968075082613bc4f681cd039e30342ef8c2902b205bc04981250aaa15dc1418ad9159e011c33f80e51612174408689e913ea27e44fd83670b1e170a086c2830d02196c507817900d6061c5de81a503462c2c2468b1505ae0e340864a0f85061a043198af701b215140cc8b0e93db27b451a8a0f02f617cc5238a49046e30e2504c075082613cc5148c5b141207fa62dc1fd039204aa24dcc17093531660b281cc982f05941228c1698af13bc0e64c5595122bfc0c88af0988b29d40c98a7889370a1424d40478562011c02081ca8937099c24d4a6d82da3112250c4a10a59281e2938bd080eb01d4133860f84e6293a048c09f012101d603a828518aa126e132860f02f2061c0338a070936099413488cf14da2402307cc5504ca183c4934c1d89c23074236460f919e0a243074c5582ca305a61bc421186e2eca504c1250395183e5048900816f02dc3074c3198622a22628c03701010f9e1f383eb066129b66288a6c986715142604ac185ea0cc2536ca6d186606845604c5396da25da628c0bb1169310e6218a7c989f0174040801180220332626c90112ee22d45b6897c9897107c501810b186d3126178830883372c0c53e819b15d501d603a8938988b00dc0e54c1783fe04945c24abf954e2a140688abe96db143c10a8b6d176501d613c8074980b10745c34a4f819e052a361c6a10d8501d6067800700e908ce05581ca80eb25ec03a823304ba2ff4120816503fe040456385550ba6153c20083ff099a293c5ecc0af141508ce614807504ba09fc33e8b7504ba25e45f68963081a2f6408089570802174c2aa8c0480eb31142f088cf0466033c3018c170112252403a8a88982f240412e82810cfa2dd433d8b6b16de085460b4c15881a305260bc979116a2b6c5f6843112da258c08b82b7182d3116119827112f908ce1248232984701a43674233984608cc6224c47977a01ac0c28069075931164678901124e05ec2f089790c06163c5818bbd1691310e53b8193153d308e0678c228467249c11988ce988301d44a44c3f867a022261ec25d0ba507ce28781f29877177c0fc81cc98732bdc2c78bbd162930c655580d11591075e0eb85e2984330c40df4a0b82ca074a502ca1d04b6197c61045098502142412d8a0a8a130a0c140823504b628120efcbfb17be28720dbcb83011503d60db850903bd03ce27682dc800703d400180f2986f2db40994399873230d61f483f10631308633e82808427048c5b786630426166a10ac4211665077610a81dc8c3f187c06b46858dde1bec5fc8684983702bc60d4255819230820ebc25503ae086a32ac0cb0ca92f2607e8bc898672ae40338af6986305640ff4c0f8176303a554c099155130be2068b82985b15ec1014c2b81ee03f40154c2992f208d44934c2796e20a02612cb710269308e608897c97fb2ff437d4c21818a00aa1fac3f51705307e080840d025607241034c1d85f2132a109c1db0426) (ReplayFast.packedGroup 6 0x10415642e1930e0f0c4a84013802610d4144814a85a30c5c52c42c985c2214a103c2c9040e0b4416b8b188a7309741c94207963a0b2c591401380262e9421a833d040e310461c83d4840f004c5d28435040e30e46204207827e0cf419b8013174a26641038545167a14e24f7c3f7119527a65478a95153526660098435174a180c277841318750b265438a8105922a0a009c435174a31142a180128da32fc421e4653965e1ac22bac4190bc9023e1378bbc802704fc2ba801316aa2e9421a86030a8a06c429e84310826177c0fe827304de023a312c6d1066115d62a2833d066e004c21a83d5040e15d22dac41904b60e4a2bacba50a7309cc29c88c715f6065c1378c468a732c9c5868a851636068416b89ef13e627c41fb84190b6a2fca28dc41907250d861fc81f987ee254a0c5c43f00430c2c1414013886a2e94218813f0c06104c2ef81f90ade15d45c180130a72146c31281ab13d1004e5aa8431066e08b45d28435027e180c20985df03f607e409580190a8a0cf41ea801300420cc41f8826f049206ac1398653074e172c21f86bd0c4226641418930804310c418d8361057a062a009c021002602c20c5c26f0492062c0d54c5382aa0732628c4130bbd31360aa81ca988b150c2538c41827e180a2b8c57110a503ee1ad80fa987313bc2534b55851230e25a8c41908792d2e5a58b5105962d5261cc435185b04ec0a54b8996962a3c54ac2c915292d2e16882d716952cfe1fd83f710490b861de8856855730ac5c442a985ae247a103c2e105520aac2438206960324d41da893695cb25a41da8972939f0fec1fb896893872b9459f8219160120ae41583b9077e270a415c9c7076a273a411c3f9179d207641183b9077e2072411c823076a20aa614cbd10bbd224620c8bf28407080c100815518550d86301889108260d842ef48918c06104c1f941a782aa069a2b8c3c310bd07862b881e08ff70fec1fc88908d831b0442f47f38ff60f0c1df87f28ff71fec1de88229843009c08d41a782ae069a52cc48314b1191e3238132838f106c0e3813295f72bec1dc83bf12c1231e46383c311a52bee4b883b512cd29fe1248200832f065c57b8afb034229e20cbcc21150e065c53f4c21833206545874c098ab6173a4e0c3fb07f227025f6c25b04ba1efa520c3fb187905ae1fd83f91481023e0d881af02d601ac19883eb011e04aa5efc45d08a215ea5ecc8b9077e22c25e4c25d181230f25e1cbed04ba09f24dbc41b17cd26665938a8505a22c823c5c78f0f160e843cb486b936e21ac4d98bb91331294e1fd83f907ee294a5d8c0a502952e9613b85f9174710d45c6c34502952e26095802b07d203aa5aec0ab03a52d2649a83bf12792d1e47683b911cd2c4e1f883308b97172c4b883b712992c46101854d091312246164af98d3610fa30fc61f050527ee20583a50bb516ee0f28a088abf27ec135855e836f104c0db405d8d9216ec236401180ba0044041406980d22eb24fdc0cf15f2052a032c9fb00c908ce0b3823295f309dc2af4aef881a0df24fdc021003603322a8cb830aa20fca2ddc5bb004a0332379c231168d03fe20680ab01fd1a3e09586f303951706216868e83e3097c0dd81f103da17024fac4d513e91b8e0ec8afe8abf1b8c4fd804704f2157c4894aed848e2c5a362c0cf0d8907d612c81f493f727ec13c80cf029627ec13c8b17008e09bc1234ae9819e09e40a5430d84ba0c3255cc115057e01b2500c25d0ba9075e5b581d707c62802552c40d0c3129f62c68b6293f724e413389fa941306cc12f825693f7099409f89fa93eb15742a746fb89e23032292c4290a491b8e5748a4f04ce3132364c023003a0332286c50d095a14ca344c22f04fd19b612c861083af07940eb463982aa055c0d4463588a214b20ebc5c90b1e075a2b4c5690cf5184611d827e8bc719ec5b58ada8abf178c49c45598a9a169a227c5590abe113a307c54d1796169a2f1c23b12f115ae589856b1621170631c86fb0a9d15ae2408ba48ad32dbc5f1421d8216107c10e8b5d026514a60e781cd007e1b8a1bdc29b052a0dea226c56b089a15a2086caa5021a2ae2292c331056e0d4a289c4c90661142601c81a68033006400780b08a0316a45a444b5884204ca253c5770816177a23ac97912c60f044a444638d42129a204c19714f90c0e13b8602854b118c22d85aa842f0a945d14047842e183c023421784ce011a0efc2f90c310776344854e837f1494294846c834710842eb82170265058e2048610808f033c284814b04ee011a069c6350505011e0678509029609bc48085090a02104c069822d0346011c30381dc808f140420981df008e150c2ef404783462404069822d0a021424023893917f619fc2e8867d0cbe19ec5b5825b0a5e06cc124818d082607ac2aa857703f604ac0498a05037e11d4017816306061b244bc892712fa258c2c785c30bc617041e085130969077e48081a30a12140420980d3045a077651484f3099a07ec095809303be24e2023c901034614242808413008e034c116893912fa2fec0ee86810c6619b420981fb0256024c06c4509850a034a280c97b13ea04fc0698509048208b40f5850115da0a0c33e868116ea18cc4bc88cf17da310450480d895db27d4574c13f127114264fa82770a111a2e2088bc88a1325ec4be892713ea))) (q (q (ReplayFast.packedGroup 6 0x1ebc3da87bd0ab616842e74017864e1dac0148b3f023a1c4400b411d887a0da420d8790802f1acc5ba846508ae13f400b8025023a1c744018333028602c45548818823b28c4131882114de20d2014c699005210345c183270a560c9c3b582ef082a10f43598b75067a10a42f683d3059900a634c840d17060c9c3b5846508ae0a5c014801f002e009402b84ff0bba177c0a280b1027e04ac214811d06ee1d942d282d908ca115c27f882910161edc26b8b288d5b163461d4699881a2e0c193833308520f4c1668c608a571dac20a852a8bdf310c0c8819f160d14ae397877315321e0222dc6cd08b502de356852b031e02da112c225174d17b63d787f10742200a2d0c333028514ee30685d4864f111c3dd4127864e1dac1a081268a572bdc0c98b0e87eb040c0954327824e1b3414b82950a760c9c19e834507ea201a193c505064e049c29e8537044e28a4177445b867a201a1facc65040d0c9e19b8126861b10142ee414388b620dc3e084d71031049e0a1826b028627a4186814b028610bc5c1840d13d2049c19f83d4861b09dc0a1429b974210fa0a1c127088e050c193829b152e0d4a14dc3330ed60c9c09383b30a0a10fc35886b316d62dd454d876b07ea119422b84fb061a2e0c09481cf0f8a10642f34143864e049c2828339067e0d0c3b583b308ca115c06f852b028610fc2d084fb039e0a6a2d0cb8308160f52295c3f507661dac21f86b316ea14ac41c87ef10362a6c63788428a57089c3b54369887e10f41df841b0f29049e3dd876b0a0a049c1938a9b152e0bbc1138786861b089c42142ff8832106c3cc429b8d621acc5b58b750f162ecc3e28842824f049c0a2813f0f761dac22b82970052007c234829b064e14ac5c18a9715360fd4206857b0f1e106c21e86b116de0c3417f85a10db50bfe3dd83530ed60b341b4871b0bda1c7417f871686d3119422b84fb0f761dac2f78369106a20a417f88128bdf20bc60787d086d31eec3b58a930f9e1f2c34c430d8f9a1e4c38a41278f761dac282845708d20a542f7832717062a5c54d840d024e1d242bd830d16a60da43c6430d8dea20d440b830d10791e4e54988248bdf17bc54d86088f1f119422b84fb0f761dac3c987950f1e1e5c3c884d30d310dee206837a8d330efc34c471b8ffe0cfc38d45a18b420ea23e5c7cb09a61f42637c25d0ccd30be12e8320814f0a6414a80a708220c642668a8696430cfc1e74a8d885e30ba3a7c2cd067e1d3a3f2c3fb04ba2b4a3e4c3fb04ba15fa3c6c7e510491c461628a8c8deb0efc3ae46cd868a0a5c00f8299004a10bc290833104ee09d406642ef87f60fe440c40578bfa13cc51484ef08260514590812b0dea04fc597845f003e1b34133826500ae1c441778385097a281a388c5fd09e605142098b2102562a6c1bb842907a1015e54d841500ae21fc16640578e221ebc3f8878d00ae1f22366c5fd09e6104c0a28b210d9a04aa177c54105dd1b3622b84690d9a0b3419e874e98db02940e74a8d87aa0b32278c299052a13c45464c6b885e2a6a634c40b171317f455e4b818bfa0f6a2d9c27f170216ca5a6c411014e04aa5a5c0a517092c8600b8025165e17f405884ef14512bbe14a829b15dd178e12c85e30c2108760f282310b22087254dc41317051f963f28b2700112a46082858507592a3620880af06312a063598a3d96ea16e24f4c40714791f1640d83a10f891eee19d87b1859a1d3a22dc45b102613743dd445b89a613543d842d988b62c82166c2cd01c2005c162801f01060b32167caf90df10b3614a8297059a0b3c162845f08ae12fc14a8297059a0b3c2a282ca859f2d2c16782d905aa2d32166ca81151a151416689e8951b0a5414b82ca859b0a5c14a8a8d058e0b3454849e9852e0a544f44a9788222e0a540c45708be0b145408295052e2e2425f8a9a9503115c22f82c5052e2a0416382d3097e2a5a540c29515011b6e14b829b0db52a3654682d3152d07f60fe81d28c8f106c3234c67988a10fa632c01f002e020a631c15102a6095a2d0c5a102353186199874e8bdb0ccc38945a588be11a42f685a48ecb1de41dc876498bf1d741df8778947b109c5c1445b96560e3456e445188a2116c27f4a3184c613541fd85d48c6b131c31a84fa943f19ac5188a1f046228f2018c2d7006131762698a86988b0c2c13f4bf187f62fc2620c3bf07ee2fda5f3c50f044d2a4e05d8a9295a7106c1c94a9984c613545434a9388360fec5f34a77846a09fa165c2cb15262a620cdc19b032a063c53b4a93969e0b545ab42cb95262a741658b5295270b1c1678a9286d32d841b48ad29877106c21e82250bad2fce4b28977077a252a368c4190da12d962698b6496f7100c1e38b7a8ad315a41414bf184ba2fdc44886b30d7a2dd431085b1987a16c413f42ff877e156c20085c706aa105c5d386b10d6618f45ba836b0ba611f412882ff07c92f1612e84d516ee2b3a5d0c5310c3a1ada5aac23b00412cbe2fe80f2964f2be43414b23887e0c2c3084b1d844a10fa58cc235004300845594b13882e0ee421d4a958c420a0a271c41309c51a4e12e8692951f10845e24a8787f62e82542c3450025194e20c865308751afe1e186be9507106420d841713a5296605d8bc693e7106420d887293e310a41d443ed87da2c4a323c647087926661bf837d0af2) (ReplayFast.packedGroup 6 0x1cc079822d0eea07ec1a38bfb0cf62dac1dd83cd0eb22f0c3be43cd8bea13ca1ddc7830b1e175c390434788ce11643ed8bc30fbe13cc2ef85fb066a13fa10bc14101e7033c37a814b04ee08b4141867b16d61cfc389878280271dd4176873f019e085c3228155040a15541a38611034e08b437a8015003a008c209812b012602c41dd858f01e6050413b8273008e1f0c3e98a05099a0ccc51480830026100a079c14b0f0617d4079833308050eee2e186e90505085e0d3822d0c220bb426f87df0f7e2fec33f85d10c8a20ec1dd8347019e1bd40ab8015003a05540118c15040a02c42aa85c30b8a16442c784ab105a21040d5835704ee020c10b83cd0295137e3ba861104ba191417681a7045a055426f87ad18160a0c3ec867d16ea08142aa8c3d0a9e0fec36f834d008d137e308825d0c8a055453b867d16ea1cac1d08753040a155461e854f07f6137c1a687668777116423581550af608121a3c64505da1bd41a383bb0682033c32284030dea0bb41a3833b0775100e230845902ae005400e8155010612fc0d543bb8766033c230846b0296011c13b881d0fe6169c09c86b8868f18443228155068e011c10285550aee1df41fd8bc8868f100c1d98459002a0d1c1dd835706fa2adc15643bb8ec21dd41dd874a868f19140678015004630541a380b08c8b0bb40d386f5048d0bb617686118dea1d12176c1a704de08b4138826d0c8a2fec33d8b6f0e421e0c10a8730858b2d9c30841a7858a069c31c82ed0e951b9e209812a858b069c00a801d058a1b9a388c41b04c6317237ac26b0f0611ac135826508c2169c38886f504ce1c5412287270e2e163c3ba471782ae2bf40bd87308e2b11ac135826508c2169c388826902ae1c54107c717041a083c56c420d8432083457b4717962a08345704715803a3082388c2650e7d1bd613487210dea09ac3c146f58e22099438a873f0e6e172409186f48e2b10840ab87010c9204d405985e705121c3a389c77517261d9a388c2670e611c3e282811c8deb0794504872a86a30f0c5e74087802a0074043835101011b7e3ef84d50fb91b6e0ab8155154629ac0c88aa08d9b055457846c789f6314a312c3650c491a7e30385dc8d331dd439b855d0ef9195661282828c8b09c4137826d0f861e243d480bb0ad1137e3b784d50ef9132e26f85dd07d6132a306c59f042117b65f0813289f313e460645b9984e2cca2d2c577183e129a2d0c3b7087d14ee1fc8ad28a570fe426e84e08a4716e428ecb9b174d13f620b820289e30d7c08883aa89d3167c2ce82fe89c7106c59944e184ba2ddc140449f85ea13e436f80af066608f45ca448788320fdc30685b888ef0adc4f84439876a0d5421c869f06dd031e04f80c71751084621585f0841b08441068afc841f2b841078ad488db12742ee84c7011511a6263849f05fd080e1fb843a8083010416882b1090e177a00bc0170405119600b8c1c88bf005c61442ab802e0aaa22dc01713f5115e00b8c2a837f005c0df4433802e148a217c0170a39105600b865484ab005c12a43d3802e2f6a1e7c01709c10e9600b84e286f7005c5eb4369802e13a2193c01717a103e600b80f8861f005c1d2408b802e022a17fc01708d900ae00b802a85df0fec20c853a85b30fec5f3402f805e1b1a14cc6210d110a5e095837d06fe0104243830f05590a560048b710429028e15e86ce813b005c051809c829f2314469823b1181049e5808938814f0964591405d87722242014c23f0505007e0a78477006a13aa00bc017064e1daa00bc0170766007c1bd8c5e803f005c1d9801f18be0404577401f802e115c23487650afa007c54d8415085a10ac02e801707660a5c3c3873b0e4a096413f80a70cf5005e00b8749024e1e1c01482770f021f943924029824e10d4014801708261e1c219814a824f1de45f88781153610c421a80170052052a066cb27159d030e20c83fb185d029e5b78b6b08822a442f240298e9e0c9c3b58029153610a419f83d28053029c0148a8d0185029e21880a68187030c1d9874e8187005c19c82ef0e920bfc617878080530d1401489e90eba00a400b846508ae11a43b5871118be030c304857b019a1fa43f587e10fda0d2c2ad84fb16ca1f8a066c2770f021f2439240c398d600a61938029153610a4590874e814f049c14b829901860cc2014c02900bb005c3a44029827a1dac3b982ff0f02097462e80a70ead009621385f0803f005c3a4877904761cea00bc145027e007c02e80290e32005c193876b05320a5420880af0c8a0c6438f84f90e3a0fec1338be70e1d007e00f802505b2099c06642d9864e1dac02e871307f200a438c8127052e0a6413383310e1e10bc5f3871e859b1ac421f405d827e099c014812708ca117c22b8297053211a402e8331085e1dcc3c3872516da1cd20a1c419170d047656486e31669015e05281ca80530c9c3b58029028a04fc02b86cd05fe10f43588b6b04ce049c232845f08ae0a5c14c846900ba0cc419e842907a60b3422d87ff15b61fe202bc017064e1dac27882ee80530c9c02b4017802e104c193805708ca115c01484ff05121772014c01715360c9c014833308520f3c3d84017864e1dac00b8029167e1c4409f811d0d662dd419e87af10061ffc50787f6802f051409f8029064e1c443b58b3f023a1acc5ba80170f82)) (q (ReplayFast.packedGroup 6 0xa9c5e9441d8ec60e3e149828f083a16341c78ada88d70a3414884d30cf2199a234c1410e45119e14182350e6609b43a04461828e1c3222fc1230b92108422f87010e0e0f3c31083fd0eee1d8c3a3875b0bc62b3c14187390e5a08b42d2445f8eee2b6c3b1445b82022dea13fc25d04fd116620084d30d250e4608583910d4a194460342df8b22042c16f4457866a1d52219c25d0b6110be2168ac482d305a425d81b0882b129c2bb8c12832b2d0c54f8195160d08e611c814e879f0a441498674819715b403f811d01950e9629986d717650dee11a823112190c3648b822f1279016618686cb00b21b9a1b4c3fb14e62e4a1a7c25d17e20fec13f85b70b7a28942ba434d8832106c4e54327887e10f420c841b13b20efc4e5430f87f22d42181c4ef150a28a217fc3fb0b9610ea10ccb0504322b9a155c1e50acd01ce341869b083201ca143c5991121095626984f0842f131c289420d8902132400e4013802611a20fdc01309d106fe009846c813b004c04e41b7802610ba0cdc01308bd064e00982aa82bf004c2a841578026116a0aac01308ad04ee00981b6823b004c0df411b802610ca07cc0130829038600982548163004c1e7408b80260e92043c01306f5021600983688103004c193407f802603e2015c013061d009e009808a803b004c17f40158056004e00a801d0026063403f8081004e05540ab865b0a8a021203fc0e1004e021c009818d08c22f7403f824b016209bc0a38085045a0074138860318a2129c0fd811b0de204741418a850fcd04760708027010e004c0c6807f0496051c04286830d36085c542883081c3004c0aa815701c2196a08dc08700fe02c401382710dce180a058c0870026063403f8248810f004c0c6815702aa02dc23084591866009a03fc287004f004c0c6846108b2055c0aa815f18aa021c260402384b2146a009c1550e4e01fc0e58c5300ae004c011819b004e14fc31c828b0606052a013c72700fe05540e580230336314c230846b004e09dc1378139027609cc2d385370239009e0aa872700fe015c009846102ae0074013846b029609ac132811b0b4e2b8c59c8285041a1cfa011c1550e4e01fc02b81928027008c00981470e15008e011872700fe02c40cdc46708b202bc36340b18e4e313403f40238e4e01fc0aa81470396055c00a801d02aa008c1a7834d010602c40d58541039906460cd8b0315e6064454544f188021382276c5ef18862bac0cc8af489d7106c2dc44df876a0c82265ca2515b512f60828a4888cb0fec270417f86ae0f1c1d540cb82fe032c0f1424d8be6132a0f8c42d09e106f60de81f084170934105442f885e1192201c25f13e90bb60648ab885bb0d5c1e48476858b0fe446482c5119a2adc4f742c591a6088446b8ab30d622dbc2718275117d088656d87050d362aca0fac1050d9d069e622843a8327004c385415f82ae1b3457f81931661021623084590981004e042801302aa057c134826718ae0bb20c7c4191585057e0c7827304de04e409d81a7010a119c230852d02be11ac30385a7023b055c57f8ae31672047410c87c6834f004c2778c52834b0fe4068c259072502161358277031d004e37a8013019e005401180b1066e033c0af814b019e005401180130162057c18a8a7b05b9004e06881a5034e0cdc19980cf08ce118400a801d04ee09cc09d852d0026021416241a7834e06940af8a7a834f0cdc06841a583ea063e0af8a4e821b0d5c0d240d1819e005400e80130102104c09580130dea057c067815702aa069c0a582770276088436d8ab501a229e453a818f021908863d287a10f361e8c3d3825b07f2146a0d3c6f50d8a057e1a0815e821b033c00e8013070a04320afc221080609cc1368275034e0a0c33d8b6b02bd0f2e1e586b882bf1e0c390815f0bad100e0a080cf0d920bb42fa87310e4202ec56442ed8ede1e0c3988b6d0e410b160ab8155023a31543ce427d84b20b12111c1fb048d08860a48744821b092408641f582aa072c37a41e789c602ec02841a78eea08b411a823f034e1e7a0afc7750b1e1cfa0aec5850b05053612e827d0ba504d612e823b04fa1a1a079cb9b162501fe07981470ece03cc09e87210eea1bd4079840300fe069c1238223044209c4136874505da08b413f867b16de110420d813500aa1a0c34d867d0cd22dac2aa814d097a1d4c5a680ed0e6e1cac38487830e6207d40fb85e50bce161c2c580bd03ce057c0ae851109d512f61fc843b16260ecc1e18761075a0adc3a544038dea1d1407981a700fe07ec5a681470aaa08b400a801d004e008c2018bed097a1ee441985b3101912f613f867d16ea29043be4403834e01fc0798147027a08b42bb840304b61caa201c27f0d061a6c3ba82178ece1d64390841b174d01fe10b807e868f18245d2860280ff184400981a7045a1bd439587210e16096c13f867d0d062dd434d84df045a051c3b3841b068e104c2ef807f0876080c1fc87590ea6100c276860680ff1d9c3ba815702aa0f0c1df874b0eb201fc20181ab097a181a1a3c3470ee9137e395825b0eea09fc33e8b75028e13cc3b383478efa0fec5e18c3d0eb20d1c34c440384e20d1c12343bb87f610ea1a3c15502020812176c25904b61eaa10bc13d01e7004c385407387f610f2009c1a705da191430880130e561bd406782170202) (q (ReplayFast.packedGroup 6 0x8d414186810c3a0a8c19d89b888f7216423d84a389462db447f44a3828222ca23dc37f0bea25d218bc96d062e0cdc23d448384b60c8223dc483126e11ec24f86bd0c422b3c473448386fe0c5c23d893710b2120c24fc30f12a9120e27786b70d7a18cc3108483012625c4336891101b201bc181448392e219b41418911047e282c466447b982225d223cc0ab002900c625685170ae600c2182c30513a50c5e4b6814b04e60c5a235c6bd0c422b3a18bc93710b211ac4b788ff11ce06cc12d8acf0cfa1a0c32f869b038a10fc18b8954838b026426b81c488d7001c235446f89ea139400e446b92da304449b837f12de181c23683db08d511b657d83d1165911ae27c846b143228445068419034911ae235825912ea1064153446b945a28ac22cc3f917cd115e25784d10a690a6612c8298874b12c41d240d781ae14d4259800109620672227c4e316de1ac421bc41b1801109628783a488130fec21e8b9b074106860d084088847106c31184e286ff0dfc4b9440789ae28121bfc2d106fe101c19a8954883b108412a840104ba13845e4828109b2133c33d8b6b0bca2ecc249854900b1101e20084e109a60d044b740598a2a19cc1c8401f80b2007a0cec05903390f3e02c844e875f016430b400d80b20032005c05900150e4602c8694871f0164354438980b20eba1c0c0590c250dfe1688149126d01460288be286d7112c2238b52862302ec06a862f0c622dbc34b8a4516650b464b6831105a225cc49b825d07f609dc28d897481230bec048434f8132281218bc3330b950c4609f82d08617098462e42d185a2052a17fc25d09d50b46168826b12e90b464b6885905a2099c17f83fb060a23fc5b6896e860b26845f389cc85a3099c16842ff93a2285c5b68a6085a321644b988b311fe01d420c86b1067a0bfa15dc6cb07010ad62098b888563024c37342a796d22e1a148c51d14dd0a36185834e84fb08d414141a38b92048c5b78b6b0346166a039c073001109361ae8552847b1464126410d85f20fca053c0a50255016602c80a70ed102b624b81150981029e053810d05610116022823d05a21b9a050c0a1015a00520aec5eb037d045623d847918a10436146877f0eee029c146811508be04341d9873902ba1c8c09f874704fa1c8c20c85e5172616143a084570b81057605383c30e9a0d5c20c85c90766048c55b875507f20f3c380815c822b1ddc1dc8762821b0ecc3bf87850eee0f0c1dc874d0ec610ac135845f0e8e1ce422c8259022a1c8c20d85ed020a043208ac785081a10ac1ab83f307660bec08a82b7085d04562068115010e01fc153428d851a0a443c282770e450ac63ad83bf0eed0a4e2ae814c8523106c2e383fb02460a4414983e5175d0a3e15d842e82bb05742f2428d88320fec2e38293052210f435886bd07ca18840918723027e00243a340a7871e109405383fb05260a442e48419092209442118723027e0e4c3a341a7881a0d5c1bf40a78712029c3b140cd965e052a053c38f084a029c09f87230b92033455b842307ee1d6a066c7550b920fe421140a78efe0e3c21280a70e8e033455b843f01da1acc35e863d0c42069c24f82b0834f0a3414983f706d9011602282b516fe3142066c4190b9201641468293051e0a443aa83f9086e1ac435983e50d2e0c142668c5108de29a453383770c81029e3a38425071e029c55b8c1b0dce104c20c85c9051a0a4c14880cd0876124435986bd0c7a18840d38c510aaa0dac15841a7851a0a3c18b831114d20cbc53340a7871e109420c85c905260a4405384070721029e212845f034e0fe440a80a70fa9069e1c784250832069c22c8776819b0fdc20e8c1b019a1eca234c2bf0d9d117e1ab840d08be15dc2538101182a1b2c1c142d185a23142196c32d07610e3e02c838f0ed1119e1e4858288c31b9c20986a318a10e3e3bb838f04d61e121c7c38f0e8d0cae19583b088bf104c1ab857702020dfe1e4837e871f0e3c3c2445984761ce21c7c18b046a0e3a22bc1170e45109602c876888470a4c14881230836124207bc35f022203dc075441d80b2101c40f83fd101d101e1fb83f910110f1e0808b4d02950e3e138874087130e241c7878487230e4c1288490871f01643b4841705260a3c13b872304e20e443a04389871e1dda0d3c293052210ec0d386b104a609441f240f387f603cc34342b1959e1eca020c41300821b9c022846f0562120c628421f82f6087a02cc14900b10de637288810dcd0b6e15f808280b301643a3417f884605fa106c3890bad016622b805906821dc202cc05905b60ff41bc82db07fa1d6c02c846902461084106877f04f2118422f877716da10941ab8c030cf6119a1bcc3b30eb60f1c20e877685b701642e48291052611a4210812307ca0f3c3808bb50cf6119c3bb420d85260a4422c405988d61dfc1bc82fd04f208343c283cd04e215dc12385f506760a3402c87410e7208bc59d420d851a0a4c1478291041a20fc41384b107fa0f0416d86910d2e18f4182836b099a0e8e2aa8c50841b101c19d828d051e0f342fa8271047a28a45a78323004a128c2a685ab041a0e8a1bcc46b06762014400833b0bea101c2ee84cd04e21f5c1e68279051a0a442368305060e0ff404987f50dce30541bc82230cd62cea236c69d0c420a0c11a87fc88d70974200846a854f) (ReplayFast.packedGroup 6 0x1c600780490d1610d40a580f701c1012621a814b001e03dc2168071010e0124092809f015609cc00a80e1057e09bc06284a30ade04dc047816502e6045a09bc3d517aa0ea437e83ec818b09bc15f842d026e09240b28205018a20445ea413789122c441ae83b0818b09bc15f842d040a07fc40882490d9e0ec403d835d05da15ec19e84530941023e0ff824900f601b40c0846f039901260438071086a052c00780f7011e057c07080c502da04dc02483d4826f10b4137813682bf10b4139812b0dce09bc5d4813707aa19041f3833d022104de09583e90dce0ea41d582bf1022064c0b68204811f021c03884350296003c07b80fd04e604dc1ea80e104de2ea40aa82eb05da072c0b2808f030e2d14051414f8ab60dba09bc4350296003c07b80fd01c210d40a5842d010e003c1378ba902aa0afc1d683a907da0d7437e41118c6a073a024c2eb05c60122043c4350272052a038c4350296003c07b842d06ae103407f826f0202117c60a8093013e021c00a827300e20ecc1e483f305e2038415f8bd50b0a0244448843f0d661ad434b85d1022201b40448165040a07fc0e68555045a13342e1830914b5044604784a502ca1564102409187f60fe44ae407186ae0a3c4cc400f801e10d40a5812d012201c408881371732261c4c4891b12d608ec5e141378c82052c21684a3026e144c1d8413789462f2c1ea835d08de045e514833d0c0d04460078435029601c4239812d02222e6421f86bd0c4200244c44111801e10d40a58071012209bc21a84a3179610b430781f107560eb41ae82bf0b0211bc0a7817116b901c6048812d02220ecc21f86bd0c4201c45cc4111881a0d5c2178477057e186417d807f052d024608b8137012203fc09684ad1731040e1f4835f07e901c64c3866d1235007621f863701b1003e21a814b001e10440578c1b09f20cdc3028103003a2adc21a833307a9007617a842d093610b400e8ab705ea0384038803900860c64199832509ee139c1d682cb02be125c2d184a5048e287c27681ad118e2d0200ecab705ea0fcc1ae835f00e20c6427b84e7003a0af4560849d0759040e55b82f5085a044409b810300e20ccc01c8365072e2b041658505044e0fec1fb8a4c81d704dc17b8086801f03ac1fd83f912ba003c07f840d06ae10d40a5842d07e60bec17c8087094600ac15e842f07620ecc2c28b1d0ae903ae00780ff086a052c0758111044903ae00780ff081a0d5c21a814b085a0fcc17d8189057e03ac00a418986ae10b4284842e81d701fc075400f86c2003a0b3c0390dcd053e0818015013e1b9a007c435029608e4007826f1692091c0f3847b093d003e11c8b49086a052c21684a304e6059c616826f0c1e003c1828448801f003c2518bcb0312092c05586e7070a010c5c78191029e2c5a0b3c435094610b4137860f02ce0c161af8111086607c20b3c43509460c14137860f048e2f2c1398167089311a42828652860b104c21684eb06be0c7c1f9423984721124182423989e208e412584350946144427785288a23181c58b44f1886a128c0a5842d09e20d7c08885110c8207c4289c26f0c1d14464f8850987620ecc2c2889089e310d40a582730a1113ae25186ed1796104c07084f109d6181c0134509886a128c5e58419044e10f428286b116d615d42c284f104de091c2348167801e02ac0b38bad0a121b9a234c1030dce027c00a808708d113c62518413085a04dc07084eb0c0e28a427a858106ba0cb2275c4ef0156059c0e944e987da27c2270c43506a5136612c868888f3027c23c44d189ea1602267c4ef039d11ce4c383bf12d50da61fb8368886719041d8427f885227c434683a6801710cc5b585d716de11045208a0104fe15242398bf9001512be0378a84895b25ac497891b130e0efc117825918cd128e2798c5109de181a0f3c4350c06091c511845503cd127e5258a53179e28da23dc1eb086a1734243860308aa079c5214305860a2462224ca5300450dae1fb83f913750da61fc8a54860b097428d42bb90ce21a41b4886e844b0384048c091010d079e1128a3903ce289a112c419044a28cc50d8523146d089620c81e71726089451041e78ac21bca029c05307ae0c42078c0d704ce0aec06b80f10126052442c81e712d903c61bf86e701ae0c142fe84f3029203c42098b8912da0dfc06b85fd165e21645558b2d168e02644aa401b8036003c0814317972624920f3c1e711650c161bf80d708260dac2ee885902920c5c37382bb0892157c1338304889309ac06b436b8512035a182c3150609079e0f388fe86c714141f6431781ae052415d837f04d609941448285023e13cc2d480f116722c5c57186bb16590c161828a83062e0d8a182c9bd07f20c121b1c49f087a0fe452b43178d622dbc27188fe857704fc06bc0d706820c5a06bc317066a0dfc18b893701ae255415d897106c60cec4a3436384ea25d41b1836b07b6258215dc955067609d44ba897105760dae0a088b3122219b433d8b6b0bae163c136892486c70d8c14e83c100820daa15dc2bb128e01044b083c1053a0daa15dc4a70aee305408084490575035e4b7895510b20c5c251837f062e24dc42c847b12ea25c420285dd099a09dc13884ad11fe1d7c49280bb046a195414183d70cf61a041888b6f0c66187404a8097025e041c06b44ad935a))))) (q (q (q (ReplayFast.packedGroup 6 0x10d455b835280370054007829f04ca04fc0328c170852004c07481710236104c279832d1796009a00ac00f053e305c06282b70852099409f826b0466006c1ab83c9081a0e9c0ef808f037e01a4173801517a5023e1ab82b708520f241d3840d0666023c09281b680f70a14007401b801e0a7c60b80c5056e099400980e902e2046c2798bcb0ab214b403d801a81d3217c22a861b166d031614f84e117d6004c0078c17156e15c421a83d510be115406240ab90da21945f3887280fb22744388bb5113d01ee21483e70d9e0bac312403d822a12fa009c00f04ce004c19b80130666004c17a8429053e003c21a8163082202bc1ea83f3165a05cc13581cf17e613340c78472802b01ec1758bab0341004e0078265002a0624009803d01121b0c15b8c4f0dd613a201ec00f053e10d40c4807d056a00f419e831f020500f621a8189001e01f415a8015053e0994033842904d60cf40f8803d0a82044424c849717aa041409b407d801e0994214818904d609e403e806509c20b7415b8361064e0c7c3588239151e081203ec4350312003c14f801304d6099400a8067186214941a9812502520fc418d807d007a07c203ec2e905ca13a4596837d020a0a3a01ec285010d00560078c17007a0cf400a401b945213cc15b826504d601a417483c90c1e1b3c00d81c9030901a615b842909d2160c114813b09720a140d74015807a003c14f8265031209ac00a806508520b7418f8069082605c41f9406994a606040554015886a0624007829f002609ac132803d0a4a0adc1f883eb05f60be403484f302d201ec03e82e705d60054274858301d22f4c3074169945230c40e4816905d2061614281b082d30adc21484e90b0608a409d84b9035501a615b816900f601f4175801509d203a40348b2c82d330c40928069165a0f2452980ab842e29640cd4069856e0ecc2748583020a023c147403d801e099421a818904d6138415a803d00ca10a4192831f17aa2a942c28a530302066201ec189001e138415a829f04ca004c135806908c600f4035831b154a294c0c28181042d01a615a826b186204940348bb708f20afc01ec4e9007a1b3a034cc31025204940558429056a09941358435020a0d941f68331032a2cb41ea828502d20ab41c1857d08ba01a409b419587660a5c1474137826e0244387824d0472079c1a888f482ab084459640138652004a09bc09104950446261847f0399004e009800f056a0a7c09f8435067a0c74081caa514a60f540aa4013801e0a7c09f834d0ce2004c30a84950a5a131c0e68a290205004e1a6839b0ce2003c14f85050026044409b8a2903920f4c09f8285016e0b140ca4137801e09941a680130736003c09f86fd00ce04dc04486c3056e0bac1d64137827e0c745528137050a065a088c29f022213cc209868e82230d340884013869a0e6c338800f053e10d400981ad085228a420981c907a60bb20d6c00f027e0d3431a81cd02070594282831d154a294c0d681810846085a009c4290736099437e8671027e04442798a290dce004c0e581650b020ddc081434d84d6003a176c1ab06a60c7403d849b08f105560c08b2c82070eb41d386a106ae040a09bca5302aa04da0c0c2ed03010c662058618861b2f2c260430587f20fdc52842f7930e24145f3897e85db0efc5ec842311f9079e4828423117106065ec8423120905560f3818102a907c616281f083cf0b140f3815505ee108c4ee82ed13c90bde4c5899305db134c60442c587f20b144c542cb91a222fc0a188d6826f278c211899080c7018c21481a105c60d7409b403d8766161401e403986ae00e41718082807b10fc35886b316de2dac5ba82ca807300f401c837c85c7017c0318ac485970b2c16dc8a50bae2422165c4e3138222444ed89ab1776276214fc289001d0a3e2398bd904fe0d8c61b401b827e006c373422588f204940898bb68333085c211889111790656112822713cd021e0ca808715160664581424d8c8e2672125c227047322f42118908844b108c1128994830b108c11288bc80cf01ac0338b45030a2ef461142258e1e089a10bc8fd11e62424243890684232a2458f829f15a1073e47e83bd11f106de0db81cf042e13ea102cb99114a2f9c45b41f1917e108c45041e793c2108c4c741b7839e12140e541ad94a6089c45e41a787f60fe450941a188ee0b6c4f8419b94a6066c45e8b5117ce1acc4d38a3d13ad066e1a6843d0d622dbc27189cb17ce27120c4c13f001d006e00d8baa82df045c2798a290c1a139404040b18a422e943068271016208442ce81b702de15e453f418788322fbc3364181877e0b3a0b9c39903a505c61f4835d0bb613442ee416d88160d5c214810d8b3a167c237810d0056177a0afc435182105564ef898d152627da08dc4e50dda314208bc4130236149c628846f02ba093207bc42b0d9e0cc42ce859f05f211bc0cd40eb81d601c407b40b18a42140c306859d016206dc25d8546801f10d40a58277001d03de495823b121503ae038891c81c3163c42f40c58c362d82047cbd30cee069a036c06d10ad01c61bd830c80db0efc42f404987f60fdc44b400f801e01240578c1b00e20bdc0aa82bf00d9021e0d0819480db012460d800f015e01c421a814b0d1603ac17b815504de09cc60c81cb02ca021c1ea8089188e01b2043c3330091) (ReplayFast.packedGroup 6 0xed427e40b7802603c2058c5c7037902061fb843880e313bc2ef406987ee120a031c0810bb500560ef802a801f00541c3806300e202dc00781a700d1020e2698a0080d3241c48488a50832089c36889b7087a1ac435986bd16de2dd4310813300aa002a007c0c9016e031420d807100c610d447d890507f2061c21e89b7044e1b4447986b10d7a02cc282858516de18840998105016201a421a800f014a128c27780828163181c56784f3145223642b780b0819301c40318908818b01c400a88a4816f01c447b407f80fe1182058c0a308dd020e0fe86e680e301c40318015010602dc1fc83f70122256c4a9845f121e02c433640b780c601c400a8083016e106c21e86bd0c422b3c21180c5068a212205bc06300e20054041841b087a1ac45b586bd0c420bdc3368029059602dc48d8be7122902de20d843d0d7a188456780b711d62f9c47840c192d60cfc14e8950810722bc45e83f908322f9c21e88b70d7a188456780c5114501c603180151266250445583f917ce108c49d834510a1018e041807100c603043f2895c81830fe406040c5868a003a060c06300e2106c041843d0d7a188413880c1001224b2060c009050608d44c24083810601c4031895b016219b4014890f119202dc56788e2816f2d2c00740b1883619ec3418b6f0d3604cc21f8ba7020a0f0c4a982dd1285020e031807108360fe421e86bd0c422b3c04188ed050602b611a827111b9020e1fc89b7083610f43588b6f026604140598271001e10f435e8621014a020c04fc0eb0505020e08b80b680e300544578015114a018c00a8083013e22ec29588a3117222ec1fc8271115201c411a80b1178622c2038c8b900e20a4c453409f917622dc047c4d308c9020e0318015010609c41fc88a91146096c0d98acf072619f434183e107c61a6c12b843f03ca229c22f8bd88107018c00a8271085622e404186830d3610fc1d983c317b222b41ab840b021a160a041c8a904fa22e2031c8f7011e05ac00a8083002621ac20d842300c62222041c08f013e24cc04183450159020e20d8082815b05ac056409b8c5a026a056c41b087a1acc5ba893f1276134c18585cf121a029460a89350ab624f204fc0151155023e00a8435029609c4215808f0a4217cc11e85030c1a04ea047c015011e22ac49d841b1266237c60084d70d6e187429a833f126212c449e408f802a023c1fc8932811f22ac20d843d0d622dbc0998435011e0414215841302ba02b2047c8ab083610f43588b6f02661ad42e889b70166041421a891d127a029437380b701d6091c04786cf056e030449883c3013d023e047816d169102de373841301ee03f415f8ba9032502b619f832317a9027e15f806b00fe19044e1408f8b0a167c2ce85c308de0e8a044cbc508ca134c4714087867e252a02dc409074213741ef805a810724cc49f840911bd01ee2c786d0802b04f4137801480d316d446c4063911a102443a404f846a2e4c5b38bfa802b0054027806307f21b44033c91d0b1e24f2031c015086a30444a0404f802a24ca01dc6b313da1ada00ac0150026057c01d804f159e1a0c34d843f00c20f6c23985b5061e07e2030c0eb15d9013e47888e3061e1ac45b5803f91da2e4c46e403b812200fc2da803b12bd00fe477807311e100ee6058988806f096c424401980322f9200ac4350296005421a833d14f5009e01f8176802b10d40a584e1086a04e400a8ba5150a180c01380c906f1009e22f83d50032018c0414019806e059a00bc42906322aba00ac0150272138421a842904ee180c1928543063e2f5418c860f18a100562708545086a04e413b86030852104c12380eb09c2004c29e854318a2155400a8bd509d216142ac860f07660ddc1ba84a5087e1b9c35a80190dca17440278197161e2c2c58485c3055d005603582bf057a0e5400a85590112083c0be819713d500560d4803b035d004e0078267001e005400b818900f601841328c1718d20d5c009826b00ce212c43083fb004e0ecc2b88863108a0adc13f402790c601a4013407b8312003c00b801304d6218c03d809f0ae101ee0098015001e005c634826b0312023c132807a80c3021c0078015150a0cf40448165048a29b404180610a8a06a204fcbc11089023e19b87fa810f003c1328189001e00542fc801718d2004c43083fb00f615c44318bc1057501ee4f9843b10c61acc4488b7501c2220c43e8bbb110901a65e386e30ca5005e0098015002e10d4036833d00870f54596402790de2f3c4344017802e005461f8027150a005200bc00f002a17f41458027002e14fc62c401782ca2cf40d48061002e2f7c50382251709005e0b28b3d0352018400b809f1709009e00a85450026003c00a85fd009201b41a6886310be186c448858508aa10d41458a350b5e2d6200ac00f002a009c1328066804f0a7c00a800f00d2009c5f5804306ae102c1ed85dd050a05d405b84e1015a119a021c29f004e01a400a807b1452104c279868f09ea072409280b703fe0c3201fc03f00861b9a013c06908520a7c00a808f06ae009c1e4858300f6021c20682e3148d023e0098069053e003c036804904d609a413289f31096217421d86b115fe2dac0bd8b87110d021e0438191092e1bfa034c013002a211a032c50f0ca5006e4db80aa802b00540078265027e019400d82dd004f)) (q (ReplayFast.packedGroup 6 0x9c44c0893f0686010c496895d10c21dec13a89070176261411a828301a6187c32a867b0cfa1a040498097012a00041ee8b6f0cc6187409780f508ae14340838381075e0e3c2c481e90a96155c1e78969182a2462033c0670192255c5fe816c8193007c033834304e2032442a818304ba2484140867d16ea19ec5b78c0712aa09d447d85b907ae2f242aa895b14de04d44a9845b121d032612a80c904e224a2064c17712fe100412e823514ee2f0c0a6867b12ca15542ae8b6f122a301c22d896e810705044514067803e24e40a3893304e21aac48e893b10a2134c200827511ee0c4404982a101da24f4033890d01922d7a033cc15126a156c19d8ad7096224c200fc01f1282257c4c182551311007e0ba806712f6051c00f804310c22db41368906803f24fc00f8043828222ea00fc86112ba24b4210808311de010c04c8acf1576014433d867d0a16141c05c80b516de2dac32f8697096a175c0e18307020e165400f4083925a020c5b585d70b1e2612041c62f0cf61b4c5fa84d90506235448c822d02ca2e140e68093099a036429a806f09562cf2033c17502f6060449c81850d5624cc48e808309a610040c386d30dde11f403387050c9e12d4082818883230cec498418989a624f42ad82a3126a0b74498418796d6019e03385d6830b1aac4288b6d04da23da0c0c17b02ea09544ab81811242060c004867b16d62de44ad41818302060e0a088ae8303082442a80090cf62dac5b7825d0ea2048c2108b73096a175c5d980b9016a04142c284930a0e06044a9817f12aa2b6c4ad418187fe2f242b180090cf617245e48549071e190c30583e50716039c087417d828221120bdc17b028e24e20bdc17504aa051c4ab417592b225dc0a3885d02ea05de0a088b682eb260449d876d052a10720b9c97302e32624625892c8107312c49b896f08020974342808282db25dc4bd8c6f127105ae13b8b8c82d305140784167976230520b1c00b01e105760808c150b5a090420a409b81260c0404d413b9252050c43b409f94062b6c4d8407b8b22087a007c3010921002e00782750016257c005815d00f60fdc4a9845f121e003c09d893312b619b433d8b6b04da2e4c490407b8016256c04f807b1241057e33d8ace82bb002c4ae813b00e624ca01fc3fb1789002e0078273007e002c00788bd08320fe421e86b116d609b44548b93117104ce20c828d087904a649e8acf11d9027e136800e80af2b3c476866d11b5002e005803f84ea003a005c4350252052c094841b001e002c4a08c010d7a188456788f104da24bc26c891b014a2e145fa88d68017002c21b86b116d6175c35e86210252003c136803f159e019a005c15d086e1ac435e862102520fe40078b6b04da175c1c384350016181c033841300ae128c5148c5b013d04a60ae841b07f210d40a28013087a04a435986b71306218c47886970c661874099412982ba051420d83f9086a10f409486b082bb04ec5d1400b936e106c21e86b116de12d402a86bd0c421acc5ba86d1044e019c00589850b1e24b209dc267001d04e613688dc8267026426b830901aa14c417880b30a0a1492094c0f706a504460c181e281372e44373400d801a026a01dc0a5099d00562e485ba801f005447d803b002a003c08883f7012221544a9826b027e0d5c4af88af005604a41d9827e8253085408dcb6f0599044600a803b10aa003c211813f115d016e1678a30802b0054088811b0252026448383f900b504a608d811100760054007812910f1046e088803b00262362088c00f002a00ec08d8111026504de09f88ba82230fe4211813f022104ce08d801307f2108c09f88a28237046c43081298812106c09f88448237004c4244111977222ea07bc2b7022d02ae135890880ff22ec1d088a28087134c26b88ee802b005402180f705c2106400780fd00fe17f420585dd0bb613341fc8435087a1b4435985850d2e0442021c00f00fe17f400a80f707f210fc3598697015604fc15a8a29099a0514021811b154a0bc41848863084602644cd411b80fe003c2fe8a2907f2005421a84f30086133421f86b30d2e22442c28111954a00ac17883ef061221fc1584043886a010a055c43f0d661a5c358800f00fe17f400a80f707f210d4209813f056a28a426681450156044443d89ff0c3202646244111801e01fc2fe8a29099a0ad409f83f90826186401582f1022e0c244328099132d02ae51483d500822d4c05589090852045c60182bd06ba0212086c951077a25aa03fc01500761382015caa505f6102c0ef82bd057e00ac03f40ab933a0a744cf403b828a003a00dc951053a25aa00ac33d0222106419f8013056e03dc1fc843d0d62045c01d810d0156006c2098a2909e60604228801480770a24007401b87f20adc0888419087a1ac408b80f7067e02ac009801b0076268a08bcb6b16de10a454784b5022e175a01dc3f9083210f4214811b0076265a08dc419087a1ac45b78429151e30ec25a811787e212f200dc3f902220cfc15b80f717ce224411385850a0a006c08ac423116d006e20c843d0d622dbc00d80ab016607d425a4111867e03dc1fc800f10c609a411c403b89ae026414d85050075043609f800e82070f5459680fd8d7e25341df894481ef09ac00740e991fa0efc48240e186ae05c2064c37b1239020620b8080818b) (q (ReplayFast.packedGroup 6 0xbe19c8000804f104c5cf80268057181c514862b09e500960a881530b35007e2ae82610995006e2cc892a802b0d540a7401189ba0e8433086f6800b26142c68972800300141a08000800b00141338005027e255c008897b0802240400288b5002a216c023891304d625f410a864916ea1a1c4bc4015868a0002008c00500020ad400882670009004600888b5027e0012008c8e912f2001400080111202048c132892704620794135897d0b1e108400a87010c9219bc2f48be303b2086a008c913008e0d1442d4005800a09cc5c68000800b00041a2885b008e244c49c8259120225e411d827b0cf62dbc00288b504ee25f400881d7124d004649c897900020d1442d804712260964480823b04f619ec5b7800504de22d2002c001042a05ac4be4001802200144bb801b10b6157c00085f712fa007c09f88b4803f2db4133890080370514008c0050022216c4fc855e8023006c00280a50002104c0538011099a31440fe8c510aaa104c05380ed014a25e449c891304b208ec140867d0cd207dc0ac81d28023001400d80010826029c4bc801112260404020833f12c6255c4a483d508ea0a7458d4011800a24e44bb825900220a0200dc00512f225dc4ab88e909ae24e456780118d02187402940058292000400280111276006c4bf8275120617d44758959145209c42668929046a2fec33e865f143a02640a3885c8037004449d898311d6006c4818acf0cf62dbc03a401b802224ec4bf8141116e006c5b585d70b1e017a00dc15f11d5004600d8011126623dc46f84d7004a09dc455814710a2026400f402591ee06cc4a08141115607cc0a388508023006c00888fb11c6256c567867b004a257c2fa83cd04e228a449084cd046a281404986e704462c5a012cb6b176a060a008c01b002223b401285f504e228a446e84cd046a0a0c340861d05460cec470402591b223c40a3884916da020a008c01b080a00ac21382710bea0f3413b8a290902114427f84c7099200941f982a506ae0e7c020814709ae0cc419d8011007a081c47c834f10a500ae26b8147005624241a788628057096c140867b16d600ac04c884b176a05f2015c25b05021a0430e84d7140a2414151833b11f1006e00d88df068624cc0a082751156214404c894100a202e405a84d70e8624f401580f115b61c0438187050cbe1a5c319861d0c9e070c18380d909660a8c25a803502120672015c19105461b4c36a81170d2e00ac0218306803709d40a0802f11c6256c4af88af159e19ec5b5801a805f051c0a081d5005e23c44c388bd10c6135c12d8acf013219f4340865f0d2e18cc30e81c5060e035406c8535096614c40da80b9006100be0a0802f1172228c26b8acf0d021874151833b115900be017806300721ca433d867d0d022dbc5b5863d0c3a12d45f18adb1766175c22b810500aa035c283850b0b0a161c2c7838902fe0f2c31f88e511c2043c1fe83c1053a039c072836c80c700bc26b8acf0cf61a045b78b6b0c3a12d456d85d70546041406b85850b1e09b41e5891e805f04a4476885f0cf619f434084d701322dbc5b5865f0d2e18cc30e853503860c1c06c84b50bae123c23882d7033e122c0174039850608d409c4005800200e4031800500cd01d60a3885d042a05da033c97f11a224ec481814700ce21744c18029028219ec03a88b680c700e40008005120624ec4ac897f028e2174033898300c605dc10a8421017619342dc8ab10ad2199412782590b0a16342c7822d03b624544b7892902f205941158201022604642ec847903a1018e0a3885d080a176c2ee855509ca050445b8215084202ec324864d0c9e16e455885690c7a1994382824f04b216142c685b7045a2ecc0ed891512de14140bc81650b4a018c0ff8965057a03b41fe837109520a7425c894a80cf051c42e897f080a109c13885f5079a09dc49488b7046a02ec033864d16de199433d820b04f604c412c896f02de2452033c277116e02ec2ee84e50902303c097896f020a07ec0b785f1002e038419540058072000400288fb028e2154033895f16da060a033c14710aa24cc4ad8405084e09c42fa83cd04ee24842ee8481115e08d427280bb0506195433d841f16de255409781fb02de04140708247065a2b2a01cc039127625fc13a898300ce050445b826d1252163c5be85d680cf08d402fc26d125100e60a08275000a24cc4af88af12b609b400d89210e0e08d454a401b84da175c2c78920800b112c00280010676017c0a084050bba13340338147028210142238443165a00e40208b1f00360a7416988fd084a22c201cc5dd09ca055c07f80390d5e2c7a033c8f912a222b42108ac280bf0cec20285dd17fe017c2238147080a176c03381250d1e2e14136806080cf2c7c5968ad102aa0d9c00c8945058e2c9202fc4050bba2ffc27285db0902055c2b6811d00ce111c02f4067818e0494065868e80bf03fc373837d06b611e407c82c107d9010e14e893480732cb416a82c705a62a245928b3100720b041614005800210142fa827100c217742ed81eb07b6316c02081cb024a07fc124818d03722c7c5788ad1006a058432b8659173a18a4077800301c60014072829d08f201e4571805f1511000602182890001014e151833f1291010e021855f10b6051400040438292000200fc0bb00a5000600f806712f6) (ReplayFast.packedGroup 6 0x1af4085862104e20a0c116892b0052010a019c413070e10d4093893507ee03141aa8a590d6613e4428863d1266029c076833f06da0a744984011886a059c45588b711620fdc06283b50d7a019431088bd050622e411a82711151000e0248015000a000c0198417086a00dc01e803f078e3054049804b11d6256400889808097024404488ef080e257201ec41707ee0ed419087c9007900fe4b48965007e239201bc93b11be2a6449f40339156228c45b803f117500b64908c4b12bd003e4918c4b12d5003620b843b038e1af40858621123a2b3c46e4003800a01241c38be9002a013c21a800302ba2bec1e8833900822c6c1b08a63019e048c5e381c7017a02fc084800d01be2a9a006c41708761af43108033001e2b3c394800c801f105c49a893306aa003a001c00500920e1c5f480cf0b9a005408f8037180e042c3258b6f0b7e1ac4062805b0aee305408080fb15be0374566809d14e2000c025802d078a013431386dd00ee113411b807a80b710d457d83d115b900de48e88dd006e24aa027c04f094e3054266809311562814451404f870e105c57d88ab114601a44584049809e05a402d8079009e00540028055015609ac0058ab70092017c21183fb07ee025c5b68a5e80bf017c0054049801602ac55b807d0162012203ec26b0156004c20d8a5908761ac45b5807d04ca212443181b304c6068c09d40ab88be002c13580ad01560fdc19980b11126226444a888f0a1e0e92058c41b02362cca056c45f00160ccc07e40ab84d6106c52c843b0d6209945b58863176a224409d858f1135016e0278015000a015402d40a5965e22ea02dc0790026228c00580a5156e22ec45b8bd900b5029622f88b107ee117c5ec80a500ca22444ea858f04ca26ba052c26b1179013e052804f068a035a052c00b066e013a04bc3fb07ee2972040c3fb07ee2722027c005002a013c040841b012e01e419c809992aa24dc4b88c010d7a18840148b4b1199025e0408079126e10d44b78097078e30544aa8093080e239a04bcafb0107106c4b083f70642096c473408180f222ca01cc25d07f60ed42bf401591e600140408145002a058c48282210155005619b801502c6229448288fb082e300411086b112122dbc603827111e900560418905012e004c05b8c19183600e420b809501da10ec359863d120e005447e4097914a106c48188d91532241a04ac3fb07ee2852041c90500c2229420d80e911fa080c3588b6b04d60b6c484858f04ca23d2040c04f0672002c47b88ff120a23ec20b8c010d7a18840408029169622fa040cacf11b1013e5f48005827e013c00288f680f30ce400540758666253a037c4350205013e13b813d000a04fc02784351282104c49e806f066e24ec34f84cd031d01be20c800b1266035c1fc83b9179a2b6a027c13f127e25041fd893d009e00241bf406794062472031c3331295017e19982c880bb0ed44b54039877223fa01bc46b1565002656d841907722f32002c13d000a23cc0028009006e02dc48283b9031608d401c403784ee2364482827912122b3c33d868316d61a6c56d8c4101ae117c47e4009800a00dc004403984de23d201bc277006e02dc48483b90b1a2fc444881a707ee306450a4037807227f41fd80368073096c02e83fb120d00de4fe813313fd00264828005800a245c13c8009016e008413780ea8013001413c803701ae105c00488db00c6243a004c0050012245c13c803701ae0ee42098431086a0bd419b83f314f613cc1b98b2c806f10d40058333066e2adc07e83d514762cb2004c005006e02dc01c805f0d7a1884004891880730e745174037800a245c13c812105021a0c34d8435006e017c06b827100aa00e202fc41707720eec48c4055866e002a01bc91912360fec099400580be001413c843500ce00dc009806f01ae105c42f8857174e1af43108021005208b411a826f008500de13c806700aa035c20b86c100ea21541fc803680eb09e4033805501ae105c3608061006e0fdc42b4037806e0c8202ac43514760152033c27904ee0cdc00580d70d82217c43188550b1a0fe4448405f80be02dc009800504f2019c13b80748087230c021892280eb004c21a806f0c0e11b2037ca7b07b5019e27c827718720c0c57d806f00ce2acc61c86b10d7a2dac3108adb00520a0c4b588d7045a010a033c417130e256c4b383050b920c3c1aa83210d660074128863d0136124202fc00504f2017c00580d7082e019c03a8361001609e406b83b9082e2c4c19086b10d7a096c5b5862115b60a0c05688f080eb129c1378c15099a024c5028b1911b9019e476895b00c7096c1fc839280bf10d419b805f00c229ec2364061894e0c5460a405f866e10d453d805480bb09e421a8281009e1a0c168869b16250016002805d086a0b4420b805f07f614e202fc2771311017613c804f886a0d1c02a4005809e02dc009805f01220e744c2800500b9017e13c84350bc2180c60c83d115f6030c13785a914fa2612027c43500be0b44137839d130a23bc027892c80bf09e421a85e10c060156005843505ea0ccc552810280a7166436840518d061a6c199810d087d010e0b281ff158e03b42aa8080807b096c477403584be00d201cc60900c100d60d984d50b8e00d40f680b1096d00d62e3865d03de07740e04031814a104c2798b850d1d)))) (q (q (ReplayFast.packedGroup 6 0x214046cab701e102161fb8084811301ec5598986810b01ec4b540779096020c014807710ba216420d8b870e0a1a6c55b8333059210fa03bc0830052021443082d900ed021642e8c4b08362e1c3838621109e13e44248acf04ca2142041c07b10c500a6041808511f6002c078807b0051021e03d8908810b113c0428b6d12b10216227807b12bd020e425807b10c6217422c885481030204445407b84ee016c03d4081947e113c4da407b84d62fa2034c069002901de1fd811510b901d62d0807480d7213443080f310bd013e027884c80c30cdc010405b8672008200fc03f121e257c4ae801f12b500860a2802080530fe448486ad120900860148077025a016c499841b18021ac45b7802104e20182014c00d00ee106c005802912220694024402980ee0034030841b0052243c60086b116de301c138890a805301dc030841b04b200a403d82711241018603b800d00c2257c4a0806b12350186030893300b601fe1fc8009127901f6039891880c301dc006800b00c2243c4aa8259050219ec341803b15f1018603b8061001a002c03d8911189609b4485407b80ee01ae12c853a80c301dc006841b00c2257c4a081a51235018603b800d08360d14035806111f6243c4ac807984b20a9a030c00d00ee0fe403c845900c2245203cc3f900ee106c068801480ef051403b406f801625bc037804880ef0034005813d116622ac4538b55117101be185897280d724cc47b8459127501a647f890701e62412033c8ff11ee24242f189048037181c12380eb00361402030c25915a500661da801880bf002c459405b801624da026c3ff055501260058954808703f423a404186c2000201fc0910001000e0f58002802f0bd400b403d95020312018c5c9076e00c201dcb6f16d6083425a4029845e00a201cca0316ce1362019c481002d00c617784db00b500a608585ec80330fdc06283550d4d00360f5800304da013c00681eb000600e421a804d006200cc054827500160244541816718da1334014801902e60acc12e85d50dde1be45b78b6b0d36110421d86bb0bae0172014c00b116620ac014403383d6000c13a8031009a10d4304800d007200ec0058a830066059c024403b8062013421a8609001a013c60c803c80630034027803b03d6000c0268275006100ce005804d001a02640274031801a013c21a8607006100a645e8287115100360f5800304ea010c0148039001a0ee401f88b8801b00cc0068091001600e4459816312e225d44b9814502660062006c06702ba00340198067001600e40f58003086a16a408f81e101f60102014c1eb000609b4019800b00722a0c033800d03d6000c21a85a9023e078407d8041012210ec35886b316de2dd402f8061180e00a44ba4041982a2e04253814b010a027406d804080cf07ac00182750066002c01c8a8306c207ac0018afb08761ac45b78067117a25d4603826d125d019e01981eb000600e40058afb1506019c1368029801600a41fc843b11221ac400d8b6b062e25c2033c00b117222cc1b5800880cb22cc1db88ac80bb01744ba405b824610ec3588b6f0d66194c4488be3096a318c26284930b260e2c1c88491011a0bca019c337001900b621a80cc8053002c0168954803300a449b400d80b600340488039006600643598b750d622dbc02f8c070086018649088dd074224b202fc07f115d00ce00588b312aa25bc473871112e5006620b8018801b010c01c805b00be07ac0018435001a12341ed400d80162bec030806500660032032c8ab11522c6445c4061801622cc041893680bf099402f805b028a0f6c0f5800302c609d4024405f8bee0a2c0a2805b001616a401c811f02c6006c02f83b911722efc495405f80b616b40b1801b001616a421a83d11655016e19c804f807210d40a5804d83d6099c001404b80ce2502024c3870b52006c21a83d115f62d8a00dc3590036261a021c1eb04da000a020c51f022100f61a5806e807307ac139800280670e1c57d83d907f20c1416f8920801f0ed44a94003801e09940014019962630044ad400f8006051400280150092000c01e800f00661ac41c385a9003200e2019cb6f16d600cc04f88bc80330e1c08f8435165e2e042fe841300820f4457d85db0bba2b9c5b18b530ade0e340428b570572126400c806b16b62a7410c82a8801f0514007403f9256312c4c3400f882e00fc0198b6f0d6203140078c01005a018401c403f916e22e445e83b9163a301201ec26b000500e620b8ab3087a0fec4c24033980e138c4274003800a2e8c0014029923a312c4a0401187f20022001c049002a00140018011005210d40b38033007a260401c8964807b0e1c01e83b515ca0bfc04788570672254a01ec7c912d20fdc0628a590d7a218431082831696235411f89848067105c04088bb1162097426f4029927622ac49f83fb070e10d40b38127038e0194085894104e22472008c003009200540028010804322ac603891c802310d40b38413002200844b283f7018a0ed41aa8a590d66217431e84f9014e2564076836d053a021a010c43502ce0044019841309f2008434f84cd005225ac22c89528053048c20b83f7018a0ed41aa857f14b20194359825310c6257c34b863d0922026c0608306804300a44b3895307f2108c42b8021047e2d2c4654029870e2bec1fb80c5038e) (ReplayFast.packedGroup 6 0xc4bb4011800625ea007c00312f1003600188ce8017000c42d400180060002004c1230069001e118804c800b011c001c015000e00340018919001e01cc4864003802200540048013002e0fec00186fb083210f42da86bd05322372001c0150026005c1fd8259001200442978005019e000c0ea800b01e200e439e8921061e089c36886b30b2e164c5ba85d3003e175200bc013002a0024003892d000a033c01c837f00160cdc008401380260fec0088007002a106400280cf087a005c02a837e802f1ac45b5801307f60024008852f002a000c0ea807b1406012c09f80251151004e003800f127d00460038015083200140678009002e004400c8039016e004c037401980e624b200bc015000e000c20c801704ce00da00bc009000e00540068005019e02dc00b80191232242c1fd8052802f001406780b70012005449d89291896005a00cc005019e02dc003801508320064057801b04c22e2c543401b800a033c05b800700f624fc0b881368033106401f843d0d622dac501892d06162482009c00d002a015c341869b000e106400280cf01a201cc4e78ab700ea03c2008c00d00f9001e0088003000a033c13c80068023004419b800f000a0054067800b003a03c2008c0110012004c27c8015001a04fc013841900f610d4486891d11be24f430380eb048e097c5148a6515e618ec18a81bb1559001e21a8006802700240094017827e22da009c005019e002c0788015001a01ec21a801b027e004c62582211255004e45788b90026208c454401580f6000c00a8273117900560968011800a033c21a814b001f099c001400984da000a002c05b000a01ec006886310be013c430806b0832098442c829100ca215a002c05b009e016c002806501e201ec431822110bd00160048061001201ec0078005165e00f4431400f80aa2162002c0050105002602d81eb0106002409f800f10b2215c036884500160fdc3298bc7038e141444880b3020a1614019400f90ae217c42283f70d59002604181eb082601ec21a860709e628a42408005016e216400b802a800b00544284003801e000c09f8009000604f400288f704b2008c14083f907ee1a0c47d88fd0d360bd404483330b4223e2004c003027e00640018011019e003c20c8005001203c455b802104b20a9c14086830d360ccc19b89650626252a010c935066e0fdc5f3893a80130064001800f083200140048259054e0a04341869b0b420cdc0314009866e24ec1998143126200243824019800600140078011019e002c06b8419003a178c00c83f912b5007603f89328033034449e40158bc6217a008c003027e000c09e8015002201540784015801e016c008833700790046007841900060014428807910b9003e001801500f6006409e800505ea004404482590666003c140401980f6000c0028021001603c420b895f07f203445cb4015802a000c002807b002209640288280802b01ec010800b01e2105c1b48003000a004412c807b00ba0c82008c12d00f62e62001c05b0005003e341895100131a6c2d040038006229400480290006003c00a8011066e22bc5dc88a280270ee445c40098052000c00a8009014a2fa2004c05f115e0fe40044011816e00441fd8009801222e2008c337002622ec15a80108027004c45d4011816e30e400c89a5002226a200cc01907f226cc2f189be8033106400480d10101004e05b836b0012004c20c85c908260ad455e8071010226fc41589c70aaa0c845fb83550032094412c86b107ca0c044d484af003900560018084801f2114001c02d001e00a4001803b00ce005420d852f010e010417e8349120e0fec13088f900622362020c015034e23ec4838025061d00ee009802d000601a2012c2610b92106c09186b10d662dac01d802516ea179c2f282ef0ba6165c2c9801f898a159402c4003801e019c001802d00520104227833700f6007a020c00300d600b60078029008200b4024806781e2019655b800a809301245978905002223ea024c387002a01ec0334041805210d4020844f00ca033402440658052010401684e30c9e1c142278adb17d22cbc4ad4041805210d4016804110b203340054041886a033401ec85f00222152016c029086a0334032400f805200b401e833700160dfc00780930029003e005800f06fd00f60168029066e002c1bf800310ae213401e8860805b010401680288083002c078804100ca002403b8905001f0104227800f14b101de0208065001603c4004885e80cb01ec4af8909089e218a014c029116e0194045808d00ed019603b8029011e22941c381430e0a1a6c21f833300c9023e0148084811700a404288a517ce0fdc458408580f622f203bc07b005222f44528459115d011612c828080530034047808500ee00a404b804506fe2adc20d8095082210f435882270a0a26dc05982f5085203dc08b8445039e0cbc24d80a102561b8455f4045808a025c0468028808b00a404b808f010a024420d843d0da226dc11386b10b0a14145b784b5020a02cc0788033881e0bd42148333014611141f9849b008a022c05080331869025e0478221010a2412049c8fd007a241a048c3f711f9023e0438085805201dc271808516da023c0488b6f0d6210fc55b86d881230fdc4b2408f884601da044caa501e1021603b84e316de1ac401484230112)) (q (ReplayFast.packedGroup 3 0x419c8031005e006409f800b004a001400d803b001e087400b826b002a2db41368020807700bc009403980020cd400a40098012004a01bc027001500d601a8273004100d6018801d000a006c022867b16d600d413b8014806b004c602802b01e100ce0dc84d50ad500c619b80008057000455b8333027e00c4137824700560f540218b0c8007000c005403180060016002800a805f0cd4000402d965e0002015c003003a003c005823b0053001400d4003800600ba013c0030abd009600188b48047000c47440218006240200fc00312c5007600189388037000c4894019800625b200bc003124d0056001897c8027) (q (ReplayFast.packedGroup 2 0x9c00a8b6d017600e42fb801102b615740048019001a00cc1218016802b008413a8014803b007413c80cf006a2ba200ac0cf006e181c00a860080370054067803704e2180200ac149019e002c0168036801717fc2fe813f0016004c2fb802516da005200cc2610b8e100c0d982130ddd002e1338020800b) (ReplayFast.packedGroup 1 0xbc001803100120074002800105ea0e1c00780270052033c00580891836004400f801b01da001c00b40098026008c00e800500560094007802903d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19267 : (runProg 6 (evenMask 217) (s19267,get4 s19267 0) p19267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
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
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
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
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4583,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1355 u89 89) u94 94),Z5432,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,(R u45 Z2337 45),(R Z3311 u124 124)⟩,⟨⟨(R Z188 u76 76),Z4836,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z6819 u24 24) u88 88),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,(R u113 Z2553 113),Z3617⟩,⟨⟨(R u78 Z504 78),(R (R Z4974 u12 12) u76 76),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1931,Z7581,Z1931,Z1931⟩,Z2784,Z3882⟩,⟨⟨Z972,(R (R Z5052 u12 12) u76 76),Z972,Z972⟩,Z2186,(R Z2996 u124 124),(R (R Z4116 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4660,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u95 Z1392 95),Z5601,(R u95 Z1392 95),(R u95 Z1392 95)⟩,(R u45 Z2398 45),Z3339⟩,⟨⟨(R u78 Z282 78),(R (R Z4921 u12 12) u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1735,(R (R Z6947 u24 24) u88 88),Z1735,Z1735⟩,(R u113 Z2614 113),Z3719⟩,⟨⟨(R Z563 u76 76),(R (R Z4993 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u104 (R u103 Z2008 103) 104),(R (R Z7653 u24 24) u88 88),(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,(R u103 Z2821 103),(R (R Z4054 u12 12) u76 76)⟩,⟨⟨Z1009,Z5229,Z1009,Z1009⟩,Z2230,Z3044,Z4270⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4730,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1441,Z5723,Z1441,Z1441⟩,(R (R (R Z2461 u16 16) u40 40) u64 64),Z3427⟩,⟨⟨(R u103 Z330 103),(R (R Z4939 u12 12) u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u103 Z1810 103),(R (R Z7112 u24 24) u88 88),(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R Z2676 u124 124),Z3769⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z5011 u12 12) u76 76),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z7717 u64 64),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,(R u104 Z2878 104),(R (R Z4075 u12 12) u76 76)⟩,⟨⟨(R Z1117 u24 24),Z5283,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2256,(R Z3074 u64 64),Z4364⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4749 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1507 29),Z5858,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2514 113),Z3531⟩,⟨⟨(R u104 (R u80 Z397 80) 104),(R (R Z4956 u12 12) u76 76),(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨(R u104 Z1850 104),(R (R Z7341 u24 24) u88 88),(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2764,Z3854⟩,⟨⟨Z906,(R (R Z5036 u12 12) u76 76),Z906,Z906⟩,⟨Z2133,(R Z7831 u64 64),Z2133,Z2133⟩,Z2962,(R (R Z4098 u12 12) u76 76)⟩,⟨⟨(R u95 Z1191 95),Z5336,(R u95 Z1191 95),(R u95 Z1191 95)⟩,(R u45 Z2304 45),Z3211,Z4516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4595,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1360,Z5499,Z1360,Z1360⟩,(R u109 Z2360 109),(R Z3316 u124 124)⟩,⟨⟨(R Z192 u76 76),Z4850,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u95 (R u80 Z1642 80) 95),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u95 (R u80 Z1642 80) 95),(R u95 (R u80 Z1642 80) 95)⟩,(R u113 Z2557 113),Z3633⟩,⟨⟨Z525,(R (R Z4978 u12 12) u76 76),Z525,Z525⟩,⟨(R Z1948 u40 40),(R (R Z7633 u24 24) u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2791,(R (R Z3899 u12 12) u76 76)⟩,⟨⟨Z985,(R (R Z5056 u12 12) u76 76),Z985,Z985⟩,Z2199,Z3003,Z4194⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4680,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1406,(R Z5614 u124 124),Z1406,Z1406⟩,(R u109 (R u103 Z2419 103) 109),Z3357⟩,⟨⟨Z289,(R (R Z4925 u12 12) u76 76),Z289,Z289⟩,⟨Z1759,(R (R Z6977 u24 24) u88 88),Z1759,Z1759⟩,Z2626,Z3733⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4998 u12 12) u76 76),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u104 (R u103 Z2013 103) 104),(R (R Z7668 u24 24) u88 88),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R u103 Z2832 103),(R (R Z4061 u12 12) u76 76)⟩,⟨⟨(R Z1037 u88 88),(R Z5244 u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2237,(R Z3048 u124 124),Z4314⟩⟩,⟨⟨⟨Z87,(R (R Z4736 u12 12) u76 76),Z87,Z87⟩,⟨(R (R Z1464 u76 76) u124 124),Z5746,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,(R u80 Z2480 80),Z3462⟩,⟨⟨(R u103 Z344 103),(R (R Z4943 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1821,(R (R (R Z7117 u24 24) u64 64) u88 88),Z1821,Z1821⟩,(R u113 Z2713 113),Z3794⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z5016 u12 12) u76 76),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u104 Z2068 104),(R Z7732 u64 64),(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u49 Z2895 49),(R (R Z4080 u12 12) u76 76)⟩,⟨⟨Z1140,Z5296,Z1140,Z1140⟩,Z2270,(R u45 (R u29 Z3121 29) 45),Z4384⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4772,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u95 (R u93 Z1582 93) 95),Z6541,(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,(R u113 Z2518 113),Z3564⟩,⟨⟨(R u65 Z434 65),(R (R Z4961 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u104 Z1861 104),(R (R Z7489 u24 24) u88 88),(R u104 Z1861 104),(R u104 Z1861 104)⟩,Z2771,Z3864⟩,⟨⟨Z922,(R (R Z5040 u12 12) u76 76),Z922,Z922⟩,Z2156,Z2969,(R (R Z4103 u12 12) u76 76)⟩,⟨⟨(R u29 Z1267 29),Z5358,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u109 Z2314 109),(R Z3237 u31 31),Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4604,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1370,Z5553,Z1370,Z1370⟩,(R u109 (R u78 Z2364 78) 109),Z3324⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4874,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6842,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2578 49),Z3653⟩,⟨⟨Z551,(R (R Z4985 u12 12) u76 76),Z551,Z551⟩,⟨Z1960,(R (R Z7638 u24 24) u88 88),Z1960,Z1960⟩,Z2802,Z4012⟩,⟨⟨Z992,(R Z5205 u124 124),Z992,Z992⟩,Z2211,Z3009,Z4228⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4698 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1417,Z5653,Z1417,Z1417⟩,(R u109 (R u103 Z2423 103) 109),Z3393⟩,⟨⟨Z296,(R (R Z4930 u12 12) u76 76),Z296,Z296⟩,⟨Z1763,Z7055,Z1763,Z1763⟩,Z2645,Z3758⟩,⟨⟨(R Z746 u16 16),(R (R Z5002 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z2029 103),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z4066 u12 12) u76 76)⟩,⟨⟨(R Z1041 u88 88),(R Z5255 u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2241,Z3056,Z4336⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4740 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1471 29),(R Z5799 u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2506 113),Z3467⟩,⟨⟨Z354,(R (R Z4948 u12 12) u76 76),Z354,Z354⟩,⟨Z1828,(R (R (R Z7237 u24 24) u64 64) u88 88),Z1828,Z1828⟩,Z2746,Z3823⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5020 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u104 Z2075 104),Z7748,(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R u113 Z2933 113),(R (R Z4085 u12 12) u76 76)⟩,⟨⟨(R (R Z1146 u85 85) u94 94),Z5301,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,(R (R Z2291 u76 76) u124 124),(R Z3180 u64 64),Z4416⟩⟩,⟨⟨⟨Z147,Z4782,Z147,Z147⟩,⟨(R u95 (R u93 Z1592 93) 95),(R (R Z6767 u24 24) u88 88),(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,(R u49 Z2526 49),Z3575⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4965 u12 12) u76 76),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1871,(R (R (R Z7511 u24 24) u64 64) u88 88),Z1871,Z1871⟩,Z2776,Z3874⟩,⟨⟨Z928,(R (R (R Z5044 u12 12) u76 76) u124 124),Z928,Z928⟩,Z2162,Z2982,(R (R Z4107 u12 12) u76 76)⟩,⟨⟨Z1322,(R Z5379 u124 124),Z1322,Z1322⟩,(R u109 Z2322 109),(R Z3258 u125 125),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4616,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1380,Z5576,Z1380,Z1380⟩,(R u45 Z2385 45),Z3331⟩,⟨⟨Z263,Z4888,Z263,Z263⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6855 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2604 113),Z3675⟩,⟨⟨Z558,(R (R Z4989 u12 12) u76 76),Z558,Z558⟩,⟨Z1975,(R (R Z7643 u24 24) u88 88),Z1975,Z1975⟩,Z2815,Z4036⟩,⟨⟨Z999,Z5211,Z999,Z999⟩,Z2220,Z3018,Z4252⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4720,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1424,Z5662,Z1424,Z1424⟩,(R (R Z2457 u16 16) u40 40),Z3413⟩,⟨⟨Z305,(R (R (R Z4934 u12 12) u76 76) u124 124),Z305,Z305⟩,⟨(R u103 Z1797 103),(R (R Z7107 u24 24) u88 88),(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2664,Z3762⟩,⟨⟨(R u95 (R u80 Z756 80) 95),(R (R Z5007 u12 12) u76 76),(R u95 (R u80 Z756 80) 95),(R u95 (R u80 Z756 80) 95)⟩,⟨(R u104 (R u103 Z2060 103) 104),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,Z2871,(R (R Z4071 u12 12) u76 76)⟩,⟨⟨Z1095,Z5271,Z1095,Z1095⟩,Z2248,Z3066,Z4350⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4745 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1501 29),Z5807,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2510 113),Z3495⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z4952 u12 12) u76 76),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1838,(R (R Z7332 u24 24) u88 88),Z1838,Z1838⟩,Z2751,Z3830⟩,⟨⟨Z883,(R (R Z5025 u12 12) u76 76),Z883,Z883⟩,⟨(R u109 Z2115 109),Z7820,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2950,(R (R Z4094 u12 12) u76 76)⟩,⟨⟨Z1167,(R Z5311 u124 124),Z1167,Z1167⟩,(R u45 Z2298 45),Z3195,Z4478⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4824,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1606,(R (R Z6806 u24 24) u88 88),Z1606,Z1606⟩,(R u113 Z2549 113),Z3613⟩,⟨⟨(R u78 Z492 78),(R (R Z4969 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7569 u24 24) u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2780,Z3878⟩,⟨⟨Z936,(R (R (R Z5048 u12 12) u76 76) u124 124),Z936,Z936⟩,Z2182,Z2992,(R (R (R Z4112 u12 12) u76 76) u124 124)⟩,⟨⟨Z1348,(R Z5409 u124 124),Z1348,Z1348⟩,(R u45 Z2331 45),Z3299,Z4568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4584,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1356 u89 89) u94 94),Z5441,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,(R u109 Z2356 109),(R Z3313 u124 124)⟩,⟨⟨(R Z189 u76 76),(R Z4846 u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R Z6820 u24 24) u88 88),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,(R u113 Z2554 113),Z3618⟩,⟨⟨(R Z509 u76 76),(R (R Z4975 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1943,(R Z7587 u64 64),Z1943,Z1943⟩,Z2786,Z3884⟩,⟨⟨Z981,(R (R Z5053 u12 12) u76 76),Z981,Z981⟩,Z2187,(R Z2998 u124 124),(R (R Z4118 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4662 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u95 Z1393 95),(R Z5605 u124 124),(R u95 Z1393 95),(R u95 Z1393 95)⟩,(R u109 Z2409 109),Z3341⟩,⟨⟨(R u78 Z284 78),(R (R Z4922 u12 12) u76 76),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1736,(R (R Z6959 u24 24) u88 88),Z1736,Z1736⟩,(R u113 Z2615 113),Z3722⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4995 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R (R Z7654 u24 24) u88 88),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,(R u103 Z2827 103),(R (R Z4055 u12 12) u76 76)⟩,⟨⟨(R Z1010 u24 24),Z5231,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z2232,Z3045,Z4278⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4732,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1444,(R Z5735 u124 124),Z1444,Z1444⟩,(R u104 (R u80 Z2470 80) 104),Z3428⟩,⟨⟨(R u103 Z335 103),(R (R Z4940 u12 12) u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1815,(R (R Z7113 u24 24) u88 88),Z1815,Z1815⟩,(R Z2678 u124 124),Z3773⟩,⟨⟨(R u80 Z811 80),(R (R Z5012 u12 12) u76 76),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u104 (R u103 Z2065 103) 104),(R Z7722 u64 64),(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,(R u104 Z2880 104),(R (R Z4077 u12 12) u76 76)⟩,⟨⟨(R Z1118 u24 24),Z5292,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z2259,(R Z3075 u64 64),Z4366⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4750 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1509 29),(R (R Z6467 u24 24) u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2515 113),Z3536⟩,⟨⟨Z406,(R (R Z4957 u12 12) u76 76),Z406,Z406⟩,⟨(R u104 Z1855 104),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u104 Z1855 104),(R u104 Z1855 104)⟩,Z2768,Z3857⟩,⟨⟨Z907,(R (R Z5037 u12 12) u76 76),Z907,Z907⟩,⟨Z2136,(R Z7832 u64 64),Z2136,Z2136⟩,Z2963,(R (R Z4099 u12 12) u76 76)⟩,⟨⟨(R (R Z1197 u85 85) u88 88),(R Z5337 u124 124),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,(R u45 Z2305 45),(R (R Z3233 u31 31) u64 64),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4600,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1362,(R Z5500 u124 124),Z1362,Z1362⟩,(R u109 Z2361 109),Z3317⟩,⟨⟨(R Z193 u76 76),(R Z4856 u124 124),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u80 Z1651 80),(R Z6838 u64 64),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u113 Z2558 113),Z3637⟩,⟨⟨Z531,(R (R Z4979 u12 12) u76 76),Z531,Z531⟩,⟨(R Z1950 u40 40),(R (R Z7634 u24 24) u88 88),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2792,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z988,Z5199,Z988,Z988⟩,Z2205,Z3004,Z4196⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4682 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1410 u89 89),Z5619,(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u109 Z2420 109),Z3359⟩,⟨⟨(R u78 Z290 78),(R (R Z4926 u12 12) u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1760,(R (R (R Z6981 u24 24) u64 64) u88 88),Z1760,Z1760⟩,Z2628,Z3735⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R (R Z4999 u12 12) u76 76) u124 124),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R u103 Z2015 103),(R (R Z7671 u24 24) u88 88),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u103 Z2833 103),(R (R Z4062 u12 12) u76 76)⟩,⟨⟨(R Z1038 u88 88),Z5246,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2238,(R Z3049 u124 124),Z4318⟩⟩,⟨⟨⟨Z88,(R (R Z4737 u12 12) u76 76),Z88,Z88⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z5750 u124 124),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R u104 (R u80 Z2481 80) 104),Z3463⟩,⟨⟨(R u103 Z345 103),(R (R Z4945 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1822,(R Z7127 u64 64),Z1822,Z1822⟩,(R (R Z2731 u85 85) u125 125),Z3800⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z5017 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u104 Z2069 104),Z7734,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z2916,(R (R Z4082 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1142 u85 85) u88 88) u94 94),Z5297,(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩,Z2273,(R u45 (R u29 Z3124 29) 45),Z4388⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4773,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u95 (R u93 Z1583 93) 95),(R (R Z6719 u24 24) u88 88),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,(R u113 Z2519 113),Z3566⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R (R Z4962 u12 12) u76 76),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u104 Z1862 104),(R Z7500 u64 64),(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z2773,Z3866⟩,⟨⟨Z923,(R (R Z5041 u12 12) u76 76),Z923,Z923⟩,Z2157,Z2972,(R (R Z4104 u12 12) u76 76)⟩,⟨⟨Z1307,(R Z5360 u124 124),Z1307,Z1307⟩,(R u109 Z2315 109),Z3242,(R Z4544 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4608,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1374,Z5557,Z1374,Z1374⟩,(R u109 (R u78 Z2365 78) 109),Z3325⟩,⟨⟨Z247,Z4885,Z247,Z247⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6847 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2586 49),Z3665⟩,⟨⟨Z554,(R (R Z4986 u12 12) u76 76),Z554,Z554⟩,⟨(R u104 Z1961 104),(R (R Z7640 u24 24) u88 88),(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2805,Z4016⟩,⟨⟨Z993,Z5206,Z993,Z993⟩,Z2212,Z3011,Z4240⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4702,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1418,Z5656,Z1418,Z1418⟩,(R u109 Z2424 109),Z3395⟩,⟨⟨Z300,(R (R Z4931 u12 12) u76 76),Z300,Z300⟩,⟨(R Z1788 u39 39),(R (R Z7056 u24 24) u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2646,Z3759⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z5003 u12 12) u76 76),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z4067 u12 12) u76 76)⟩,⟨⟨(R u29 Z1044 29),Z5259,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2242,Z3060,Z4343⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4741 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1472 29),Z5800,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2507 113),Z3488⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z4949 u12 12) u76 76) u124 124),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1832,(R Z7277 u64 64),Z1832,Z1832⟩,Z2748,Z3826⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5022 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 Z2082 104),(R Z7753 u64 64),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R (R Z2942 u89 89) u125 125),(R (R Z4086 u12 12) u76 76)⟩,⟨⟨(R (R Z1147 u88 88) u94 94),Z5302,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R (R Z2293 u76 76) u124 124),(R Z3181 u64 64),Z4418⟩⟩,⟨⟨⟨Z148,Z4783,Z148,Z148⟩,⟨(R u95 (R u93 Z1593 93) 95),Z6770,(R u95 (R u93 Z1593 93) 95),(R u95 (R u93 Z1593 93) 95)⟩,(R u49 Z2527 49),Z3589⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4966 u12 12) u76 76),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R Z1894 u39 39),(R Z7521 u64 64),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2777,Z3875⟩,⟨⟨Z932,(R (R Z5045 u12 12) u76 76),Z932,Z932⟩,Z2165,Z2989,(R (R Z4108 u12 12) u76 76)⟩,⟨⟨Z1329,Z5381,Z1329,Z1329⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3292,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1382 u31 31),Z5587,(R Z1382 u31 31),(R Z1382 u31 31)⟩,(R u45 Z2386 45),Z3333⟩,⟨⟨(R Z268 u14 14),(R Z4898 u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6863,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2605 113),Z3677⟩,⟨⟨(R Z559 u76 76),(R (R Z4990 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z7645 u24 24) u88 88),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R u103 Z2816 103),(R Z4040 u124 124)⟩,⟨⟨Z1003,Z5221,Z1003,Z1003⟩,Z2222,Z3023,Z4254⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4722 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1426,(R Z5669 u124 124),Z1426,Z1426⟩,(R (R Z2458 u16 16) u64 64),Z3417⟩,⟨⟨Z308,(R (R Z4935 u12 12) u76 76),Z308,Z308⟩,⟨Z1800,(R (R Z7108 u24 24) u88 88),Z1800,Z1800⟩,Z2667,Z3763⟩,⟨⟨(R u95 (R u80 Z758 80) 95),(R (R Z5008 u12 12) u76 76),(R u95 (R u80 Z758 80) 95),(R u95 (R u80 Z758 80) 95)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z7696 u64 64),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R u104 Z2872 104),(R (R Z4072 u12 12) u76 76)⟩,⟨⟨Z1101,Z5278,Z1101,Z1101⟩,Z2250,Z3067,Z4356⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4746 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1502 29),(R Z5815 u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2511 113),Z3512⟩,⟨⟨(R u80 Z381 80),(R (R Z4953 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1839 u40 40),(R (R Z7334 u24 24) u88 88),(R Z1839 u40 40),(R Z1839 u40 40)⟩,Z2752,Z3835⟩,⟨⟨Z894,(R (R (R Z5026 u12 12) u76 76) u124 124),Z894,Z894⟩,⟨(R u109 Z2116 109),(R Z7822 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2958,(R (R Z4095 u12 12) u76 76)⟩,⟨⟨(R (R Z1169 u24 24) u31 31),Z5312,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,(R u45 Z2299 45),(R (R Z3207 u94 94) u125 125),Z4486⟩⟩,⟨⟨⟨Z177,Z4825,Z177,Z177⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z6809,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,(R u113 Z2550 113),Z3614⟩,⟨⟨Z495,(R (R Z4970 u12 12) u76 76),Z495,Z495⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7572 u24 24) u88 88),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2781,Z3879⟩,⟨⟨Z941,(R (R Z5049 u12 12) u76 76),Z941,Z941⟩,Z2183,(R Z2993 u124 124),(R (R Z4113 u12 12) u76 76)⟩,⟨⟨Z1349,Z5411,Z1349,Z1349⟩,(R u45 Z2332 45),Z3304,(R Z4578 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4587,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1358 u89 89) u94 94),Z5449,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,(R u109 Z2358 109),Z3314⟩,⟨⟨Z190,Z4847,Z190,Z190⟩,⟨(R u95 (R u80 Z1638 80) 95),(R (R Z6822 u24 24) u88 88),(R u95 (R u80 Z1638 80) 95),(R u95 (R u80 Z1638 80) 95)⟩,(R u113 Z2555 113),Z3619⟩,⟨⟨Z512,(R (R (R Z4976 u12 12) u76 76) u124 124),Z512,Z512⟩,⟨(R Z1945 u40 40),(R Z7617 u64 64),(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2787,Z3885⟩,⟨⟨Z983,(R (R (R Z5054 u12 12) u76 76) u124 124),Z983,Z983⟩,Z2188,Z2999,(R (R Z4119 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4668,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1394,Z5606,Z1394,Z1394⟩,(R u109 (R u103 Z2410 103) 109),Z3351⟩,⟨⟨(R u78 Z287 78),(R (R Z4923 u12 12) u76 76),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1749,(R (R Z6971 u24 24) u88 88),Z1749,Z1749⟩,(R u113 Z2616 113),Z3724⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4996 u12 12) u76 76),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u104 (R u103 Z2010 103) 104),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,(R u103 Z2829 103),(R (R Z4056 u12 12) u76 76)⟩,⟨⟨(R Z1011 u24 24),Z5238,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z2235,(R Z3046 u124 124),Z4294⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4734 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1450,Z5736,Z1450,Z1450⟩,(R u104 (R u80 Z2476 80) 104),Z3430⟩,⟨⟨(R u103 Z341 103),(R (R Z4941 u12 12) u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1818,(R (R Z7115 u24 24) u88 88),Z1818,Z1818⟩,(R u49 Z2682 49),Z3774⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z5014 u12 12) u76 76),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u104 (R u103 Z2066 103) 104),Z7730,(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,(R u104 Z2883 104),(R (R Z4078 u12 12) u76 76)⟩,⟨⟨(R Z1119 u24 24),Z5294,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R Z2266 u12 12),(R Z3078 u64 64),Z4368⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4770,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u95 (R u93 Z1580 93) 95),(R Z6529 u64 64),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,(R u113 Z2516 113),Z3540⟩,⟨⟨(R u1 Z408 1),(R (R Z4959 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u104 Z1856 104),Z7346,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2769,Z3860⟩,⟨⟨Z920,(R (R Z5038 u12 12) u76 76),Z920,Z920⟩,⟨Z2150,(R Z7847 u64 64),Z2150,Z2150⟩,Z2964,(R (R Z4100 u12 12) u76 76)⟩,⟨⟨(R u29 Z1255 29),Z5338,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2312 45),(R (R Z3234 u31 31) u64 64),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4602,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1368,Z5515,Z1368,Z1368⟩,(R u109 (R u78 Z2362 78) 109),Z3319⟩,⟨⟨(R u1 Z207 1),Z4857,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6839,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2575,Z3642⟩,⟨⟨(R Z534 u12 12),(R (R Z4980 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u104 Z1954 104),(R (R Z7636 u24 24) u88 88),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2794,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨Z989,Z5201,Z989,Z989⟩,Z2209,Z3005,Z4216⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4686,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1413,Z5642,Z1413,Z1413⟩,(R u109 Z2421 109),Z3372⟩,⟨⟨(R u78 Z291 78),(R (R Z4927 u12 12) u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1761,(R Z6991 u64 64),Z1761,Z1761⟩,Z2633,Z3739⟩,⟨⟨Z724,(R (R Z5000 u12 12) u76 76),Z724,Z724⟩,⟨(R u103 Z2016 103),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2835,(R (R Z4063 u12 12) u76 76)⟩,⟨⟨Z1039,Z5252,Z1039,Z1039⟩,Z2239,(R Z3050 u124 124),Z4322⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4738 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1469 29),Z5772,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2492 49),Z3464⟩,⟨⟨Z347,(R (R Z4946 u12 12) u76 76),Z347,Z347⟩,⟨Z1826,(R (R Z7176 u24 24) u88 88),Z1826,Z1826⟩,Z2734,Z3818⟩,⟨⟨Z830,(R (R (R Z5018 u12 12) u76 76) u124 124),Z830,Z830⟩,⟨(R u104 Z2070 104),Z7735,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u113 Z2921 113),(R (R Z4083 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1143 u85 85) u88 88) u94 94),Z5299,(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,Z2279,Z3158,Z4396⟩⟩,⟨⟨⟨Z139,Z4780,Z139,Z139⟩,⟨(R u95 (R u93 Z1590 93) 95),(R (R Z6736 u24 24) u88 88),(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,(R u113 Z2521 113),Z3572⟩,⟨⟨Z459,(R (R (R Z4963 u12 12) u76 76) u124 124),Z459,Z459⟩,⟨(R u104 Z1863 104),(R (R Z7501 u24 24) u88 88),(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z2774,Z3868⟩,⟨⟨Z926,(R (R Z5042 u12 12) u76 76),Z926,Z926⟩,Z2158,Z2978,(R (R Z4105 u12 12) u76 76)⟩,⟨⟨Z1309,Z5368,Z1309,Z1309⟩,(R u109 Z2318 109),Z3243,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4611 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1375,Z5570,Z1375,Z1375⟩,Z2382,Z3326⟩,⟨⟨Z251,(R Z4886 u124 124),Z251,Z251⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6849,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2602 113),Z3668⟩,⟨⟨Z556,(R (R Z4987 u12 12) u76 76),Z556,Z556⟩,⟨(R u104 Z1966 104),(R (R Z7641 u24 24) u88 88),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R Z2810 u39 39),Z4024⟩,⟨⟨Z997,Z5207,Z997,Z997⟩,Z2217,Z3012,(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4712 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1420,Z5658,Z1420,Z1420⟩,Z2435,Z3397⟩,⟨⟨Z302,(R (R Z4932 u12 12) u76 76),Z302,Z302⟩,⟨Z1789,(R (R Z7083 u24 24) u88 88),Z1789,Z1789⟩,Z2651,Z3760⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R Z5005 u12 12) u76 76),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z4068 u12 12) u76 76)⟩,⟨⟨(R u29 Z1051 29),(R Z5265 u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,Z2243,Z3061,Z4344⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4742 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1477 29),Z5801,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2508 113),Z3489⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z4950 u12 12) u76 76),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1833,(R (R Z7320 u24 24) u88 88),Z1833,Z1833⟩,Z2749,Z3827⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5023 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z2084 45),Z7776,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2946,(R (R Z4087 u12 12) u76 76)⟩,⟨⟨Z1148,(R Z5307 u124 124),Z1148,Z1148⟩,(R (R Z2294 u76 76) u124 124),(R Z3182 u64 64),Z4435⟩⟩,⟨⟨⟨Z160,Z4802,Z160,Z160⟩,⟨(R u95 (R u93 Z1594 93) 95),(R (R Z6794 u24 24) u88 88),(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,(R u49 Z2529 49),Z3591⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4967 u12 12) u76 76),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7556 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2778,Z3876⟩,⟨⟨Z933,(R (R Z5046 u12 12) u76 76),Z933,Z933⟩,Z2176,Z2990,(R (R (R Z4110 u12 12) u76 76) u124 124)⟩,⟨⟨Z1330,Z5398,Z1330,Z1330⟩,Z2329,Z3293,Z4563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4650,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1383 u31 31),Z5588,(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u45 Z2394 45),Z3335⟩,⟨⟨(R u78 Z275 78),Z4899,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1723,(R Z6868 u64 64),Z1723,Z1723⟩,(R u113 Z2612 113),Z3679⟩,⟨⟨(R Z560 u76 76),(R (R Z4991 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z7646 u24 24) u88 88),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,(R u103 Z2819 103),Z4044⟩,⟨⟨Z1004,Z5225,Z1004,Z1004⟩,Z2224,Z3037,Z4258⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4724 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1428,(R Z5714 u124 124),Z1428,Z1428⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3418⟩,⟨⟨Z314,(R (R Z4936 u12 12) u76 76),Z314,Z314⟩,⟨(R u103 Z1808 103),(R (R Z7109 u24 24) u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2673,Z3764⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z7715,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,(R u104 Z2874 104),(R (R Z4073 u12 12) u76 76)⟩,⟨⟨Z1114,Z5279,Z1114,Z1114⟩,Z2253,Z3068,(R Z4360 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4747 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1504 29),Z5848,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2512 113),Z3527⟩,⟨⟨(R u80 Z390 80),(R (R Z4954 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u104 Z1845 104),(R (R Z7336 u24 24) u88 88),(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2754,Z3848⟩,⟨⟨Z900,(R (R Z5027 u12 12) u76 76),Z900,Z900⟩,⟨(R u109 Z2121 109),Z7824,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2959,(R (R Z4096 u12 12) u76 76)⟩,⟨⟨(R (R Z1170 u24 24) u31 31),Z5331,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,(R u45 Z2302 45),(R (R Z3208 u94 94) u125 125),Z4498⟩⟩,⟨⟨⟨Z183,Z4826,Z183,Z183⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),(R Z6817 u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,(R u113 Z2551 113),Z3615⟩,⟨⟨(R u78 Z502 78),(R (R Z4972 u12 12) u76 76),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1924,(R (R Z7576 u24 24) u88 88),Z1924,Z1924⟩,Z2782,Z3880⟩,⟨⟨Z967,(R (R Z5050 u12 12) u76 76),Z967,Z967⟩,Z2184,(R Z2994 u124 124),(R (R Z4114 u12 12) u76 76)⟩,⟨⟨Z1353,Z5429,Z1353,Z1353⟩,(R u45 Z2334 45),Z3305,(R Z4579 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4588,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1359 u94 94),Z5476,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u109 (R u78 Z2359 78) 109),(R Z3315 u124 124)⟩,⟨⟨(R Z191 u76 76),Z4848,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u95 Z1639 95),(R (R Z6823 u24 24) u88 88),(R u95 Z1639 95),(R u95 Z1639 95)⟩,(R u113 Z2556 113),Z3620⟩,⟨⟨Z524,(R (R Z4977 u12 12) u76 76),Z524,Z524⟩,⟨(R Z1947 u40 40),(R Z7622 u64 64),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2789,Z3886⟩,⟨⟨Z984,(R (R (R Z5055 u12 12) u76 76) u124 124),Z984,Z984⟩,Z2189,Z3000,(R (R Z4120 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u95 Z1403 95),Z5607,(R u95 Z1403 95),(R u95 Z1403 95)⟩,(R u109 Z2411 109),Z3352⟩,⟨⟨(R u78 Z288 78),(R (R Z4924 u12 12) u76 76),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1753,(R (R Z6975 u24 24) u88 88),Z1753,Z1753⟩,(R u113 Z2617 113),Z3726⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z4997 u12 12) u76 76),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u104 (R u103 Z2011 103) 104),(R (R Z7667 u24 24) u88 88),(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,(R u103 Z2830 103),(R (R Z4058 u12 12) u76 76)⟩,⟨⟨(R Z1036 u88 88),Z5243,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2236,(R Z3047 u124 124),Z4310⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4735 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5744 u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u104 (R u80 Z2479 80) 104),Z3460⟩,⟨⟨(R u103 Z342 103),(R (R Z4942 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1820,(R (R Z7116 u24 24) u88 88),Z1820,Z1820⟩,(R u113 Z2708 113),Z3793⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z5015 u12 12) u76 76),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u104 Z2067 104),(R Z7731 u64 64),(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R Z2888 u88 88),(R (R Z4079 u12 12) u76 76)⟩,⟨⟨(R Z1121 u24 24),(R Z5295 u124 124),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2269,(R u45 (R u29 Z3115 29) 45),Z4374⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4771,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u95 (R u93 Z1581 93) 95),Z6533,(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,(R u113 Z2517 113),Z3542⟩,⟨⟨(R u1 Z421 1),(R (R Z4960 u12 12) u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u104 Z1857 104),(R Z7382 u64 64),(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2770,Z3861⟩,⟨⟨Z921,(R (R (R Z5039 u12 12) u76 76) u124 124),Z921,Z921⟩,Z2151,Z2965,(R (R Z4102 u12 12) u76 76)⟩,⟨⟨(R u29 Z1260 29),Z5339,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u109 Z2313 109),(R (R Z3235 u31 31) u64 64),Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4603,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1369,Z5537,Z1369,Z1369⟩,(R u109 Z2363 109),Z3320⟩,⟨⟨(R u65 Z227 65),Z4861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6841,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2577 49),Z3647⟩,⟨⟨(R Z536 u12 12),(R (R Z4982 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1957,(R (R Z7637 u24 24) u88 88),Z1957,Z1957⟩,Z2796,Z3996⟩,⟨⟨Z991,Z5204,Z991,Z991⟩,Z2210,Z3006,Z4220⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4688,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1414,(R Z5650 u124 124),Z1414,Z1414⟩,(R u109 (R u103 Z2422 103) 109),Z3392⟩,⟨⟨(R u78 Z293 78),(R (R Z4928 u12 12) u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1762,(R (R Z7041 u24 24) u88 88),Z1762,Z1762⟩,Z2639,Z3756⟩,⟨⟨(R (R Z745 u16 16) u31 31),(R (R Z5001 u12 12) u76 76),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨(R u103 Z2021 103),(R (R Z7676 u24 24) u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2840,(R (R Z4064 u12 12) u76 76)⟩,⟨⟨(R Z1040 u88 88),Z5254,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2240,Z3054,Z4332⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4739 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1470 29),Z5797,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2505 49),Z3465⟩,⟨⟨Z353,(R (R Z4947 u12 12) u76 76),Z353,Z353⟩,⟨Z1827,(R (R Z7227 u24 24) u88 88),Z1827,Z1827⟩,Z2742,Z3821⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5019 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u104 Z2073 104),(R Z7740 u64 64),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u113 Z2927 113),(R (R Z4084 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1145 u85 85) u88 88) u94 94),(R Z5300 u124 124),(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,(R Z2290 u76 76),(R Z3179 u64 64),(R Z4412 u124 124)⟩⟩,⟨⟨⟨Z141,(R Z4781 u124 124),Z141,Z141⟩,⟨(R u95 (R u93 Z1591 93) 95),Z6766,(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,(R u49 Z2525 49),Z3574⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4964 u12 12) u76 76),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1868,(R (R Z7506 u24 24) u88 88),Z1868,Z1868⟩,Z2775,Z3873⟩,⟨⟨Z927,(R (R Z5043 u12 12) u76 76),Z927,Z927⟩,Z2159,Z2979,(R (R Z4106 u12 12) u76 76)⟩,⟨⟨Z1311,Z5375,Z1311,Z1311⟩,(R u109 Z2319 109),Z3245,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4612 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1376,Z5575,Z1376,Z1376⟩,(R u45 Z2383 45),Z3327⟩,⟨⟨Z260,Z4887,Z260,Z260⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6850,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2603 113),Z3672⟩,⟨⟨Z557,(R (R (R Z4988 u12 12) u76 76) u124 124),Z557,Z557⟩,⟨Z1969,(R (R (R Z7642 u24 24) u64 64) u88 88),Z1969,Z1969⟩,(R Z2813 u39 39),Z4028⟩,⟨⟨Z998,Z5208,Z998,Z998⟩,Z2219,Z3016,Z4248⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1422,Z5661,Z1422,Z1422⟩,(R (R Z2456 u40 40) u64 64),Z3399⟩,⟨⟨Z303,(R (R Z4933 u12 12) u76 76),Z303,Z303⟩,⟨(R u103 Z1796 103),(R (R Z7095 u24 24) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2652,Z3761⟩,⟨⟨(R u80 Z755 80),(R (R Z5006 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u104 (R u103 Z2059 103) 104),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R u104 Z2869 104),(R (R Z4070 u12 12) u76 76)⟩,⟨⟨(R u29 Z1057 29),Z5266,(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z2247,Z3062,Z4348⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4744 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u29 Z1483 29) u31 31),Z5806,(R (R u29 Z1483 29) u31 31),(R (R u29 Z1483 29) u31 31)⟩,(R u113 Z2509 113),Z3493⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z4951 u12 12) u76 76),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1834,Z7323,Z1834,Z1834⟩,Z2750,Z3829⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5024 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z2110 109),(R Z7781 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2949,(R (R Z4088 u12 12) u76 76)⟩,⟨⟨Z1161,Z5308,Z1161,Z1161⟩,(R u45 Z2297 45),Z3183,Z4475⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4814,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u95 (R u93 Z1595 93) 95),(R Z6805 u64 64),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,(R u49 Z2532 49),Z3596⟩,⟨⟨(R u78 Z491 78),(R (R Z4968 u12 12) u76 76),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u109 Z1906 109),(R (R Z7567 u24 24) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2779,Z3877⟩,⟨⟨Z934,(R (R Z5047 u12 12) u76 76),Z934,Z934⟩,Z2178,Z2991,(R (R (R Z4111 u12 12) u76 76) u124 124)⟩,⟨⟨Z1333,Z5401,Z1333,Z1333⟩,(R u45 Z2330 45),Z3294,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4655,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1385 u31 31),Z5598,(R Z1385 u31 31),(R Z1385 u31 31)⟩,(R u45 Z2395 45),Z3337⟩,⟨⟨(R u78 Z281 78),Z4903,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1734,(R Z6873 u64 64),Z1734,Z1734⟩,(R u113 Z2613 113),Z3708⟩,⟨⟨(R Z561 u76 76),(R (R Z4992 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z2820,Z4048⟩,⟨⟨Z1005,Z5228,Z1005,Z1005⟩,Z2229,Z3042,Z4266⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4727 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1431,(R Z5722 u124 124),Z1431,Z1431⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),Z3424⟩,⟨⟨Z317,(R (R Z4938 u12 12) u76 76),Z317,Z317⟩,⟨(R u103 Z1809 103),(R (R Z7111 u24 24) u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2675 u124 124),Z3767⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z5010 u12 12) u76 76),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z7716,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,Z2877,(R (R Z4074 u12 12) u76 76)⟩,⟨⟨(R Z1116 u24 24),(R Z5282 u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2254,Z3072,Z4362⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4748 u12 12) u76 76) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1505 29),Z5852,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2513 113),Z3528⟩,⟨⟨(R u104 (R u80 Z394 80) 104),(R (R Z4955 u12 12) u76 76),(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨(R u104 Z1849 104),(R (R Z7340 u24 24) u88 88),(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z2762,Z3852⟩,⟨⟨Z901,(R (R Z5028 u12 12) u76 76),Z901,Z901⟩,⟨(R u109 Z2122 109),Z7830,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2961,(R (R Z4097 u12 12) u76 76)⟩,⟨⟨(R (R Z1172 u24 24) u31 31),Z5333,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,(R u45 Z2303 45),(R (R Z3209 u94 94) u125 125),Z4506⟩⟩,⟨⟨⟨Z186,Z4831,Z186,Z186⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z6818 u24 24) u88 88),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,(R u113 Z2552 113),Z3616⟩,⟨⟨(R u78 Z503 78),(R (R Z4973 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1930,(R (R (R Z7577 u24 24) u64 64) u88 88),Z1930,Z1930⟩,Z2783,Z3881⟩,⟨⟨Z968,(R (R (R Z5051 u12 12) u76 76) u124 124),Z968,Z968⟩,Z2185,(R Z2995 u124 124),(R (R Z4115 u12 12) u76 76)⟩,⟨⟨(R (R Z1354 u89 89) u94 94),Z5430,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,(R u45 Z2335 45),Z3306,(R Z4580 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19267 ok19267)
