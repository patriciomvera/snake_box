import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s36171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144045712696983726) (lf 1044942874816839688) (lf 57349)) (node (lf 119307280507017) (lf 89620667826204) (lf 1044949475913236548) (lf 119307280507017)) (node (lf 65424633258023) (lf 1144014370574942262) (lf 65424633258023) (lf 65424633258023)) (node (lf 53331750395977) (lf 1008901981559586862) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 40134925950983) (lf 115457101795695841518534718) (lf 1107966880112705556) (lf 40134925950983)) (node (lf 1466531) (lf 900809546141335580) (lf 1466531) (lf 1466531)) (node (lf 1548467) (lf 7084360455804573614104) (lf 1548467) (lf 1548467)) (node (lf 119311441748167) (lf 1144024264971518024) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 9961448981879698046982) (lf 3244321) (lf 1107975676205760544) (lf 9961448981879698046982)) (node (lf 90673421184014633310388236) (lf 1008905279020490804) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 581699) (lf 8265042150715703230492) (lf 581699) (lf 581699)) (node (lf 1843421) (lf 882790749048438804) (lf 1843421) (lf 1843421))) (node (node (lf 117110136316053) (lf 3227975) (lf 972891879727824932) (lf 117110136316053)) (node (lf 35737416605737) (lf 864774701003046936) (lf 35737416605737) (lf 35737416605737)) (node (lf 7969930299079227113608) (lf 98963563118632) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852564549) (lf 891809493645049904) (lf 7852564549) (lf 7852564549)))) (node (node (node (lf 1597579) (lf 16443662515) (lf 6051198665889813790732) (lf 1597579)) (node (lf 1269899) (lf 109964250185800) (lf 1062977069367787600) (lf 1269899)) (node (lf 135802505322663) (lf 1144026465202847820) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008921229187940496) (lf 8265096207105371308084) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 684626317392527492) (lf 7584096321) (lf 127557845549076) (lf 684626317392527492)) (node (lf 8412526040113556504708) (lf 783715955963707422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094009373) (lf 7896125281440327368728) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061472918) (lf 1144037459111051360) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 10671480967) (lf 3424553) (lf 882806686598234144) (lf 10671480967)) (node (lf 130303739076749) (lf 954868679756505152) (lf 130303739076749) (lf 130303739076749)) (node (lf 117111747322053) (lf 900806791724859422) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 127553751924758) (lf 1843423) (lf 1843423))) (node (node (lf 47830836371475) (lf 3342673) (lf 6789194543922755797030) (lf 47830836371475)) (node (lf 105564995960976) (lf 1008892088102420508) (lf 105564995960976) (lf 105564995960976)) (node (lf 59928820162629) (lf 1008922871206674472) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798663) (lf 936856480001851419) (lf 7986798663) (lf 7986798663)))) (node (node (node (lf 11074084997) (lf 7986896951) (lf 8707601870102859120652) (lf 11074084997)) (node (lf 52229017165847) (lf 702645109250031640) (lf 52229017165847) (lf 52229017165847)) (node (lf 31339772715033) (lf 7822122132363240767512) (lf 31339772715033) (lf 31339772715033)) (node (lf 12544200348022960848916) (lf 8265096208204882935862) (lf 12544200348022960848916) (lf 12544200348022960848916))) (node (node (lf 1155085) (lf 3227913) (lf 7305649325995941199894) (lf 1155085)) (node (lf 26940786663461) (lf 107212987826206) (lf 26940786663461) (lf 26940786663461)) (node (lf 4228309023) (lf 7895918118056491204636) (lf 4228309023) (lf 4228309023)) (node (lf 1008925627905540248) (lf 1062934733338279944) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7674638247921714299016) (lf 3375413) (lf 127557308121120) (lf 7674638247921714299016)) (node (lf 34637770711055) (lf 954875276826345539) (lf 34637770711055) (lf 34637770711055)) (node (lf 118210990497927) (lf 819742001116659742) (lf 118210990497927) (lf 118210990497927)) (node (lf 123709890961617) (lf 14495776795) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 100615985488019) (lf 3539291) (lf 7231952435987167510576) (lf 100615985488019)) (node (lf 31339638464533) (lf 94567664025640) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323533) (lf 8265006130714777223212) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108541542600) (lf 127557308735568) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 4764852231) (lf 1144050110474928310) (lf 972867688995258382) (lf 4764852231)) (node (lf 53328528793625) (lf 1008889885857701912) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288703129) (lf 900803493189976088) (lf 106115288703129) (lf 106115288703129)) (node (lf 134704738771093) (lf 9371864829330008408128) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 112709673787525) (lf 3375385) (lf 127557845565462) (lf 112709673787525)) (node (lf 11745468587) (lf 1008900880973979692) (lf 11745468587) (lf 11745468587)) (node (lf 1581121) (lf 8264925057125391384604) (lf 1581121) (lf 1581121)) (node (lf 1827027) (lf 698140415144149006) (lf 1827027) (lf 1827027))) (node (node (lf 46731190542357) (lf 3440955) (lf 6789194542823244169252) (lf 46731190542357)) (node (lf 131403384971407) (lf 123156241973344) (lf 131403384971407) (lf 131403384971407)) (node (lf 128107132035271) (lf 9371900839435329765406) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876163) (lf 118758262923300) (lf 1876163) (lf 1876163))) (node (node (lf 18143619768329) (lf 3252619) (lf 9076689898154307928120) (lf 18143619768329)) (node (lf 134702859493557) (lf 954857688666898476) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027382927) (lf 7084369475098456277038) (lf 14027382927) (lf 14027382927)) (node (lf 15906726093) (lf 6493920521460625080328) (lf 15906726093) (lf 15906726093))))) (node (node (node (node (lf 155659) (lf 7584211025) (lf 8707754990291166740488) (lf 155659)) (node (lf 119309428007061) (lf 86871082819614) (lf 1062977068562481220) (lf 119309428007061)) (node (lf 93696104730989123407855638) (lf 963875883037933632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1513262256791060552) (lf 8264961099116549947444) (lf 1513262256791060552) (lf 1513262256791060552))) (node (node (lf 9740205143286557491204) (lf 140204243140798) (lf 7674584206371291693076) (lf 9740205143286557491204)) (node (lf 55528894308389) (lf 918841536836894748) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564843) (lf 7084369463003828371480) (lf 1564843) (lf 1564843)) (node (lf 122610110881943) (lf 963882477960216652) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 87420906365067) (lf 3227941) (lf 127554489204768) (lf 87420906365067)) (node (lf 97318390292621) (lf 864791188510081078) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630403) (lf 9371864809538799108124) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 118757658886164) (lf 14832803997) (lf 14832803997))) (node (node (lf 6641530511650192507012) (lf 3408201) (lf 9002947946860493013028) (lf 6641530511650192507012)) (node (lf 11215908654132681343016) (lf 1008889889079164952) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8560262142083443753096) (lf 1008906378532012072) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443580645) (lf 1071953478740197424) (lf 16443580645) (lf 16443580645)))) (node (node (node (lf 872488965) (lf 2007157) (lf 738667307118886924) (lf 872488965)) (node (lf 85837127537679366701088780) (lf 117657408553027) (lf 129757943103596) (lf 85837127537679366701088780)) (node (lf 9076653869361651925142) (lf 1008923973939626070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7718232147) (lf 1008905280094470196) (lf 7718232147) (lf 7718232147))) (node (node (lf 900803498022609030) (lf 3219847) (lf 738672804677025814) (lf 900803498022609030)) (node (lf 56628003282983) (lf 878307491057238046) (lf 56628003282983) (lf 56628003282983)) (node (lf 1581245) (lf 954846691403137048) (lf 1581245) (lf 1581245)) (node (lf 119311441764505) (lf 698140414741495816) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 79724190736521) (lf 3440941) (lf 1062950674377408544) (lf 79724190736521)) (node (lf 8707709976289488486540) (lf 1008913531800387648) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8412670172896167502018) (lf 1144001175226744862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587351) (lf 91269867290656) (lf 17114587351) (lf 17114587351))) (node (node (lf 84022336846697872777953286) (lf 3473749) (lf 8781442903887011250214) (lf 84022336846697872777953286)) (node (lf 7717969971) (lf 774706006990356510) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114947140) (lf 1144031961552699432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577798375) (lf 118760410406980) (lf 16577798375) (lf 16577798375)))) (node (node (node (lf 13221601413) (lf 7986667575) (lf 7674737324360576057356) (lf 13221601413)) (node (lf 86441664369572614550798358) (lf 89620398538776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362543157) (lf 711652306692849688) (lf 4362543157) (lf 4362543157)) (node (lf 12544308438262509764628) (lf 963870383332311094) (lf 12544308438262509764628) (lf 12544308438262509764628))) (node (node (lf 42334217805837) (lf 3178765) (lf 9076536757075279380502) (lf 42334217805837)) (node (lf 26940786663433) (lf 95668450738216) (lf 26940786663433) (lf 26940786663433)) (node (lf 8523341855) (lf 774704900767809564) (lf 8523341855) (lf 8523341855)) (node (lf 761931) (lf 698139315498287116) (lf 761931) (lf 761931))) (node (node (lf 1204243) (lf 3506485) (lf 135254426697760) (lf 1204243)) (node (lf 91277957880799342247591950) (lf 112163273179212) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8486466154191170060422) (lf 8265006123018195828766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709958062288) (lf 130852286480416) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 118209782210711) (lf 3440993) (lf 1044942877501194288) (lf 118209782210711)) (node (lf 93089501971846011145191444) (lf 105562780467240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306960629901) (lf 900814490990870572) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976939) (lf 15571026075) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 9597689991) (lf 958521) (lf 1062977064938602510) (lf 9597689991)) (node (lf 53330676293661) (lf 711654507528044572) (lf 53330676293661) (lf 53330676293661)) (node (lf 101717040857240) (lf 7084324427007554584600) (lf 101717040857240) (lf 101717040857240)) (node (lf 9003002018649834406084) (lf 8265105220901695832128) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 95118293049477) (lf 3375389) (lf 9076861016248450646038) (lf 95118293049477)) (node (lf 15772016811) (lf 864786790463569966) (lf 15772016811) (lf 15772016811)) (node (lf 4362477601) (lf 810733702350274588) (lf 4362477601) (lf 4362477601)) (node (lf 1728667) (lf 792718756098211854) (lf 1728667) (lf 1728667))) (node (node (lf 46732801122309) (lf 3350935) (lf 7674674287159932289060) (lf 46732801122309)) (node (lf 131404458745999) (lf 1144037459110920259) (lf 131404458745999) (lf 131404458745999)) (node (lf 128106595147913) (lf 1008893185466564638) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892547) (lf 1107975678689460260) (lf 1892547) (lf 1892547))) (node (node (lf 31338296188949) (lf 3449251) (lf 1062977067757174840) (lf 31338296188949)) (node (lf 134702322458773) (lf 1008901983707070510) (lf 134702322458773) (lf 134702322458773)) (node (lf 13624729743) (lf 7527136368864564609070) (lf 13624729743) (lf 13624729743)) (node (lf 15906480301) (lf 127552475889672) (lf 15906480301) (lf 15906480301))))) (node (node (node (node (lf 1204357) (lf 7584194609) (lf 9076734907762302648328) (lf 1204357)) (node (lf 972878684850667668) (lf 94567664214060) (lf 8707800060372300988486) (lf 972878684850667668)) (node (lf 101717107957911) (lf 918844284810657864) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101206733) (lf 8265006135112823734324) (lf 15101206733) (lf 15101206733))) (node (node (lf 9740205152083657170948) (lf 1040481) (lf 1044926382947483668) (lf 9740205152083657170948)) (node (lf 88255274414894044026257412) (lf 1008895937198424092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1400987) (lf 7379562404179991855128) (lf 1400987) (lf 1400987)) (node (lf 135804116164807) (lf 8265105231896812109908) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 9731956871) (lf 3162407) (lf 1107976775717404704) (lf 9731956871)) (node (lf 130303739125901) (lf 1008906378532118582) (lf 130303739125901) (lf 130303739125901)) (node (lf 46734412161093) (lf 9371909845535072895004) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 82471626735638) (lf 1826911) (lf 1826911))) (node (node (lf 7822230220957683957892) (lf 3391821) (lf 1071975469576732708) (lf 7822230220957683957892)) (node (lf 106114751783085) (lf 85771570970652) (lf 106114751783085) (lf 106114751783085)) (node (lf 15772262603) (lf 1008911876090232872) (lf 15772262603) (lf 15772262603)) (node (lf 15906676933) (lf 936849887965347896) (lf 15906676933) (lf 15906676933)))) (node (node (node (lf 1409392645) (lf 7852433461) (lf 1062926485121400844) (lf 1409392645)) (node (lf 103914386137229) (lf 9664593955) (lf 1108015265201700972) (lf 103914386137229)) (node (lf 1515577) (lf 1144037460319125600) (lf 1515577) (lf 1515577)) (node (lf 14295916691) (lf 8265006136212335362102) (lf 14295916691) (lf 14295916691))) (node (node (lf 2885804043) (lf 3326211) (lf 118757322391574) (lf 2885804043)) (node (lf 88859811120685952352403462) (lf 900827138461597726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12684992669) (lf 1008889886931681304) (lf 12684992669) (lf 12684992669)) (node (lf 123709622493385) (lf 792718755695558664) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 114908697059465) (lf 3359023) (lf 127556502716448) (lf 114908697059465)) (node (lf 26941189349415) (lf 1144019866924638272) (lf 26941189349415) (lf 26941189349415)) (node (lf 8412670172895966150788) (lf 8264925058224903012382) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587295) (lf 101163324604448) (lf 17114587295) (lf 17114587295))) (node (node (lf 100615582834835) (lf 3408215) (lf 8781478932684030279718) (lf 100615582834835)) (node (lf 16308936883) (lf 864777999537930270) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939107644646129676) (lf 6715398563727063498796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911047) (lf 1107993270875504708) (lf 16040911047) (lf 16040911047)))) (node (node (node (lf 7231862348606289805445) (lf 140204310421687) (lf 6051198666989325418510) (lf 7231862348606289805445)) (node (lf 999886538786652302) (lf 878307490654584856) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35737953443865) (lf 7526983234382605828120) (lf 35737953443865) (lf 35737953443865)) (node (lf 134704470319301) (lf 7527172407557188288576) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 9887797121271134789636) (lf 3293453) (lf 6789194535126662774806) (lf 9887797121271134789636)) (node (lf 31338833158153) (lf 123151745310760) (lf 31338833158153) (lf 31338833158153)) (node (lf 17114341567) (lf 85769423487004) (lf 17114341567) (lf 17114341567)) (node (lf 1007711) (lf 792718755963994124) (lf 1007711) (lf 1007711))) (node (node (lf 14161191059) (lf 3424567) (lf 1108015258624950304) (lf 14161191059)) (node (lf 97318524510351) (lf 1008922877850550356) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535120453641) (lf 7896107270340352737310) (lf 44535120453641) (lf 44535120453641)) (node (lf 827459) (lf 747687708499165220) (lf 827459) (lf 827459))) (node (node (lf 7896026205551489900690) (lf 3309923) (lf 1062977067220303920) (lf 7896026205551489900690)) (node (lf 101716973740197) (lf 117657408553000) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132620) (lf 954857686519414828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 134155989114996) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 10134610055) (lf 16443613373) (lf 6493929535256949604372) (lf 10134610055)) (node (lf 10625756967207516225560) (lf 878296495806578716) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 499755) (lf 7895981166252251250712) (lf 499755) (lf 499755)) (node (lf 1761367) (lf 1144019866925006912) (lf 1761367) (lf 1761367))) (node (node (lf 7526974222789667537028) (lf 3490077) (lf 828752495148040224) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 1008901984982138926) (lf 24741897609229) (lf 24741897609229)) (node (lf 869299194305118384) (lf 819740901605031964) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510321749) (lf 891797947900542990) (lf 6510321749) (lf 6510321749))) (node (node (lf 117108257235091) (lf 3547567) (lf 7305793448880598712356) (lf 117108257235091)) (node (lf 8781505959233624260750) (lf 139651063988336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906181) (lf 1008900880973791272) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925283) (lf 891803996086911014) (lf 1925283) (lf 1925283))) (node (node (lf 10330428900450345598996) (lf 3416479) (lf 9003074058645175894072) (lf 10330428900450345598996)) (node (lf 9002839869819446395028) (lf 954862086713409588) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040845455) (lf 8265042160611307880494) (lf 16040845455) (lf 16040845455)) (node (lf 69826438324271) (lf 1044925282630533128) (lf 69826438324271) (lf 69826438324271))))) (node (node (node (node (lf 1204359) (lf 7986913395) (lf 1108013060809736200) (lf 1204359)) (node (lf 253979) (lf 105564056191040) (lf 1108013064970485830) (lf 253979)) (node (lf 135802102669479) (lf 1144024266179592264) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101206673) (lf 8265042163909842763828) (lf 15101206673) (lf 15101206673))) (node (node (lf 84122371432581) (lf 8523620417) (lf 1044936278552281108) (lf 84122371432581)) (node (lf 810742502000967812) (lf 107212853608476) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362575917) (lf 9371810764144247308312) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061571270) (lf 1144030862041284692) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 96217938911371) (lf 3309863) (lf 118759067353120) (lf 96217938911371)) (node (lf 103915728511117) (lf 900825489529700416) (lf 103915728511117) (lf 103915728511117)) (node (lf 97926090784102505085681668) (lf 783713199668396062) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523604055) (lf 828747553654112278) (lf 8523604055) (lf 8523604055))) (node (node (lf 30238650343447) (lf 3539277) (lf 1071984265669754916) (lf 30238650343447)) (node (lf 864788446912544912) (lf 864776900026302492) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1679437) (lf 109958679560232) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 1071957876786708536) (lf 15369543845) (lf 15369543845)))) (node (node (node (lf 4630683653) (lf 16443547829) (lf 7305649320498383061004) (lf 4630683653)) (node (lf 990895282651873420) (lf 139648916652158) (lf 9076870070726705397868) (lf 990895282651873420)) (node (lf 3825655861) (lf 6420169582758764707864) (lf 3825655861) (lf 3825655861)) (node (lf 1744981) (lf 900819988549009462) (lf 1744981) (lf 1744981))) (node (node (lf 13624254603) (lf 3547567) (lf 1107967979624333334) (lf 13624254603)) (node (lf 1035927981531652258) (lf 963857187447791646) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4362592311) (lf 6715326497336932417564) (lf 4362592311) (lf 4362592311)) (node (lf 1008925627905638600) (lf 891797947497889800) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 114910844559501) (lf 3506479) (lf 1062958370958917664) (lf 114910844559501)) (node (lf 61026184060967) (lf 963880277192015939) (lf 61026184060967) (lf 61026184060967)) (node (lf 12027736542807803314182) (lf 810734801861902366) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6510321697) (lf 108856349032475) (lf 6510321697) (lf 6510321697))) (node (node (lf 118208171548823) (lf 3359067) (lf 127557845696550) (lf 118208171548823)) (node (lf 1482805) (lf 963857191340261406) (lf 1482805) (lf 1482805)) (node (lf 130305886871749) (lf 810742498443296812) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 1071965573368102982) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 2617319431) (lf 1144050111280365782) (lf 1107963581577822222) (lf 2617319431)) (node (lf 18144022470681) (lf 918841536568459288) (lf 18144022470681) (lf 18144022470681)) (node (lf 94298575369917379513745432) (lf 783709901133512728) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 134705007239381) (lf 900825486107148352) (lf 134705007239381) (lf 134705007239381))) (node (node (lf 95118293049483) (lf 3260687) (lf 9076626829067826954262) (lf 95118293049483)) (node (lf 1400875) (lf 139646432993320) (lf 1400875) (lf 1400875)) (node (lf 12819226783) (lf 774704905331245084) (lf 12819226783) (lf 12819226783)) (node (lf 1827037) (lf 936833944040112140) (lf 1827037) (lf 1827037))) (node (node (lf 1220629) (lf 3277113) (lf 7674593222366639472676) (lf 1220629)) (node (lf 131403519221927) (lf 1008923977362178134) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502125765) (lf 8265060166213724373022) (lf 119310502125765) (lf 119310502125765)) (node (lf 106994141370981130044981282) (lf 828752501791981604) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1253401) (lf 3285391) (lf 1044942878038065208) (lf 1253401)) (node (lf 134702322573477) (lf 783720902826508332) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040730827) (lf 9371954890327439704108) (lf 16040730827) (lf 16040730827)) (node (lf 59930564993069) (lf 1108015258960576620) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 13355901063) (lf 15839494332) (lf 747678904554356756) (lf 13355901063)) (node (lf 417827) (lf 819740898585133084) (lf 417827) (lf 417827)) (node (lf 1007679) (lf 8264925054926368129048) (lf 1007679) (lf 1007679)) (node (lf 12618104422856248672278) (lf 954873079682203720) (lf 12618104422856248672278) (lf 12618104422856248672278))) (node (node (lf 7527046286980976582788) (lf 3440927) (lf 118758261948448) (lf 7527046286980976582788)) (node (lf 59926672416781) (lf 107214061568046) (lf 59926672416781) (lf 59926672416781)) (node (lf 106115624272048) (lf 8265006121918684200988) (lf 106115624272048) (lf 106115624272048)) (node (lf 6241820701) (lf 1071941932995690510) (lf 6241820701) (lf 6241820701))) (node (node (lf 99516339658901) (lf 3293509) (lf 7674737337554715590692) (lf 99516339658901)) (node (lf 62125695688749) (lf 774702708455473176) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311039013001) (lf 95665028186152) (lf 119311039013001) (lf 119311039013001)) (node (lf 1876069) (lf 1071947981182058534) (lf 1876069) (lf 1876069))) (node (node (lf 84122774184073) (lf 3441023) (lf 1044943978355015748) (lf 84122774184073)) (node (lf 31339772698647) (lf 864791193677463606) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071978771065159822) (lf 918829989012013102) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718439) (lf 1044931879700398088) (lf 17114718439) (lf 17114718439)))))) (node (node (node (node (node (lf 90117) (lf 7584211053) (lf 8707745983091911983112) (lf 90117)) (node (lf 119309428007063) (lf 85771571191836) (lf 8707800059272789360708) (lf 119309428007063)) (node (lf 65424633159703) (lf 900825488254632000) (lf 65424633159703) (lf 65424633159703)) (node (lf 62127843418185) (lf 9371954891426951331886) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 22541666164741) (lf 140204310388927) (lf 6789140490831622602772) (lf 22541666164741)) (node (lf 1351717) (lf 900805692213452828) (lf 1351717) (lf 1351717)) (node (lf 1548459) (lf 7379508360984463310872) (lf 1548459) (lf 1548459)) (node (lf 135804250415315) (lf 8265096220299510841420) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 1215988393071165446) (lf 3277089) (lf 792724797103849504) (lf 1215988393071165446)) (node (lf 90673421238059478307651596) (lf 1008913530995081268) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 614467) (lf 900805694897848348) (lf 614467) (lf 614467)) (node (lf 15101304989) (lf 882786899080019988) (lf 15101304989) (lf 15101304989))) (node (node (lf 99516339626117) (lf 3260743) (lf 1044949473765752868) (lf 99516339626117)) (node (lf 62125695672361) (lf 900803498022076440) (lf 62125695672361) (lf 62125695672361)) (node (lf 8560226109437932765320) (lf 864791188308672552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7852564517) (lf 936845489918836784) (lf 7852564517) (lf 7852564517)))) (node (node (node (lf 1597587) (lf 16577880275) (lf 6789068428839538032652) (lf 1597587)) (node (lf 1286173) (lf 112159850332227) (lf 1099005866386817104) (lf 1286173)) (node (lf 135801968320663) (lf 1008922874427998292) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728595) (lf 954862084565925940) (lf 1728595) (lf 1728595))) (node (node (lf 7379382255801213173892) (lf 3162371) (lf 1062977065341255700) (lf 7379382255801213173892)) (node (lf 1368103) (lf 819741998096760862) (lf 1368103) (lf 1368103)) (node (lf 12953559221) (lf 8265060162915189489688) (lf 12953559221) (lf 12953559221)) (node (lf 9076798001593970114710) (lf 698134917183275016) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 11745222791) (lf 3457321) (lf 891813885987192864) (lf 11745222791)) (node (lf 6936768500368374268044) (lf 963875879145463872) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713432342661) (lf 963857187447570462) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114603743) (lf 1071941933532561430) (lf 17114603743) (lf 17114603743))) (node (node (lf 47832446984211) (lf 3375445) (lf 7674638259462424887334) (lf 47832446984211)) (node (lf 105564995944592) (lf 85771571560476) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535388872717) (lf 116555749425192) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798631) (lf 936856485035114564) (lf 7986798631) (lf 7986798631)))) (node (node (node (lf 13221568645) (lf 8523800663) (lf 6789149493632830849036) (lf 13221568645)) (node (lf 34636696838159) (lf 878287699444989976) (lf 34636696838159) (lf 34636696838159)) (node (lf 3825655849) (lf 7895909108658213191704) (lf 3825655849) (lf 3825655849)) (node (lf 12544308438262509879316) (lf 954863184077553718) (lf 12544308438262509879316) (lf 12544308438262509879316))) (node (node (lf 24740957888523) (lf 3260681) (lf 7674584207470803320854) (lf 24740957888523)) (node (lf 31338833174565) (lf 1144001175226966046) (lf 31338833174565) (lf 31338833174565)) (node (lf 8523341879) (lf 8264852999531353325596) (lf 8523341879) (lf 8523341879)) (node (lf 1008925627771322520) (lf 1071941932593037320) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 936845489248256140) (lf 3391797) (lf 1107999865461932064) (lf 936845489248256140)) (node (lf 61026049777679) (lf 1008918473160097859) (lf 61026049777679) (lf 61026049777679)) (node (lf 15503909063) (lf 7379562407478526738462) (lf 15503909063) (lf 15503909063)) (node (lf 1013431976714764496) (lf 14496784416) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 118208171532435) (lf 3318163) (lf 972878686393401392) (lf 118208171532435)) (node (lf 64325255864357) (lf 95667175669800) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306960629957) (lf 864785693971841068) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638249672) (lf 1071971070926241872) (lf 15638249672) (lf 15638249672)))) (node (node (node (lf 2617434119) (lf 974965) (lf 1044925283033186318) (lf 2617434119)) (node (lf 53330676293663) (lf 1008913529116033048) (lf 53330676293663) (lf 53330676293663)) (node (lf 864792845495992472) (lf 1008889885857480728) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 134705007206597) (lf 8265096213702441074752) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 95118293082253) (lf 3408153) (lf 1108004265656238102) (lf 95118293082253)) (node (lf 11611234443) (lf 94565516730412) (lf 11611234443) (lf 11611234443)) (node (lf 35737953509409) (lf 783712104586002460) (lf 35737953509409) (lf 35737953509409)) (node (lf 1827019) (lf 85221680873486) (lf 1827019) (lf 1827019))) (node (node (lf 46732801155093) (lf 3473723) (lf 7674638258362913259556) (lf 46732801155093)) (node (lf 105015105872015) (lf 123152819290179) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912455614601) (lf 8265105202209998159902) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876131) (lf 127554355945508) (lf 1876131) (lf 1876131))) (node (node (lf 31338296188951) (lf 3309943) (lf 1044949475107930168) (lf 31338296188951)) (node (lf 101716973625493) (lf 1008900884195442732) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040845521) (lf 7896026214343152943150) (lf 16040845521) (lf 16040845521)) (node (lf 15906726061) (lf 738665108095631368) (lf 15906726061) (lf 15906726061))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7584210993) (lf 9076689871766028861448) (lf 77978150488493595035746308)) (node (lf 119309428007049) (lf 107212988088350) (lf 1108013064836268100) (lf 119309428007049)) (node (lf 93696104703966975552176150) (lf 1008911879311720512) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1513271052884082760) (lf 819754095744565300) (lf 1513271052884082760) (lf 1513271052884082760))) (node (node (lf 9740205152082650513412) (lf 140203706269886) (lf 972867689397911572) (lf 9740205152082650513412)) (node (lf 88253503491431971867082756) (lf 954848888547205148) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564827) (lf 8264961083723387158552) (lf 1564827) (lf 1564827)) (node (lf 135804250415303) (lf 1008918474234003532) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 9731956875) (lf 3260709) (lf 1062940778772611104) (lf 9731956875)) (node (lf 130304007577771) (lf 900819991971561526) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663171) (lf 8265096193911231774748) (lf 1663171) (lf 1663171)) (node (lf 1810637) (lf 127553751908372) (lf 1810637) (lf 1810637))) (node (node (lf 7822122132367603810436) (lf 3457353) (lf 9076734923155465437220) (lf 7822122132367603810436)) (node (lf 11216124826914795126824) (lf 83572548304920) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1663051) (lf 100063074762792) (lf 1663051) (lf 1663051)) (node (lf 15638241477) (lf 1107982275759226928) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 1409359877) (lf 7852679253) (lf 792710503452639244) (lf 1409359877)) (node (lf 85837127663781805736280084) (lf 123156242235488) (lf 134155989614708) (lf 85837127663781805736280084)) (node (lf 9076626847213796245654) (lf 117657408766038) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839151123) (lf 9371954894725486215220) (lf 5839151123) (lf 5839151123))) (node (node (lf 900803498022609028) (lf 3227907) (lf 792716001010778134) (lf 900803498022609028)) (node (lf 88858040197222780681601030) (lf 900806791724818462) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685058221) (lf 8265105198911463276568) (lf 12685058221) (lf 12685058221)) (node (lf 123709622509769) (lf 85221278220296) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 97316511015053) (lf 3457325) (lf 1107986671322202144) (lf 97316511015053)) (node (lf 8707709974640019669132) (lf 105564055928896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7822338331541218279556) (lf 8264916051025648255006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038111) (lf 91267719807008) (lf 14967038111) (lf 14967038111))) (node (node (lf 84023517546404981246148614) (lf 3490133) (lf 9076590809066900946982) (lf 84023517546404981246148614)) (node (lf 92487031301390908245950482) (lf 783713206245113886) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344237589254090412032012) (lf 123152819290152) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257863) (lf 118760410144836) (lf 15638257863) (lf 15638257863)))) (node (node (node (lf 11074183301) (lf 69826975031351) (lf 1044949472155140108) (lf 11074183301)) (node (lf 86441664369572614550798350) (lf 107212584583192) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 31339638497305) (lf 6715326495137909162008) (lf 31339638497305) (lf 31339638497305)) (node (lf 119311307530437) (lf 1008906379606097974) (lf 119311307530437) (lf 119311307530437))) (node (node (lf 9887652997285959254020) (lf 3195149) (lf 6494001593950499291158) (lf 9887652997285959254020)) (node (lf 31338833174537) (lf 107214061027368) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575607) (lf 783712100156768284) (lf 12953575607) (lf 12953575607)) (node (lf 1007709) (lf 85221546655756) (lf 1007709) (lf 1007709))) (node (node (lf 1543675923) (lf 3522869) (lf 129757942218784) (lf 1543675923)) (node (lf 91277957943850287122169870) (lf 1144026463994478659) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1646665) (lf 864777997390446622) (lf 1646665) (lf 1646665)) (node (lf 123709823844560) (lf 135247849324571) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 118209782145159) (lf 3514795) (lf 1044943977012838448) (lf 118209782145159)) (node (lf 93091568025198314593337380) (lf 109960827043880) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898132676) (lf 7822338316140471222316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 130856380489838) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 10134560903) (lf 206716105818168) (lf 9076861011850404134926) (lf 10134560903)) (node (lf 53330676293657) (lf 878288799225069596) (lf 53330676293657) (lf 53330676293657)) (node (lf 105565532897432) (lf 7379472332187444281368) (lf 105565532897432) (lf 105565532897432)) (node (lf 8117540287063797563540) (lf 963875880890449984) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 112710479093893) (lf 3391773) (lf 9076870023447705403414) (lf 112710479093893)) (node (lf 8633859947400709554314) (lf 900815593925050414) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 96716463925156082222497824) (lf 7379517370382741323804) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1663131) (lf 828747553117241358) (lf 1663131) (lf 1663131))) (node (node (lf 83418980840614172431630340) (lf 3375425) (lf 972878685588095012) (lf 83418980840614172431630340)) (node (lf 7010555477762724118670) (lf 1144037463741677664) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311039013061) (lf 9371954882630858309662) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892515) (lf 792724804284579878) (lf 1892515) (lf 1892515))) (node (node (lf 31337759285257) (lf 3539321) (lf 1071984267011932216) (lf 31337759285257)) (node (lf 6936804533563976614036) (lf 95667176210478) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040681615) (lf 8265006131814288850990) (lf 16040681615) (lf 16040681615)) (node (lf 1067481769849749676) (lf 1098953083653980168) (lf 1067481769849749676) (lf 1067481769849749676))))) (node (node (node (node (lf 1335429) (lf 62129722499121) (lf 127557845450760) (lf 1335429)) (node (lf 972878684850667656) (lf 95668451541038) (lf 9076734941847163109446) (lf 972878684850667656)) (node (lf 135802102669491) (lf 954873081829687368) (lf 135802102669491) (lf 135802102669491)) (node (lf 14027432081) (lf 864790092018352180) (lf 14027432081) (lf 14027432081))) (node (node (lf 84122371432583) (lf 1040449) (lf 6789194534027151147028) (lf 84122371432583)) (node (lf 99517413499013) (lf 1008892084880957468) (lf 99517413499013) (lf 99517413499013)) (node (lf 855787295240175770) (lf 7527136356769936703512) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 118211661586583) (lf 963886876006727764) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 96217938927759) (lf 3211559) (lf 828759092217905184) (lf 96217938927759)) (node (lf 103915728511141) (lf 1008913531129298998) (lf 103915728511141) (lf 103915728511141)) (node (lf 46734143692805) (lf 1008892085954936860) (lf 46734143692805) (lf 46734143692805)) (node (lf 6510338135) (lf 738675561106538518) (lf 6510338135) (lf 6510338135))) (node (node (lf 7822230220957885309060) (lf 3440973) (lf 1098997067341004836) (lf 7822230220957885309060)) (node (lf 97318524526737) (lf 774704907478728732) (lf 97318524526737) (lf 97318524526737)) (node (lf 13758980235) (lf 918844280247222312) (lf 13758980235) (lf 13758980235)) (node (lf 15906676901) (lf 118759605100600) (lf 15906676901) (lf 15906676901)))) (node (node (node (lf 2483134469) (lf 16443662549) (lf 1107962482066194444) (lf 2483134469)) (node (lf 846763051944411276) (lf 10939924592) (lf 1071986469256413292) (lf 846763051944411276)) (node (lf 35737953558581) (lf 139647641436272) (lf 35737953558581) (lf 35737953558581)) (node (lf 16309215443) (lf 864791191529979958) (lf 16309215443) (lf 16309215443))) (node (node (lf 5033287691) (lf 3350935) (lf 127553415413782) (lf 5033287691)) (node (lf 100617059360903) (lf 918821190502998046) (lf 100617059360903) (lf 100617059360903)) (node (lf 1548461) (lf 9371954879332323426328) (lf 1548461) (lf 1548461)) (node (lf 123709622493337) (lf 828747552714588168) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 114910844559503) (lf 3408175) (lf 1107993268392067104) (lf 114910844559503)) (node (lf 26941189349391) (lf 1144021520621748288) (lf 26941189349391) (lf 26941189349391)) (node (lf 1630279) (lf 783713204097630238) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 107756703186971) (lf 1843297) (lf 1843297))) (node (node (lf 118207768879251) (lf 3424599) (lf 9076626837863919976486) (lf 118207768879251)) (node (lf 12282388627) (lf 900806796556959774) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114897932) (lf 8264925065921484406828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911015) (lf 936857584546742342) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 1105927) (lf 140204310323415) (lf 738668406630514702) (lf 1105927)) (node (lf 999903581552459926) (lf 900809545872900120) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362543145) (lf 7895918115857467949080) (lf 4362543145) (lf 4362543145)) (node (lf 117112149942421) (lf 7822320312737077985344) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 86321394720907) (lf 3162383) (lf 972874286601994262) (lf 86321394720907)) (node (lf 31339370061833) (lf 123158389325864) (lf 31339370061833) (lf 31339370061833)) (node (lf 12819292335) (lf 6641602571436743295004) (lf 12819292335) (lf 12819292335)) (node (lf 680011) (lf 828747552983023628) (lf 680011) (lf 680011))) (node (node (lf 12013723795) (lf 3473719) (lf 1108016358136594464) (lf 12013723795)) (node (lf 131403519221931) (lf 116555749425219) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535120437257) (lf 8265042151815214858270) (lf 44535120437257) (lf 44535120437257)) (node (lf 827427) (lf 747687706351681572) (lf 827427) (lf 827427))) (node (node (lf 7896026202252887867526) (lf 3342691) (lf 1071984266475061296) (lf 7896026202252887867526)) (node (lf 101716973740181) (lf 123154966773800) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854107422429315212) (lf 8265105209906579554348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 135255500742774) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 11208351879) (lf 16376496348) (lf 972859992816402452) (lf 11208351879)) (node (lf 10625756967207516209176) (lf 783715955829489692) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1007677) (lf 8264916047727113371672) (lf 1007677) (lf 1007677)) (node (lf 65426780905495) (lf 7822338331533634011208) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 7527046280383705464964) (lf 3522845) (lf 882795691481792544) (lf 7527046280383705464964)) (node (lf 59926403964965) (lf 1008901980485607470) (lf 59926403964965) (lf 59926403964965)) (node (lf 869299194305118384) (lf 9371765730346996776988) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6510321741) (lf 936833944174329870) (lf 6510321741) (lf 6510321741))) (node (node (lf 99516339626131) (lf 3178821) (lf 7674728330355460833316) (lf 99516339626131)) (node (lf 1450033) (lf 702645114417414168) (lf 1450033) (lf 1450033)) (node (lf 119310502109321) (lf 900815587817930792) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990851) (lf 936839992360697894) (lf 1990851) (lf 1990851))) (node (node (lf 10330428896601853558792) (lf 3359103) (lf 9076861034940148318264) (lf 10330428896601853558792)) (node (lf 9002857884217955877012) (lf 1008905282241953844) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1071978771065159878) (lf 900815590502498350) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 69826438291503) (lf 1044926382142177288) (lf 69826438291503) (lf 69826438291503))))) (node (node (node (node (lf 1335431) (lf 111830139851395719213236274) (lf 9076861008551869251592) (lf 1335431)) (node (lf 1286299) (lf 105562780491840) (lf 9076861042636729712710) (lf 1286299)) (node (lf 135802102669463) (lf 963882480107700300) (lf 135802102669463) (lf 135802102669463)) (node (lf 114912724066449) (lf 900818889037381684) (lf 114912724066449) (lf 114912724066449))) (node (node (lf 110510650499205) (lf 925793) (lf 8707691946493453205524) (lf 110510650499205)) (node (lf 1026919682631049378) (lf 1144000075715338268) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362575901) (lf 8265042148516679974936) (lf 4362575901) (lf 4362575901)) (node (lf 8191327264458147414166) (lf 1008923971792142422) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 10671480971) (lf 3326247) (lf 127555160375328) (lf 10671480971)) (node (lf 130304812916909) (lf 900827140743299136) (lf 130304812916909) (lf 130304812916909)) (node (lf 97926681079912863791333380) (lf 810734797835272222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376054815) (lf 882787998591647766) (lf 6376054815) (lf 6376054815))) (node (node (lf 47830836387863) (lf 3178833) (lf 1099005863434027044) (lf 47830836387863)) (node (lf 105564995961004) (lf 900805697045331996) (lf 105564995961004) (lf 105564995961004)) (node (lf 59928551710789) (lf 1144024264971190312) (lf 59928551710789) (lf 59928551710789)) (node (lf 1892455) (lf 891820483057057819) (lf 1892455) (lf 1892455)))) (node (node (node (lf 4630814725) (lf 16443416757) (lf 7674584201973245181964) (lf 4630814725)) (node (lf 8117414155484147122316) (lf 139647641436227) (lf 9076897092324469669996) (lf 8117414155484147122316)) (node (lf 35737953558569) (lf 7084252369413516525592) (lf 35737953558569) (lf 35737953558569)) (node (lf 46734814781461) (lf 9371846809433940754486) (lf 46734814781461) (lf 46734814781461))) (node (node (lf 11476787339) (lf 3383707) (lf 6125057705276382412822) (lf 11476787339)) (node (lf 1035923583015338118) (lf 1008893184392585246) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4362592303) (lf 7084261378811794538524) (lf 4362592303) (lf 4362592303)) (node (lf 8265118743802991411352) (lf 936833943771676680) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 114910844559497) (lf 3178801) (lf 1098987168514752544) (lf 114910844559497)) (node (lf 61026184060943) (lf 1008916280780783688) (lf 61026184060943) (lf 61026184060943)) (node (lf 98531217821732469624815622) (lf 7379517371482252951582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510223393) (lf 108862053597216) (lf 6510223393) (lf 6510223393))) (node (node (lf 100615582834823) (lf 3391835) (lf 1062977066549215270) (lf 100615582834823)) (node (lf 31339638579237) (lf 1008893187614048286) (lf 31339638579237) (lf 31339638579237)) (node (lf 112713566560397) (lf 8264961094718503436332) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108541542600) (lf 1098987171132375110) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 4764803079) (lf 1144050111280365750) (lf 7231862345302922264590) (lf 4764803079)) (node (lf 35736342749213) (lf 954846689523949592) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115288719541) (lf 810731499300388888) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510599237781) (lf 9371846814931498893376) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 112710479093899) (lf 3277077) (lf 1044942875756363798) (lf 112710479093899)) (node (lf 3154485291) (lf 783720904101576748) (lf 3154485291) (lf 3154485291)) (node (lf 17114325167) (lf 6715398554930970476572) (lf 17114325167) (lf 17114325167)) (node (lf 1810643) (lf 118757658820620) (lf 1810643) (lf 1810643))) (node (node (lf 15944596496403) (lf 3309881) (lf 972868789983297572) (lf 15944596496403)) (node (lf 131403519221903) (lf 117655261069379) (lf 131403519221903) (lf 131403519221903)) (node (lf 128106595147973) (lf 918821192918990878) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892581) (lf 882795697320525860) (lf 1892581) (lf 1892581))) (node (node (lf 18143619768341) (lf 3482023) (lf 9002893914660080746552) (lf 18143619768341)) (node (lf 134702322573461) (lf 864785696119324716) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027415695) (lf 1144008871808729132) (lf 14027415695) (lf 14027415695)) (node (lf 62129722466349) (lf 1099009161364930670) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 13356032135) (lf 134156258083004) (lf 828743699054985236) (lf 13356032135)) (node (lf 1351843) (lf 864780749122306076) (lf 1351843) (lf 1351843)) (node (lf 417835) (lf 783709905562746904) (lf 417835) (lf 417835)) (node (lf 12618104419007622332438) (lf 963880278936961096) (lf 12618104419007622332438) (lf 12618104419007622332438))) (node (node (lf 1171471) (lf 3473695) (lf 127554354970656) (lf 1171471)) (node (lf 59926403915789) (lf 954862082686738484) (lf 59926403915789) (lf 59926403915789)) (node (lf 106115490054320) (lf 864776897878818844) (lf 106115490054320) (lf 106115490054320)) (node (lf 6241755165) (lf 698140415546802196) (lf 6241755165) (lf 6241755165))) (node (node (lf 117108525703317) (lf 3342661) (lf 972886382169604132) (lf 117108525703317)) (node (lf 35737416622121) (lf 783709907710230552) (lf 35737416622121) (lf 35737416622121)) (node (lf 128107132035209) (lf 819754091852234792) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852630117) (lf 1107976778201088038) (lf 7852630117) (lf 7852630117))) (node (node (lf 101715094462613) (lf 89620399390744) (lf 8707755023276515573828) (lf 101715094462613)) (node (lf 65424767508519) (lf 954863186225037366) (lf 65424767508519) (lf 65424767508519)) (node (lf 1071978771065127054) (lf 8265096203806836424750) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 140203773452463) (lf 1044936277746974728) (lf 140203773452463) (lf 140203773452463)))))) (node (node (node (node (node (lf 155653) (lf 62129856946257) (lf 9076680864566774104072) (lf 155653)) (node (lf 101715094446217) (lf 107212853870620) (lf 9076734940747651481668) (lf 101715094446217)) (node (lf 93694038668630720082395158) (lf 918839886764146752) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 62128917192781) (lf 1144009971320356910) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 40134926082057) (lf 140204243271902) (lf 7231862348601457147924) (lf 40134926082057)) (node (lf 29140078370853) (lf 900827138327379996) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548443) (lf 8264952076524132401176) (lf 1548443) (lf 1548443)) (node (lf 119311441748119) (lf 954875278705459276) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 1215997189164187654) (lf 3178789) (lf 828753594659684384) (lf 1215997189164187654)) (node (lf 90673421238059478307602444) (lf 98963563241524) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 680003) (lf 9371846795140289593372) (lf 680003) (lf 680003)) (node (lf 14832804045) (lf 891797948303196180) (lf 14832804045) (lf 14832804045))) (node (node (lf 117108525670533) (lf 3293511) (lf 8707800041680603316260) (lf 117108525670533)) (node (lf 62126769446957) (lf 918817896531591192) (lf 62126769446957) (lf 62126769446957)) (node (lf 8560262138234951729288) (lf 900819985864507432) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6778560549) (lf 118759068229680) (lf 6778560549) (lf 6778560549)))) (node (node (node (lf 7158066364012550996100) (lf 16577880243) (lf 8707529812508821061644) (lf 7158066364012550996100)) (node (lf 18143888187405) (lf 112163273441356) (lf 1108013065641574480) (lf 18143888187405)) (node (lf 7010591510958326464662) (lf 116557897138260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839167571) (lf 8265105214304626065460) (lf 5839167571) (lf 5839167571))) (node (node (lf 900799099506311300) (lf 3187075) (lf 9003074038853966594068) (lf 900799099506311300)) (node (lf 30239724216359) (lf 864780749256523806) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559213) (lf 918817894384107544) (lf 12953559213) (lf 12953559213)) (node (lf 123709622509781) (lf 698136016694919176) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 11745353871) (lf 3375405) (lf 936849882931986464) (lf 11745353871)) (node (lf 8707709976289488486564) (lf 1008911880586788928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 125908377247941) (lf 1008893184392364062) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321375) (lf 90170355646496) (lf 15101321375) (lf 15101321375))) (node (node (lf 30238650327047) (lf 3391829) (lf 1044931881713664038) (lf 30238650327047)) (node (lf 1466419) (lf 1144000076923781148) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 1008923970718318632) (lf 59928820162573) (lf 59928820162573)) (node (lf 6912794663) (lf 936856482887630916) (lf 6912794663) (lf 6912794663)))) (node (node (node (lf 10000375941) (lf 8523800631) (lf 1044926382410612748) (lf 10000375941)) (node (lf 86440483642843358226989070) (lf 734173610880778264) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 3825655833) (lf 8264843990133075312664) (lf 3825655833) (lf 3825655833)) (node (lf 12544308434414017740820) (lf 9371900852629469298742) (lf 12544308434414017740820) (lf 12544308434414017740820))) (node (node (lf 42333143932939) (lf 3293449) (lf 972867689532129302) (lf 42333143932939)) (node (lf 22542605918217) (lf 94568939094056) (lf 22542605918217) (lf 22542605918217)) (node (lf 4228243487) (lf 711654510547943452) (lf 4228243487) (lf 4228243487)) (node (lf 778333) (lf 1107970729612066824) (lf 778333) (lf 778333))) (node (node (lf 936845489248256136) (lf 3424565) (lf 15571025952) (lf 936845489248256136)) (node (lf 91276186993368266130636814) (lf 1008918479804039244) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430036103) (lf 7527136360068471586846) (lf 14430036103) (lf 14430036103)) (node (lf 123709958095064) (lf 14496522272) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 100615985488007) (lf 3375457) (lf 1044936280431329328) (lf 100615985488007)) (node (lf 64325255864341) (lf 98965710602280) (lf 64325255864341) (lf 64325255864341)) (node (lf 121509793800333) (lf 7527172396562072010796) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638233288) (lf 1098992668690514000) (lf 15638233288) (lf 15638233288)))) (node (node (node (lf 4764917767) (lf 7986913337) (lf 1044949472289357838) (lf 4764917767)) (node (lf 35736342732825) (lf 83570400452632) (lf 35736342732825) (lf 35736342732825)) (node (lf 105565532897460) (lf 83570400231448) (lf 105565532897460) (lf 105565532897460)) (node (lf 121510330671253) (lf 954868681635692608) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 112710479126669) (lf 3424537) (lf 1062977065475473430) (lf 112710479126669)) (node (lf 15772000427) (lf 107213927350316) (lf 15772000427) (lf 15772000427)) (node (lf 4362543153) (lf 7379508363183486566428) (lf 4362543153) (lf 4362543153)) (node (lf 1826971) (lf 738675560569667598) (lf 1826971) (lf 1826971))) (node (node (lf 46731190509573) (lf 3506491) (lf 972874287541518372) (lf 46731190509573)) (node (lf 131404458746023) (lf 123158389456992) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107668906183) (lf 963857189192777758) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925351) (lf 127554355683364) (lf 1925351) (lf 1925351))) (node (node (lf 31337759301641) (lf 3375481) (lf 9002947957855609290808) (lf 31337759301641)) (node (lf 134702591025317) (lf 94567664582700) (lf 134702591025317) (lf 134702591025317)) (node (lf 16040730767) (lf 8264961095818015064110) (lf 16040730767) (lf 16040730767)) (node (lf 15906676941) (lf 747672307484590088) (lf 15906676941) (lf 15906676941))))) (node (node (node (node (lf 1106053) (lf 62129856716849) (lf 1044949471886704648) (lf 1106053)) (node (lf 828746454143238280) (lf 10939924520) (lf 9076861041537218084932) (lf 828746454143238280)) (node (lf 93696104730989123407757334) (lf 105562780860480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1513271053890756680) (lf 9371765743541136310324) (lf 1513271053890756680) (lf 1513271053890756680))) (node (node (lf 79791760605869319544422404) (lf 1148553160883421374) (lf 1044925283435839508) (lf 79791760605869319544422404)) (node (lf 88255274378863047984037892) (lf 954870333855924252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1466539) (lf 819738702581776408) (lf 1466539) (lf 1466539)) (node (lf 119311441649815) (lf 9371954907919625748556) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 87420906365063) (lf 3309861) (lf 1071947978161569824) (lf 87420906365063)) (node (lf 95119232770189) (lf 954863182198366262) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 954848890426392604) (lf 1728707) (lf 1728707)) (node (lf 14832738461) (lf 1071941933398343700) (lf 14832738461) (lf 14832738461))) (node (node (lf 7822230220957885309074) (lf 3244363) (lf 127557845680164) (lf 7822230220957885309074)) (node (lf 11216124835161333678120) (lf 1143997877900525592) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12175328511995280900106) (lf 1144014369366392872) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15638241445) (lf 882806692436803640) (lf 15638241445) (lf 15638241445)))) (node (node (node (lf 2483101701) (lf 7852679221) (lf 828739301008474124) (lf 2483101701)) (node (lf 85837127663781805736280076) (lf 123154966773827) (lf 135255501242486) (lf 85837127663781805736280076)) (node (lf 9076653869361651826838) (lf 1144031962760986710) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430150867) (lf 1144013269855240244) (lf 14430150867) (lf 14430150867))) (node (node (lf 1138699) (lf 3260675) (lf 828744798566613014) (lf 1138699)) (node (lf 88859811084653856798556166) (lf 900809546275553310) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12685058205) (lf 963853890657894424) (lf 12685058205) (lf 12685058205)) (node (lf 123709622509721) (lf 738675560167014408) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 114908697059469) (lf 3506477) (lf 891820483057057824) (lf 114908697059469)) (node (lf 8707709976289488437388) (lf 105560633008192) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8412634141899923931268) (lf 774706004842872862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2089183) (lf 96767425511456) (lf 2089183) (lf 2089183))) (node (node (lf 84023517546408279848181766) (lf 3539285) (lf 7674674288259443916838) (lf 84023517546408279848181766)) (node (lf 12282405043) (lf 810734804009386014) (lf 12282405043) (lf 12282405043)) (node (lf 100344827885064449117683724) (lf 1144037459110920232) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257831) (lf 127556503429188) (lf 15638257831) (lf 15638257831)))) (node (node (node (lf 13221666949) (lf 113039213249465437307715638) (lf 127557845483532) (lf 13221666949)) (node (lf 86441664369572064459407374) (lf 864780748853870616) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 3825639465) (lf 7084261376612771282968) (lf 3825639465) (lf 3825639465)) (node (lf 134704738771155) (lf 9371954895824997842998) (lf 134704738771155) (lf 134704738771155))) (node (node (lf 9887797112474035109892) (lf 3244301) (lf 972868789043773462) (lf 9887797112474035109892)) (node (lf 31339370061861) (lf 107215269134376) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575599) (lf 864776894657396764) (lf 12953575599) (lf 12953575599)) (node (lf 778323) (lf 738675560435449868) (lf 778323) (lf 778323))) (node (node (lf 10134659219) (lf 3359031) (lf 130857453862944) (lf 10134659219)) (node (lf 91277957943850287122137102) (lf 963886874261880899) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535120453701) (lf 9371810767442782191646) (lf 44535120453701) (lf 44535120453701)) (node (lf 843877) (lf 135250333057056) (lf 843877) (lf 843877))) (node (node (lf 6715326495144419672198) (lf 3162467) (lf 127557845778480) (lf 6715326495144419672198)) (node (lf 93091568025198314593337364) (lf 112159850332200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117504253868195217548) (lf 918828889500385324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 135254427000950) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 11208302727) (lf 1040507) (lf 6051207677487115059220) (lf 11208302727)) (node (lf 10625612834976808796184) (lf 89620666974236) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 105565532881048) (lf 7527046284777389129752) (lf 105565532881048) (lf 105565532881048)) (node (lf 9003002018649834406036) (lf 1008911877164236864) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 112711552966797) (lf 3440925) (lf 747687700647411744) (lf 112711552966797)) (node (lf 1417261) (lf 918829992434565166) (lf 1417261) (lf 1417261)) (node (lf 106115691389105) (lf 7896026204447548293148) (lf 106115691389105) (lf 106115691389105)) (node (lf 999920077649821850) (lf 882790748645785614) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 86321931657363) (lf 3408193) (lf 1044936279626022948) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 139648916504688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128107132035269) (lf 1144001175227334686) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990891) (lf 828753601303609382) (lf 1990891) (lf 1990891))) (node (node (lf 31338296188937) (lf 3187075) (lf 1099005864776204344) (lf 31338296188937)) (node (lf 9002857885867424759972) (lf 864790094165835828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14966907023) (lf 864786793483468846) (lf 14966907023) (lf 14966907023)) (node (lf 1957999) (lf 1107960283042938888) (lf 1957999) (lf 1957999))))) (node (node (node (node (lf 1597573) (lf 7583965233) (lf 1108004264716713992) (lf 1597573)) (node (lf 972878684850651272) (lf 107214061830190) (lf 127557845958726) (lf 972878684850651272)) (node (lf 105015777091735) (lf 1008916277358231624) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101206729) (lf 9371810779537410097204) (lf 15101206729) (lf 15101206729))) (node (node (lf 110510650499207) (lf 8523751521) (lf 7231952420594004721684) (lf 110510650499207)) (node (lf 125906229502117) (lf 1008913529384468508) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548349) (lf 8265006119719660945432) (lf 1548349) (lf 1548349)) (node (lf 135804116164759) (lf 1008922872280514644) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 10671497359) (lf 3227943) (lf 882802288551657504) (lf 10671497359)) (node (lf 97318390243469) (lf 100063074869302) (lf 97318390243469) (lf 97318390243469)) (node (lf 55531042086981) (lf 9371954881531346681884) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523620447) (lf 747682760361295894) (lf 8523620447) (lf 8523620447))) (node (node (lf 1237015) (lf 3457357) (lf 1108004266595762212) (lf 1237015)) (node (lf 106114751783057) (lf 783712106733486108) (lf 106114751783057) (lf 106114751783057)) (node (lf 1925323) (lf 963880277192015912) (lf 1925323) (lf 1925323)) (node (lf 16443547845) (lf 127555698122808) (lf 16443547845) (lf 16443547845)))) (node (node (node (lf 4630618117) (lf 16443662517) (lf 6789140486433576091660) (lf 4630618117)) (node (lf 990878240020267148) (lf 9664593987) (lf 1099008067020685420) (lf 990878240020267148)) (node (lf 31339772813353) (lf 5829873772398985314328) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430134419) (lf 9371810780636921724982) (lf 14430134419) (lf 14430134419))) (node (node (lf 9597722763) (lf 3449251) (lf 1062931982679539734) (lf 9597722763)) (node (lf 127005875364007) (lf 918841536971112478) (lf 127005875364007) (lf 127005875364007)) (node (lf 1548445) (lf 1143997876692451352) (lf 1548445) (lf 1548445)) (node (lf 119311307448473) (lf 882780298318929928) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 97316510998665) (lf 3440943) (lf 936857579513495584) (lf 97316510998665)) (node (lf 61026184060971) (lf 918844280247222307) (lf 61026184060971) (lf 61026184060971)) (node (lf 56630687899719) (lf 6715425577628246376478) (lf 56630687899719) (lf 56630687899719)) (node (lf 6510338129) (lf 107762541953056) (lf 6510338129) (lf 6510338129))) (node (node (lf 87421443301511) (lf 3490135) (lf 1044942876830105638) (lf 87421443301511)) (node (lf 16308953267) (lf 918821195066474526) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082885) (lf 7527082324569524437036) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781959) (lf 118760544624710) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 1006706695) (lf 140204310323383) (lf 792711602964267022) (lf 1006706695)) (node (lf 999903581552459918) (lf 900803493190197272) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362543129) (lf 8264852997332330070040) (lf 4362543129) (lf 4362543129)) (node (lf 134704470319253) (lf 7896107289032050409536) (lf 134704470319253) (lf 134704470319253))) (node (node (lf 95117487743115) (lf 3211535) (lf 9076590800270807924758) (lf 95117487743115)) (node (lf 10920724719606218145828) (lf 10939662376) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12819292319) (lf 7527046286976412385308) (lf 12819292319) (lf 12819292319)) (node (lf 1007699) (lf 882790748511567884) (lf 1007699) (lf 1007699))) (node (node (lf 14161207443) (lf 3506487) (lf 1108019656671526944) (lf 14161207443)) (node (lf 105015240155303) (lf 1144030862041055299) (lf 105015240155303) (lf 105015240155303)) (node (lf 1477224663142154308) (lf 900806794409476126) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 843843) (lf 792723704772952100) (lf 843843) (lf 843843))) (node (node (lf 7896026205551489900678) (lf 3244397) (lf 1108013063494090800) (lf 7896026205551489900678)) (node (lf 134702591025331) (lf 9664593960) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854109071898083468) (lf 963864885774172204) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469458493610) (lf 1108015258624950299) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 13355835527) (lf 16376496316) (lf 1044917586854330388) (lf 13355835527)) (node (lf 303139) (lf 878297595318222876) (lf 303139) (lf 303139)) (node (lf 516147) (lf 774702706307989528) (lf 516147) (lf 516147)) (node (lf 12618104422856248672326) (lf 8265060189303468556360) (lf 12618104422856248672326) (lf 12618104422856248672326))) (node (node (lf 7527046286980976582794) (lf 3359007) (lf 891802890870751264) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 1008913530592428078) (lf 26941055082509) (lf 26941055082509)) (node (lf 106115624304824) (lf 7379562406379015110684) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321693) (lf 118757658837006) (lf 6510321693) (lf 6510321693))) (node (node (lf 117108525670547) (lf 3195205) (lf 972885282657959972) (lf 117108525670547)) (node (lf 26941189365801) (lf 711652313672171544) (lf 26941189365801) (lf 26941189365801)) (node (lf 128106595131529) (lf 918829986595848232) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990819) (lf 118758397141030) (lf 1990819) (lf 1990819))) (node (node (lf 10330428900450345598984) (lf 3383707) (lf 7674737355146901635140) (lf 10330428900450345598984)) (node (lf 9002857885867424645268) (lf 98965711093812) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999913480043151502) (lf 9371846805035894243374) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718443) (lf 6789194527430081380360) (lf 17114718443) (lf 17114718443))))) (node (node (node (node (lf 1597575) (lf 16577896691) (lf 9076870015751124008968) (lf 1597575)) (node (lf 1302683) (lf 107215269789760) (lf 127557846040656) (lf 1302683)) (node (lf 135801968418983) (lf 1008918476381487180) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709085556881) (lf 8265060178308352278580) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 110511187370117) (lf 925761) (lf 1044942875622146068) (lf 110511187370117)) (node (lf 1026915284114751620) (lf 89620801191966) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4094074925) (lf 900803495874592792) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571222) (lf 9371954913417183887446) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 11745222795) (lf 3375401) (lf 1071953475719790624) (lf 11745222795)) (node (lf 130304007577741) (lf 918839882200670272) (lf 130304007577741) (lf 130304007577741)) (node (lf 97926681115941660810297348) (lf 819741997224230942) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523603999) (lf 891797948437413910) (lf 8523603999) (lf 8523603999))) (node (node (lf 47832447000599) (lf 3211601) (lf 1108013062688784420) (lf 47832447000599)) (node (lf 97318457409680) (lf 918820095554846748) (lf 97318457409680) (lf 97318457409680)) (node (lf 42336231399437) (lf 1008918473160097832) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927751) (lf 891820488761327684) (lf 7449927751) (lf 7449927751)))) (node (node (node (lf 9463472261) (lf 1103514964915290292) (lf 972867688861040652) (lf 9463472261)) (node (lf 1302559) (lf 139651064135806) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 7379400274593406222360) (lf 35737953558553) (lf 35737953558553)) (node (lf 64327135043605) (lf 8265060179407863906358) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 13624270987) (lf 3178761) (lf 6789140491931134230550) (lf 13624270987)) (node (lf 1035927981061849222) (lf 1008913529518686238) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592287) (lf 7379409283991684235292) (lf 4362592287) (lf 4362592287)) (node (lf 1008925627905638552) (lf 118757658787848) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 792713258540826760) (lf 3244337) (lf 1107994367903711264) (lf 792713258540826760)) (node (lf 25841409253391) (lf 109964249923656) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430052551) (lf 7527091324072197799966) (lf 14430052551) (lf 14430052551)) (node (lf 12986944728738600452128) (lf 108859906113568) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 118207768879239) (lf 3440987) (lf 1108013062823002150) (lf 118207768879239)) (node (lf 29140480991253) (lf 86871083188254) (lf 29140480991253) (lf 29140480991253)) (node (lf 130306155323589) (lf 819749697698054188) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638249700) (lf 1107994370387132486) (lf 15638249700) (lf 15638249700)))) (node (node (node (lf 1543626759) (lf 1144050111280234678) (lf 7305649321597894688782) (lf 1543626759)) (node (lf 53328528793629) (lf 963853888912908312) (lf 53328528793629) (lf 53328528793629)) (node (lf 101717107974297) (lf 819738698689347608) (lf 101717107974297) (lf 101717107974297)) (node (lf 134704738771141) (lf 8265060184905422045248) (lf 134704738771141) (lf 134704738771141))) (node (node (lf 86321394720901) (lf 3162391) (lf 1044949472826228758) (lf 86321394720901)) (node (lf 3154468875) (lf 954857684640227372) (lf 3154468875) (lf 3154468875)) (node (lf 17114325151) (lf 7379481341585722294300) (lf 17114325151) (lf 17114325151)) (node (lf 1810635) (lf 127553751842828) (lf 1810635) (lf 1810635))) (node (node (lf 46731190509587) (lf 3359035) (lf 1044926384021225508) (lf 46731190509587)) (node (lf 96218744414351) (lf 1144031961552699459) (lf 96218744414351) (lf 96218744414351)) (node (lf 110514274869385) (lf 8265096195010743402526) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925349) (lf 891802896575283236) (lf 1925349) (lf 1925349))) (node (node (lf 13745439023113) (lf 3506547) (lf 9076680890955053170744) (lf 13745439023113)) (node (lf 103916265447589) (lf 900814493138354220) (lf 103916265447589) (lf 103916265447589)) (node (lf 14966988999) (lf 8264952088618760306734) (lf 14966988999) (lf 14966988999)) (node (lf 13429734148749317144652) (lf 1108016360619688046) (lf 13429734148749317144652) (lf 13429734148749317144652)))) (node (node (node (lf 7305658333200028598407) (lf 2089087) (lf 882786895388737556) (lf 7305658333200028598407)) (node (lf 1368227) (lf 864776894858919964) (lf 1368227) (lf 1368227)) (node (lf 94905178124558540946620442) (lf 9371729699350954491928) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12618104422856248573974) (lf 1008916275210747976) (lf 12618104422856248573974) (lf 12618104422856248573974))) (node (node (lf 25840603750411) (lf 3490079) (lf 1071946878649925664) (lf 25840603750411)) (node (lf 90671650296583557193433100) (lf 963869282075697204) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1597507) (lf 9371810766343270563868) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 747682760227078164) (lf 15101305045) (lf 15101305045))) (node (node (lf 99516071190661) (lf 3162439) (lf 1044943976207532068) (lf 99516071190661)) (node (lf 62125695688745) (lf 810731505474502680) (lf 62125695688745) (lf 62125695688745)) (node (lf 128107668906121) (lf 864790088797028392) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693637) (lf 828759098861748272) (lf 7315693637) (lf 7315693637))) (node (node (lf 119307280507029) (lf 83572547936280) (lf 9076689904751377694788) (lf 119307280507029)) (node (lf 65424767508503) (lf 1008906381753581622) (lf 65424767508503) (lf 65424767508503)) (node (lf 1071978770662473870) (lf 954858786031042606) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16040911023) (lf 9076626821371245559816) (lf 16040911023) (lf 16040911023)))))) (node (node (node (node (node (lf 90119) (lf 62129856946225) (lf 1044943974328483848) (lf 90119)) (node (lf 119307280490633) (lf 89620802043934) (lf 127557845942340) (lf 119307280490633)) (node (lf 93696104730989123407855654) (lf 954868683783176256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62128917192777) (lf 7084369478396991160372) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 9740061028098481635332) (lf 140204243271870) (lf 7305649324896429572116) (lf 9740061028098481635332)) (node (lf 29139809902597) (lf 918820090991370268) (lf 29139809902597) (lf 29139809902597)) (node (lf 1564851) (lf 810731503327019032) (lf 1564851) (lf 1564851)) (node (lf 122610110881991) (lf 9371900864724097204300) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 1215997190170861574) (lf 3195173) (lf 118758396182560) (lf 1215997190170861574)) (node (lf 97318390292645) (lf 1144013269854871604) (lf 97318390292645) (lf 97318390292645)) (node (lf 1614019) (lf 918820093407363100) (lf 1614019) (lf 1614019)) (node (lf 1810645) (lf 936833944576983060) (lf 1810645) (lf 1810645))) (node (node (lf 117110136348821) (lf 3342663) (lf 8781587017975575740452) (lf 117110136348821)) (node (lf 62126769446953) (lf 954846693550620696) (lf 62126769446953) (lf 62126769446953)) (node (lf 8560262142083443769480) (lf 963870381587218472) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906709733) (lf 127555161251888) (lf 15906709733) (lf 15906709733)))) (node (node (node (lf 1089541) (lf 1108019665060905138) (lf 6051207673089068548108) (lf 1089541)) (node (lf 85835946946058649289785356) (lf 116557896908867) (lf 9076861048134287851600) (lf 85835946946058649289785356)) (node (lf 9076653869361651925158) (lf 1144030863249358932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7718215763) (lf 963869283820683316) (lf 7718215763) (lf 7718215763))) (node (node (lf 900803497552822404) (lf 3195139) (lf 9076861015148939018260) (lf 900803497552822404)) (node (lf 25841275035655) (lf 864777994370547742) (lf 25841275035655) (lf 25841275035655)) (node (lf 12953559197) (lf 8265096191712208519192) (lf 12953559197) (lf 12953559197)) (node (lf 119311441764553) (lf 698139315229851656) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 6420178585566483398790) (lf 3391789) (lf 127555697311776) (lf 6420178585566483398790)) (node (lf 8707655931444491223180) (lf 1008911876090257472) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 117111747289221) (lf 86868935114782) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827031) (lf 90168208162848) (lf 1827031) (lf 1827031))) (node (node (lf 47832447049751) (lf 3424597) (lf 8707655927592038826022) (lf 47832447049751)) (node (lf 3691421747) (lf 86871082598430) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 117655261069352) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040927463) (lf 118760409694235) (lf 16040927463) (lf 16040927463)))) (node (node (node (lf 11074117765) (lf 7986798679) (lf 1044936278015410188) (lf 11074117765)) (node (lf 86441664234464075638292494) (lf 878288798956634136) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 35737953542169) (lf 702645112269930520) (lf 35737953542169) (lf 35737953542169)) (node (lf 102762974726246480931749908) (lf 8265105215404137693238) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 42334217674763) (lf 3326217) (lf 1044925283570057238) (lf 42334217674763)) (node (lf 31339370061863) (lf 107213926793256) (lf 31339370061863) (lf 31339370061863)) (node (lf 8523341871) (lf 9371657643955939688476) (lf 8523341871) (lf 8523341871)) (node (lf 761939) (lf 698136016963354636) (lf 761939) (lf 761939))) (node (node (lf 936845489248239752) (lf 3473717) (lf 130856380121120) (lf 936845489248239752)) (node (lf 91277957943850287122169894) (lf 112157702848579) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15503777927) (lf 7822284265248361283614) (lf 15503777927) (lf 15503777927)) (node (lf 123709958095056) (lf 15570526240) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 118208171532423) (lf 3408225) (lf 9076626843361478115376) (lf 118208171532423)) (node (lf 64324987297813) (lf 100065222246440) (lf 64324987297813) (lf 64324987297813)) (node (lf 130305886822541) (lf 8265042159511796252716) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 1107999867945271376) (lf 1925227) (lf 1925227)))) (node (node (node (lf 4765048839) (lf 974905) (lf 127557845499918) (lf 4765048839)) (node (lf 53328528777241) (lf 1143997876692082712) (lf 53328528777241) (lf 53328528777241)) (node (lf 864792845495992472) (lf 6641602569237720039448) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 134704470204565) (lf 9371900858127027437632) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 112711552868493) (lf 3522841) (lf 1108013061749260310) (lf 112711552868493)) (node (lf 11745452171) (lf 1144008871808360492) (lf 11745452171) (lf 11745452171)) (node (lf 4362543137) (lf 8264952078723155656732) (lf 4362543137) (lf 4362543137)) (node (lf 1728715) (lf 747682759824424974) (lf 1728715) (lf 1728715))) (node (node (lf 46732801187861) (lf 3522875) (lf 1044931881579446308) (lf 46732801187861)) (node (lf 131403384938639) (lf 1144037461594194016) (lf 131403384938639) (lf 131403384938639)) (node (lf 119310502125705) (lf 9371909846634584522782) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990887) (lf 1071946881670430756) (lf 1990887) (lf 1990887))) (node (node (lf 18143619751945) (lf 3424633) (lf 127557845844024) (lf 18143619751945)) (node (lf 134702591025301) (lf 864786795630952494) (lf 134702591025301) (lf 134702591025301)) (node (lf 16040681671) (lf 819750797209681966) (lf 16040681671) (lf 16040681671)) (node (lf 15906676909) (lf 828737101985218568) (lf 15906676909) (lf 15906676909))))) (node (node (node (node (lf 1138821) (lf 7584194641) (lf 8707800026287440527368) (lf 1138821)) (node (lf 972861642219094152) (lf 13087408168) (lf 1044949476047454278) (lf 972861642219094152)) (node (lf 101717107957927) (lf 1144019868133081152) (lf 101717107957927) (lf 101717107957927)) (node (lf 14027432137) (lf 7379562419573154644020) (lf 14027432137) (lf 14027432137))) (node (node (lf 9740205152083657170950) (lf 1040497) (lf 6789149498030877360148) (lf 9740205152083657170950)) (node (lf 88255274414891845003001860) (lf 963856087936163868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1466523) (lf 9371765728147973521432) (lf 1466523) (lf 1466523)) (node (lf 135804250415255) (lf 1144026463994773580) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 96216999387271) (lf 3326245) (lf 1098969576328445984) (lf 96216999387271)) (node (lf 130303739125925) (lf 963870381587324982) (lf 130303739125925) (lf 130303739125925)) (node (lf 1613893) (lf 963856089681149980) (lf 1613893) (lf 1613893)) (node (lf 1810589) (lf 85222217744406) (lf 1810589) (lf 1810589))) (node (node (lf 7822230218758660702340) (lf 3375437) (lf 1062968270321975332) (lf 7822230218758660702340)) (node (lf 11216124835161333661736) (lf 711654512695427100) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1679563) (lf 900825483422728232) (lf 1679563) (lf 1679563)) (node (lf 16443613413) (lf 891813891691561016) (lf 16443613413) (lf 16443613413)))) (node (node (node (lf 4630585349) (lf 7852564533) (lf 127552744325132) (lf 4630585349)) (node (lf 85837127663780156267462668) (lf 123158389719136) (lf 1099008065946943596) (lf 85837127663780156267462668)) (node (lf 9076653868811560468630) (lf 123154966904928) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16309199059) (lf 7379562420672666271798) (lf 16309199059) (lf 16309199059))) (node (node (lf 1006739467) (lf 3293443) (lf 891795194289324054) (lf 1006739467)) (node (lf 88859811120682653817520134) (lf 900806791725080606) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1548469) (lf 9371909843336049639448) (lf 1548469) (lf 1548469)) (node (lf 119311441666201) (lf 747682759421771784) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 97316511015049) (lf 3522861) (lf 118760409694240) (lf 97316511015049)) (node (lf 1433647) (lf 107215269527616) (lf 1433647) (lf 1433647)) (node (lf 8412670170696942895236) (lf 7084333437505344225310) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1826975) (lf 101165472088096) (lf 1826975) (lf 1826975))) (node (node (lf 87421443301523) (lf 3359063) (lf 1044936279760240678) (lf 87421443301523)) (node (lf 12148170899) (lf 819742003264143390) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 139646433361960) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 1071964473856475204) (lf 16577847527) (lf 16577847527)))) (node (node (node (lf 13221798021) (lf 140204310421719) (lf 9076861010750892507148) (lf 13221798021)) (node (lf 855771350710796430) (lf 864774695835664408) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 3825639449) (lf 7379409281792660979736) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530389) (lf 1144014369366868022) (lf 119311307530389) (lf 119311307530389))) (node (node (lf 9887797121270128132100) (lf 3260685) (lf 1044926383081701398) (lf 9887797121270128132100)) (node (lf 26940786647049) (lf 123156241842216) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575583) (lf 1008892084880736284) (lf 12953575583) (lf 12953575583)) (node (lf 778315) (lf 747682759690207244) (lf 778315) (lf 778315))) (node (node (lf 12013707411) (lf 3408183) (lf 135255500439584) (lf 12013707411)) (node (lf 97318524510375) (lf 1008922871206674499) (lf 97318524510375) (lf 97318524510375)) (node (lf 40136939708425) (lf 7527172388865490616350) (lf 40136939708425) (lf 40136939708425)) (node (lf 942181) (lf 135248185573408) (lf 942181) (lf 942181))) (node (node (lf 7895918115861830975622) (lf 3195235) (lf 1108004267401068592) (lf 7895918115861830975622)) (node (lf 93091568025198314593222676) (lf 116557896908840) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707800064226900869260) (lf 8265096202707324796972) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 130857454231662) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 13355786375) (lf 1007731) (lf 6124994653782087483412) (lf 13355786375)) (node (lf 10625756950164884652056) (lf 107212853018652) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 499763) (lf 7822194189957278826520) (lf 499763) (lf 499763)) (node (lf 9003002017000365523092) (lf 9371954901322555981888) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 6346382602072256233604) (lf 3473693) (lf 792723697592205344) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 954870335063883822) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115557171377) (lf 8264961085922410414108) (lf 106115557171377) (lf 106115557171377)) (node (lf 1810525) (lf 882783600545136654) (lf 1810525) (lf 1810525))) (node (node (lf 99516071190675) (lf 3440961) (lf 9076626836764408348708) (lf 99516071190675)) (node (lf 8781505959783715651726) (lf 139646433361987) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912455598217) (lf 783720896249823272) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925315) (lf 882796796832153638) (lf 1925315) (lf 1925315))) (node (node (lf 84626873552489231146975240) (lf 3219847) (lf 1108013064030961720) (lf 84626873552489231146975240)) (node (lf 9002857885867424759956) (lf 900818891184865332) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16040648847) (lf 9371810776238875213870) (lf 16040648847) (lf 16040648847)) (node (lf 69826572574767) (lf 7674584199774221926408) (lf 69826572574767) (lf 69826572574767))))) (node (node (node (node (lf 1138823) (lf 1990771) (lf 1062977064535949320) (lf 1138823)) (node (lf 237595) (lf 100065222352950) (lf 1062977068696698950) (lf 237595)) (node (lf 101717107859607) (lf 109960827371592) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027399313) (lf 7527172400960118521908) (lf 14027399313) (lf 14027399313))) (node (node (lf 110511187370119) (lf 8523751489) (lf 972878684514353172) (lf 110511187370119)) (node (lf 125905692565637) (lf 85769423708188) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575925) (lf 864774698855563288) (lf 4362575925) (lf 4362575925)) (node (lf 135804116066455) (lf 9371954912317672259668) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 11745239183) (lf 3260711) (lf 891809487940616224) (lf 11745239183)) (node (lf 130304007577765) (lf 1144014369366499382) (lf 130304007577765) (lf 130304007577765)) (node (lf 46734412128261) (lf 1144000075715706908) (lf 46734412128261) (lf 46734412128261)) (node (lf 6510338079) (lf 792718756635082774) (lf 6510338079) (lf 6510338079))) (node (node (lf 47830433718291) (lf 3490125) (lf 1062977066414997540) (lf 47830433718291)) (node (lf 106114751766673) (lf 810733704497758236) (lf 106114751766673) (lf 106114751766673)) (node (lf 1663115) (lf 1008916274136809512) (lf 1663115) (lf 1663115)) (node (lf 16443547813) (lf 127555697860664) (lf 16443547813) (lf 16443547813)))) (node (node (node (lf 2483200005) (lf 16443547861) (lf 7231862344203410636812) (lf 2483200005)) (node (lf 990895282651873428) (lf 13087408240) (lf 1108015266275442796) (lf 990895282651873428)) (node (lf 31339772813337) (lf 702645107438092312) (lf 31339772813337) (lf 31339772813337)) (node (lf 8929188018558074372242) (lf 8265042165009354391606) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 11476770955) (lf 3514795) (lf 1098960780235374614) (lf 11476770955)) (node (lf 819750800901554310) (lf 954849988058832926) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1564735) (lf 711654505716105244) (lf 1564735) (lf 1564735)) (node (lf 123709622395033) (lf 882790748243132424) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 114908697043081) (lf 3457327) (lf 127556636950560) (lf 114908697043081)) (node (lf 26941189316623) (lf 918844288233209928) (lf 26941189316623) (lf 26941189316623)) (node (lf 12027664485213765386246) (lf 8264952079822667284510) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 6510338081) (lf 107760394469408) (lf 6510338081) (lf 6510338081))) (node (node (lf 100615985504407) (lf 3539287) (lf 1044949473899970598) (lf 100615985504407)) (node (lf 8929043885775664726162) (lf 954849992085504030) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724082829) (lf 8264952087519248678956) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781927) (lf 127556637646918) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1543577607) (lf 140204310192311) (lf 828740400520101902) (lf 1543577607)) (node (lf 8191210140077751713934) (lf 900827138058944536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 3825541145) (lf 711652311524687896) (lf 3825541145) (lf 3825541145)) (node (lf 121510599237829) (lf 8265042170506912530496) (lf 121510599237829) (lf 121510599237829))) (node (node (lf 112709673787531) (lf 3244303) (lf 972878684648570902) (lf 112709673787531)) (node (lf 10920724719606218145800) (lf 13087146024) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 17114325175) (lf 8264916049926136627228) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608356753915930) (lf 891797947766325260) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7748434236364146507923) (lf 3522871) (lf 6789149506826970382372) (lf 7748434236364146507923)) (node (lf 97318524477583) (lf 1008923970718318659) (lf 97318524477583) (lf 97318524477583)) (node (lf 1477224663142137864) (lf 9371846796239801221150) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 843811) (lf 792723702625468452) (lf 843811) (lf 843811))) (node (node (lf 7896026205551422750854) (lf 3309933) (lf 9076861030542101807152) (lf 7896026205551422750854)) (node (lf 99517816152213) (lf 139647641436200) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027415751) (lf 1008900882047959084) (lf 14027415751) (lf 14027415751)) (node (lf 1941613) (lf 1108015261108060268) (lf 1941613) (lf 1941613)))) (node (node (node (lf 11208417415) (lf 16376365244) (lf 738671705165398036) (lf 11208417415)) (node (lf 319523) (lf 810733699330375708) (lf 319523) (lf 319523)) (node (lf 516139) (lf 7084333434206809341976) (lf 516139) (lf 516139)) (node (lf 12617996332616565440534) (lf 8265096218100487585864) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 7527046286980775231620) (lf 3408159) (lf 936838887815544864) (lf 7527046286980775231620)) (node (lf 59926672416805) (lf 95668451278894) (lf 59926672416805) (lf 59926672416805)) (node (lf 106115624304816) (lf 7527136358968959959068) (lf 106115624304816) (lf 106115624304816)) (node (lf 6241820749) (lf 127553751859214) (lf 6241820749) (lf 6241820749))) (node (node (lf 86321931657349) (lf 3227973) (lf 1044942876695887908) (lf 86321931657349)) (node (lf 35737416622125) (lf 83572547715096) (lf 35737416622125) (lf 35737416622125)) (node (lf 128107668971721) (lf 1008901980485435432) (lf 128107668971721) (lf 128107668971721)) (node (lf 8929278100447367282850) (lf 127554490163238) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10330428900450345582600) (lf 3408255) (lf 972886384317087812) (lf 10330428900450345582600)) (node (lf 1499191) (lf 1144013271063314484) (lf 1499191) (lf 1499191)) (node (lf 1071971074081079438) (lf 8265060175009817395246) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 140203773485231) (lf 972874285662470152) (lf 140203773485231) (lf 140203773485231))))) (node (node (node (node (lf 1204363) (lf 16443662547) (lf 6051171644292049518604) (lf 1204363)) (node (lf 1269907) (lf 109960827043907) (lf 1062968273274765392) (lf 1269907)) (node (lf 135801968418967) (lf 112159850627148) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709085524113) (lf 918833287546896436) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 110511187435657) (lf 794689) (lf 9076689878363098628116) (lf 110511187435657)) (node (lf 1026919682161262724) (lf 107212987236382) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4094074909) (lf 9371846792941266337816) (lf 4094074909) (lf 4094074909)) (node (lf 9076770979996205891734) (lf 1144031961552912470) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 96217938911367) (lf 3408169) (lf 1107982273275625504) (lf 96217938911367)) (node (lf 130304812884133) (lf 918841539252813888) (lf 130304812884133) (lf 130304812884133)) (node (lf 97926681115943859833552900) (lf 864777994169024542) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101321431) (lf 118757658902550) (lf 15101321431) (lf 15101321431))) (node (node (lf 30238650327059) (lf 3244369) (lf 9076861023945032040484) (lf 30238650327059)) (node (lf 864788446912544912) (lf 954848892573876252) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51132727140421) (lf 112157702848552) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927719) (lf 891820486613844036) (lf 7449927719) (lf 7449927719)))) (node (node (node (lf 10000343173) (lf 2023543) (lf 1044925282898968588) (lf 10000343173)) (node (lf 18144022421519) (lf 734172511369134104) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362543159) (lf 7526974227183351070744) (lf 4362543159) (lf 4362543159)) (node (lf 12544308438262509879364) (lf 918834387058524214) (lf 12544308438262509879364) (lf 12544308438262509879364))) (node (node (lf 7453250302387237781643) (lf 3211529) (lf 7231862349700968775702) (lf 7453250302387237781643)) (node (lf 8486322024707295297670) (lf 86868935335966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4228309039) (lf 7526983236581629083676) (lf 4228309039) (lf 4228309039)) (node (lf 977398781112287384) (lf 127553751810056) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 936828446616682632) (lf 3195187) (lf 118761215098912) (lf 936828446616682632)) (node (lf 61026049810447) (lf 1144024269602144328) (lf 61026049810447) (lf 61026049810447)) (node (lf 13490512007) (lf 8264961087021922041886) (lf 13490512007) (lf 13490512007)) (node (lf 123710025179345) (lf 114359611818016) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 118209782161559) (lf 3490139) (lf 9076861025044543668262) (lf 118209782161559)) (node (lf 33538930286629) (lf 1144001176435408926) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912724033677) (lf 9371765739143089799212) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108541542600) (lf 118761215713360) (lf 128108541542600) (lf 128108541542600)))) (node (node (node (lf 2617368583) (lf 1112522164304265398) (lf 7674584203072756809742) (lf 2617368583)) (node (lf 35736342749209) (lf 1008895936929988632) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719513) (lf 864774695634141208) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311307415701) (lf 918839884616663104) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 95117487743109) (lf 3277079) (lf 9076734915458884042774) (lf 95117487743109)) (node (lf 7181033515) (lf 963864884029186092) (lf 7181033515) (lf 7181033515)) (node (lf 9371810785588483047582) (lf 7822203199355556839452) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1810587) (lf 1071941932861472780) (lf 1810587) (lf 1810587))) (node (node (lf 29139004497941) (lf 3391803) (lf 9076545771971115532324) (lf 29139004497941)) (node (lf 131403384971431) (lf 123152819290147) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311039013063) (lf 954849989938020382) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990885) (lf 936838892849070116) (lf 1990885) (lf 1990885))) (node (node (lf 31337759301653) (lf 3539315) (lf 1044943977549709368) (lf 31337759301653)) (node (lf 103916265447573) (lf 918828891647868972) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040730823) (lf 810743597954924590) (lf 16040730823) (lf 16040730823)) (node (lf 110016382146554406048989228) (lf 5534689829625983565832) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 1122313) (lf 8523800687) (lf 1062930883167911956) (lf 1122313)) (node (lf 1400995) (lf 878307490923020316) (lf 1400995) (lf 1400995)) (node (lf 1564861) (lf 6715425574329711493144) (lf 1564861) (lf 1564861)) (node (lf 103367511432038389123694614) (lf 9371954905720602493000) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 25840603750407) (lf 3522847) (lf 1098968476816801824) (lf 25840603750407)) (node (lf 90673421238059478307651620) (lf 1008905283517022260) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 565315) (lf 7527172387765978988572) (lf 565315) (lf 565315)) (node (lf 15101305037) (lf 828747553519894548) (lf 15101305037) (lf 15101305037))) (node (node (lf 117108257235077) (lf 3211591) (lf 8707755005684329529380) (lf 117108257235077)) (node (lf 62126769446959) (lf 819738704729260056) (lf 62126769446959) (lf 62126769446959)) (node (lf 8560262142083443769540) (lf 1008905279020367912) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693605) (lf 882802294390292528) (lf 7315693605) (lf 7315693605))) (node (node (lf 101715094462601) (lf 107212585435160) (lf 972891881875308612) (lf 101715094462601)) (node (lf 30239992635415) (lf 100065222721590) (lf 30239992635415) (lf 30239992635415)) (node (lf 1712209) (lf 963865985285799982) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 972885280778911752) (lf 17114718383) (lf 17114718383)))))))
set_option maxRecDepth 524288 in
private def p36171 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9dc3d282af0a760fdc338885ea76b26149da82aca78f023c9e2c8c7278725a44c3933aa7830d6495e53bf89ba1cc4129430986320c2424953bd85624c26984891aa777003400c93b98cc20f9c0c753b790ba217c3d785b2a76b270c48c46898eda2002342c6890d0a1bb29d9c31904624da29d8c33905594c264b4898726711a86284855d26111a7e34f86e10d414ebe354862d0d394eb640e87950eed4eae0048102a7531b0c29e86bca74f1e5432e930aa49f141c92753a583c243da9d1c7a10ce614ea9d0c08d273f270c462539d840201ac053442d8f6a01bc2a4442b8856121c216539b807a04a49a853998f121f029cbc277066e0ab40809395922a4e4e4f088d6a7231dcc3b3938f8d1a15229c6c011001a07329c5c00d039d4e26994808c922f06ac48b938793b2237a9c2c57d01510fd630c92e887e30fd424083f0a7071bf438f8742a52701ec949538182f61c24336537f8e421d1a94ec4db25394df62b6937b8f161eea0eac4d7111107460ea801903a14de67f490fb05a2449a9bbc27b008e0a629bac45708a632029b9c58f0be94dc60a68188a6df007c06d9256a6db1d142bc87469257276c495492f92e224ba9b5c2db0695194e32986eca6d302d40775367890a11fc3928254a6cb046c012536389a610929b0c77500494d7e0a681cea6bb1d6c9adc75d10014d6626784f4a6af05340c75355816a049a9a9c7270dd94d4605a80f290c3207441e485d90ba1d9c430534f899e13da934c21d24d21bb215fc7b7057d1d2e36c86dd0be51d263a586d90e91259e23e897112cd4d36204934b93f225464f48950824b13640925349843608e29a3c221043603c29a2c62f104d17ae2f586eca68709fc1718024a6832dd45b9825d17114c6602d9318a67f1334278533d80b600b498c533b8f4a4ce62808538a66f1b942fa53358a02019c29d5333875a124a998c04d03154cbe13e87b30eed4cb613b81e10806021c995c2af2653273445e532782aa1a1431b5325890a1bb2991c5750f754c863d9806d05754c7e0458907920e4c764f788be927b278449e493b93da24ea98dd2fd13354c662808539262f022c98ac97d262727b445e531185c20daa987c0690be9269e4f489a6a61b1ffc09385f4a617141c2b99309808614ba983cc0d1746096c5de53058eee208c376530384b62e9a980c5710f75279e3d387bc916b22d44f352ff89fe146a97ec9ed12f94bee88d9109058243ea97cc6df0dd61732146c275051932f667a8cbd04be30f297bc06b01454bd65ba825b17013bee034806f0be93a9e77d8ea903b63a9a77dc1e703c23bea979c7a70f754bc603d85f4a5df233448452ed8b1e1732975c30b09254ba63908742a5cf207c37652e5907621da971c14d031503e639884dd111503d607a800f01f1494626a9250a5c31c1429085cca5bf1ca442b8888a5bb0864260819904914b6e41b88330eed094e10e8252a5b3134439188890f5e12a438088790d931f2c0c945b38e464b5a2d6c5ad0d9216ca96bc4d111154b5633c92d3a51e23e2968c70b10f113ee2ca872d0fea222c24487d4832721dc43c881d0f1e1dda0c6c18d0022064a27cc27b00821e5c1f2829e815713ec23f84f8815302ac00680a8a59f01ac05448a9809a14aa453c00b1152229a2dbc0b90b6e03ca93cc39124f123964f488e4a59b136c44652cb8f1614a2964c27d2591243e284890ea593105c15e52c789ae221a962c6610d794b0e2b087c2a5831a2c2a452bf8ca2198c37652bd84fa1eb415d52bb8f121ef295cc81d0836217a95bc3b509254ad61d68426a56701340c7495993b22562958c50704f6013c01246938e0a1bb22eec5d70bba1a4c3764ef99df21bb2957c799009e14b2956c9c312f14aae4f78906a553207442f490f8d1a157c2a448b39166243a05fc221017d0d3e1aa834f092523d637f858f0c2217320bfc17f11e94a9e3c987eaa54b1edc15e52a384fa0afa950c14d039923c638188f0a53f12c411b417f93ea27120bac18502ea00920b8c17102fe009211bc709046d0496397821d024a0952944c21b25114a7639687ff11154a6e13e87b9057d4a6625384f6919b27844665287895213da4eac21b250d236e4ec88da929727844ea48b99172252a94bc4af10f14a564f78974a5271ee415e49af93ea26ba948c8eb138d249e4f88926936b272c4da528f916a26ca946c80305fd4a2e4da89cb12a94a0610d9280a5131c34943c4a704714a164bc89c31219174e38585d2a47f1c3491f5283928a27a447652818e1e12d411c527f850a459a93ec2e106d949ee3d487ba8f8b1d6c42d47c38f861d6c3e25279894a13c293bc461248549d62179273891a0dc2938c0eb047149be13f8281092549b61708328a4d725b4475c9f111d549a60aa8252928727c44a152678a16143437652658c4a190a931c6250cf149861e8925ca4bf0eb492ec2e10956124a92dc6230dd949662568179247922ee45d89af0cf1495e11c8235095a063a92ac2a52205494e1d38408a4a308740db8252a49f1e54297524d920a27364f68910914b22944e68758926f276c49b493193ea24c2925c14d0049492610e8254a48f25ac922c9f511e923f64e588fc93e727d44f95243894613c2920c4ab064948fe10d80ed11e312c411c48b7916e23c211bc21b02f608da91ec21b046d) (ReplayFast.packedGroup 6 0x502c46e49758afa1f0a46ed1791fde23748c0916900a625d403b915927a24f3416593c492eb4f448b480532186320c4ba915899070794a154975a2d2430c0f293d10a02014c006801900e6417c87b823f011222fc4608c8313de27844ba890122e6062c11184e704d94f763c3808ea2e7273c9ee4c838f5a140402988bf118e27bc4b48975130e4e8c8c58c830ae245cc9d58671285a18e428e93c78e9a4ce29d5c8c712d2261c29bc5010a6d320e3d69399190523768bc805311ba01dc8ac91691fde0b2c0ec93c691bb45e4109805322d23fbc861942922b201cc82f87ad03b2006c9e88089117a27b446988dd21ee08fca17807320be014c1fb93ab035150be15c832f020d50b6844942d23121e0431e851ca85b1e2440e883d10be0eb425783eaa8570b2c0469329284d50a616587a52655509e1fc93dea84b081c01f80a2a787019c9e193dea84709f49495421a72a0412a0fc5690f854f0e9e1891a990742248b4918907e20f146414083a306020ca058feea83b18b4383866a8a5f141c297541ba67250660829417a7262602a0ac7090469504e3c48538a8231b9c3718698a817502c3e1540192ea27bc0339400a81f0ab41c6893b92762442984c7a500ce4c22a06c4cb084a1204278540b8afa46029bdc57526f550264f688dc8ea71d4c3a683f9055d213628380491099273e32f8661139e45caa03c3e70cc220f2a01c41b08d50f7e1ef83d309254f169e2808ca7ef163c2fc53db8f921f7a9c7c82509254b063de87c30f1616028c2c14b035540ee3d585090aca4e3a647c357257931f63b4876b0049231628487870092156c426c5c70a5917162e285bb0dd91dee34781d28e9f14243d4856525810c6e3ce93388107460c0418779063610863d587bc863740ec2108c7d22b245e43bd80910ed61d943d39181230e0b248b182cb22d21dec3e1918b00b21d3c2b891730f02462443f831b109a0a9420190c3040611a423583e709da422487b888703ce23141ca8b8c909b461c8c5887f109a430c101846908d60f9c276908921ee221c0f38c8e86371d4c3a7874d07ee21348618411082a0c6c9de435186a2461218dcf5f065e0d0c82f918509260c6c277839aa30b0c2c05d82ea8ef71de48c2877b0efa46248b993db0ece4fdc8c053fd83f611a29fcc70107e94fde28385710cba20f496584af25a14f6e3e08571230140ee3bc853898fb1de49f449cf8f024622434c05b2671146e41084928843146c9fc8868883b1074210849291af1eac2b287ba90d31d348bc93db2301218e3a693188a371de48c2877d22e6146c3d593f68a3745e48c2877d22e61dec8c487790ea21d348c0805b0a0e4f442b8865d011614bc96588c7009225a44c3853b0ce21ae437f85d10dc61d1a041d18310d2020c3c3851b0f561f042b291808a37020c46b917901221d9c3b287ad22b246041649163059645a428d8862918b231463e4863a31650240ec89ce8a371f0c2b8917327a21e1ca04918b10c6016c28094031ebe146c28e85990c721fac41e887106160eb41f38493211210540ee90c293c71fac43892ea909b1e8428093a30ce6261442689c313c5235e3c385398f521ef2041c08323010f863d5855b26f5020e04187ab0a1215942a493990d16501a041d17900b614e48b488d722b20b248b193fd0f52502c041903b07c2460281dc1d92316273e23490f7118b079c84483e710c7218c8c443e1a30a1e9c8c387c90f52462c3b487a504ee14041fb933b12fe26144f789c3139e25d448c875905620cbc1a1905f07c245cc28d851d0b4e18e481d88c50256116c1d043e1903246242b8865d118a4b2c1f092d0a8174604a04c05b27ff4f449fd53fda3024ff40ec93ff08d243dc0f081e7218642241f3814d2312074c3479404a7ff4ff49ff87bd0f12501e8c4940590c6462aa01c97513de50064bf933aa7ff106c9d290c2a7fb4f4446b915900b64fee9e2808892fb1d7c3de48d780b6140413e87ad25920af4861841923164e8c4be89ed117a460402d93d1274a022229cd17900b6140416582d322b2458c13e87ad05764f041ab832f230e417c3ce853912fa26044f689e1117a235c0828003279a02229fcc7ab01231e1c3de408f8f961faa000c08f000202429fbc55b0f754fd620c82bca7e71eac9f8c56527df1e1c3dd53cf8a0e4f3a9f6c7a526314fae3c393e98f5a1ef2434d18310d24f9e4ad9180a7cb23ac47b53d985d2124a9eac5ef02894c7698e897492b715943e148c5902e20648c48789107921a68c191790a02016c8c093d10116231c46289691386261c48c93d907ee4f7c8ac886922d2106420b918b2746430a434d18300b64f4404588c5138624649ec83f727be45644ad88c712d2261c45f89ef12ea14049ea90c3274607948c593e50f3a461c9e0886922c54f968c193dba7a24c629e7c04d279d21a643484e5231211643c4881d077220f431c865d27b54f5602d93d1011623144e1891927b20fdc9ef915927aa462c9f1c7a126314f7e13b87a5055d4f6602d93d10116231c4b4898727b24f7a9f0c7ad25914f7e99d9158a7bb18e432f93db8a3a45ca9ecc7ad27af09f415e53d58f5a09f421182bca7a713941c653d1804e00bc015908922e6197c283878b279f15c4297532b84ee07941fc932b011d4f360f690f6a7970cdc15653c98a02)) (q (ReplayFast.packedGroup 6 0x138c163833700be20347af43c580d60f1496093b98bee464e1ac8fef8f660aea1e2c06b014a04d405381f9273a10c40418fef0bee4ffc11a918d25e61e2c3c483f12766422c81e9193044a0f1467253b3a2f615348ba4fef8a661524938879b0f62418c8ae903f1fde466402f80af0686508415846c18e661b029d8c6bf0d821bf49bf53ad8e424dca9d1c3f703a14e5e39784dd2491466e1e2919aa65b236c005532b992a315412d8c44a627311c1348c96a5b3073c0e984d50e5e4922960c7b90a9149c63d58548a4af03f44534fefa2ba45f41fd9159233927d603393c893c71e3c4f149f180ae4cb24f7c05f272d27b6165932a93d3086c92b49e18f5e4ec24efc79d26252776283942e93b700f4a1449d980d24fd24e9c209277127464038fee93970164960475380c61d4a4e1c12b2765270628393ac937b14049d149bb80ce509a4d5d2d90b6508ae10b822a848b0864122424b8432092a4b8c70d24e10a4613a8290851709d4145428f84ea0a3a116c217045908be10b822e844f085c1134229842e08a228cc4ff0a31147e27f851e849b0864126424984320922123c219048d0ac613b82b0855709dc155453b8a0214ea156c27705592206436888092af25c44ab48ff92e223fa479c97111e5239e4b888e6932f272c4d549699396265a458c9691161231e4b488c6915f270c457498593862612468c9c311a126564ed89949317276c4c5492393b6248a4a2c9e9128924864f4892092c327c44b048ad93e222b24c8c9f11321258e4fa8962929b27d44a6490393b2240a2c6c9e10b19267e4f0899e9203278448043ab93de0eaa465c9ef1195228e4f688a29037277c40d49b993ba206a3acc9d30eb126364e887588daf270436b4965937a1b5a4b1c9b90dad25864dd86d68b1b26342c6447d92ca11f24afc96108f924fe4b1847c915b257c23e43ab927e0eaa005c8ad001522ae455800a9147228c00548af915e002a458c8b10015505610d94148637018418d53bb84124eea9c1c6a527054e4603c9390a70b082c9c253df80ce4f7a216c50908594c8613e9320a64f1434993533b80ce4cea454c507115149e62669278a597141c96552c980ee4b22487c079121d23c610d88f082af087c0ab42eb84fe0baa15dc27d05750ae613e82b88467086c1194235843608d211dc21b04750a8613d82a0853f09ec14f429b84f60a6a14ec27b05390ade13e82b68a57141c29545318a0e14c22a4c5090a910ede14083b68c6f143431b429984f60a62128c21d04a1095e10e8256849f0874127452d8a0e14b2294c5070a514a9603b92a4a2f31cb48bc51598f6a45629f0c07727c10d4613f8350991f01cc64752df89ae4b7a94dc07b25354abe28392aea85f16fc296542d8c5a1a62a15c1af004950a609a80a0a59f07fc967540f8e12063a196c06d04fa0d5c15d4327864e120c196540b8dba17e246fc8df13b223629fac12f014126fe36b847d27ea26faa02c0af02094ffe36c86dd0be921363c8884ca7f71c94360525f89a6497a9fac9cb12c94f9e1dc818ea7b701b48c053d1847e312248dc96912354f3e11f80af02054f3611280cca797163c2e853c5808615cc9ce52a584fa108c95253bd914e25fa9dac6e70d45103e1978104869f09f420c87b705710af613e82bd0576103c1a7536f8e1a4dba8c0c27d230126964f889a4a4d749ac27553b18d122162329c6650ca54eae13b83430559147627f851c855f09dc15743518f9e0d429d2c4af09254c4e13b831b06864ed215fc07704fa108c15f518b84fa462a08ec11d00494c0613b93b0a52719d44d9c6d7136627a44de518b882e4a4a8c4c0450049461e05c86eca307128c27b51818f6e4fd2469d31311a545e63ff92cc92fb08144be5173a652021a81dc0792075193e32786ec8bdb17b437651638f561eea8acc50900f21a5c2a450f7847e041a2fdc58f0dd917de2fb86e30bf5430e082908993da234a82fc54b0f853fbe17c877d0b4e4f6a48bc05b03ba052c48b493b92760e2a48bc4030ce6245c9ef4f5f84ee503a4e7c20712fb00fc05348198f1620624bcc54b0f7525763918746922300240d440838106152c3e1918291bb045c05448198cbe4f3a3e3c9f512ba11f21afc78b2601020e8c193e72306502c041423989a213da09fc3530925020e8c09183010623747f7835f22b245e43d2897d218624448b1918700e2014c00d800d0032005c7af90f703ce42249dd9189027e11ac2768239280909563b287bc84731a3c0e8885d0e62095209fcfef27a21e9413b85011ebe0fdc20a841b0822462c40c813f08b613bc0c781890926196c4e79173047225e418489c313a224643ac82b10f8e0cbc175413f8f4a09dc9de8f5f065e0e841cd8309027d2446038905f00a60b24960891113da22f404593d123014b0613b82c92795430e7f790c3274a461e8c08fef27a20d7c8bc915900a64fea8b4c81d10b125f68bc835f22b23fbc029918103b24ffa1afcfef11ba014c03b897d06be4602641d41906350d7e03b90c3274a23749e8807721861eb48bc8053003614047af8089118e25a44c393a30636462c8c3841908d211ac15c84a3099a0d7c24983d30762422442f8671190525f686187ad1fde45e44be92c0990700ac9d5808892fb07643d693d101124eac3388673231610644be885e91bb) (q (ReplayFast.packedGroup 6 0x2ed600593b11769353e8af8b749a3b0cdc7af4bb58016020c5da918d27661e2c68e918c976b4ecc021806f014d10b611f8c4a8017002c3e19062801741042168bb500160f143e18207007a41740368d1b0106510c2fb943322be2ac481380d70b2e35546a785f50c0a1c846a9505d8416417409a94430346457c690505da886511a82dc25d04c62e6c6019053894e48f2828c4cf049d41063e1918ca06f13541274d2987f24f0a216cbb500160f14037842d24e24b04854820b22be418c2158d29026a40dc6908d3b284242f48b7840322ad40de215943d217650848648d84a03f0ebc0ab4d29a18e51045d94bb581062ed41e2800b2766081c1058d2901064e742fb943327fe39cc337937f0d7139ce3d393989a5301bc2169271258250e42a4842b20c6431c8ae915f0f3643eca21916d07f24f2409a8bae976b2ed4a0b908320c5346e03680a497732ffc0d38c2a976b346c5da82071a5246325dacbb50f16346c68e4bb59ce6346c1e290fb218e08fc105916d274e0fc41e2915f176a024c5d6919b21192ed6005803d176a14ac9b987210d712ed61e2915f04164e9c1f885070016020c3598bb9176a04d4a1a8d690c02356a5dacbb50c022eea5dcc5f7078a457ca19808322da43ec005803d26e61cb480f813501ae459c27190271772508442e940d1a3d409e13e87b327ae00941d98156a03f1cec5dd4e739a36002c01e918d0f1614bc29687050bee50cc3d393990cd9346e005803d078a01bc2169271258250e42a4915f0eb614bc29685bb0bf21cb473982050302346a739d18d04164e9c1f88d1ba8862ee62158bb9026a346c0d1d42122d9002e0ec83c50106002c9e08207041641740d18e73203e416c82890530b4608949ff823525da33fa739c3c500164f04103820b0106076482e81a320da409c0418207206e17dc73985a1208242163c392f2a04f020c1e2800b2782081c0ec820b20ba068c81b906d0b4639ce0418207206e409c2fb93ff2866457c3d392ed1a9e08fc9cc90770cde43fc31e8e72a06f409c02e9037210a43cc8b880af029600c411f850122be2aaa836d03f0106002c9e083c503b2081c105905d034645dc2d193ff22be4bb4a218d4ea04f409c86090bf20da02bc01a85a300c2033446488cd25fa25dc9e354498e9a4bfa0d1c06f085a49c4960915f20c610ac863805d22ee510c6a88d3b034640fc27f80af006a2aae0818aab28914176a269063206a4172a26d45528ae0174a26854d206e421487980af0062089411f810311aa23644658903019a1804137544d80ba45c481c90f5289a00d42d180af047e033446490890205515e860854d217d51560379271258240fc8ae80af04ee017c863917709fe00d484694430296040ca24d39311554f069e09060a82f01bc9389062a783020c8c6903500164ecc1e285f72892024c0a193c122b6017c8bd90f9279e505c99d545386b24c82a28c99f12ed4ece9d990a980de49c48c6506da04e41b4854544f8e4a0942a26d03921ea0894843506d844a41b29e7d03d279e4312a25c05f04ee41dc81490a9029600c405788a6a89350fca23d15f176551169dc8142a87f43e411f90c4a6f71e449e552758cce493a81ac06f24e1002e81a806f0016420e2fb87a726f540d600592711a5134d639882569a531e2c68ed2f30bed002e1e28d1d00de01b4831800b21f5347602180a50286418c1e28d1d21f64ee40054d239eba1bb2005d18d041645b410381d922fa140403090c7207e457484683f9029608fc057803104ee06a49c3800a9a3b010c1e28549085a4b04a1c875b0a5e14b4382858f0bf21744396872f1a3a082c4be915d211a505469190c721f608fc6948403233934a665c82252079348e22f87e90736134c93a4d1d8856511410393a7282a0fc4a218d1b1a3a42f48789035210645bc8ab8225080632e268ec4431a69346e68e8d291a36348c425943ea88b10ac8ae916d042243240c094431a3a34d62268d34a887431ca20c23f21f5457e3978250977310ac5dc8baf177e212c8b790c922bd50fe21c916ea17742ec11f90eca87b42f411f90f0a1930fe41fd90c8a7f7168c97f53c7a78e4bfa1e2d44127f601aca1e9271078a00fc01e943ea7f701aca1e9271078a010c0088083276608040e781d309aa4fec924505da0ba153482d544180d60f1400892d8a87f080404c93ff046a2e6c81e90f9044a422aa1ec3c5002201ac96c943b840246329ced39d22f90f163e183c493430d0c30682ad12362682a1cc7b10a9150d68b3917d286a15344269176878b0f14035916d03fe029a9cec54d22ed0f161e2939d21f150de030942ea84f509c99d517f8b32168c2d2917122fe1e4429654359026465aa19c6e10dce17d2a18c0d3004950be99d87a5066e509aa14c72524914fd63818234a72b1bfc3a34f5f820a4e5415643c580d6020c05280a7273a07e41e281431ebe09f495292c10bee1ecc15d93d7065e06c49fa93b320c245ec8ca80610f424ce44c09393020a02b401287610f7e46329fad3ff0a0e009406b85970a5a14ac2fa87950dc219b27afc08327ea3d7c830915b22f64594030933b0f4a0cdc1639427930e246c1565421a2ce0b1c8ae4f5fa7662134830915b22f645948c78061058e1e94271833710263d7a9fac0830a9249c43cd87b12793459c831915d2332) (ReplayFast.packedGroup 6 0x475c91b831521f9466691b91958f1a4fa28c8c31b231f4c54044517f84024bda6c9c5a31b25242e4859230a2fb09cc8a8517b80660bd4146517780720f04147517180c60fe4157516f934e25928b5c797053d459636c869ca2c312ac936515b8f1a458a0abc1b302ad455e020806d218943f63c6829c919f18b49a94751847e02bc17a803300ba09d40a582250196232446788d12112228c481890d02021d44136837b0519244602e90892812244408050f992f622cc14750f7851e43d65da8904a1e701ac05250c9807a0292863d227241a1e2c4ee50c58f5a1e34860d3d705760a7c92f829ca11b2334455490b9216423269dd15f1a7542fe2a5908d8f8648da845c06f0ad20292843c72f04a5242e2be923691b7236c4855063808615d405250618cc2063a81fc179095a1c3491e503d80761474147863927cd3fbe2a59271246d354645f88bd25562734147828d055a0abc24e83bd05b612fc45685d5929e10222e7c5cf0dba1752557c7a500ce0ce4a134aab8f72045c15d465b8db217ca327c3670f664a8a304c3671fdd06a632d864e8017052c0ef81a8800b002c002860894ab117c278499b8926260e18880b78f9e02da46fc0350b46182c4ce899b252a4bf49e3484780c20c6c19d9418878b0eb41f541498f6e0aea083c3b5268903361748776800b002c0a480cd000a4f6c52a80610016152c1e2857d020e260499c8537108e4652083c06d0f5a0aec1979393020d0f16066800527b62954030806d0016152c1e287b326424f5c197841711be4ce429b88472339237e4c0939304e6431a083c273020e431411e81ff082e0742002c00b000a052687d857d21f100160418a55019a01b4005854b000a15f43d6857505760cbc4c18149254a0f14690917522ca43148c782730b42204c844899b0c1506b613988df03590526005854b019a2954002857d0aea260c0418061207a34848ba919522ca463c3d085a110262aac99c400594aa0184066806d0016152c8c68573155e45b48bb916709c6219c8ce87b7254a0aec9eb90c728860cbc1fb81e3020e235446c9393252a4e1c4818981035209b499c8149000a052c111874d211a147401f82071aa140f61e28a549b0b1b9437585f4930714cc4c14aaf94aa14cc066898380da4ee248dc6670a610f1629985f685631f4c05bc0b705d509ce02e90f6819b260c00580cd04e64572066c0cd14aa01841e2800b0a961e9499d8981130e4e4c48d8aaf0afa459419b8107056250fa557c00b0a96295499d8987123626049c987a500c20f145578337020e0ac4a214aaf819a459a158c2b1020d29560058aaf217d0ac611e93a305610f1600583c504e645741e2c0cd0016152c02f83c5041607fc6c2856922f64cec4c0939314a936161e2820b23190f16066800b0a960f142be85691b0a4594163916a9a431e1c4f343c58a96068c84583c52876431a52ad16521f2431419b90f6819b03344c1c00b0c1341842be9062819b002c4c180cd04e715f48ad40cd80be002c4c185750afa152c0418d21267625fc4c088cb2726267c13990f922ea421c09a903d015e00d42d18103019a097430442738016152c0418d21267626044cf8901272625fc4659295130e140402f8277130615d42be809f013a43e48ba8273218a4f3c11f810702060d0c0568003232229544f3877925fd36563c489e69a43002c4c18aaf8ad215f48bd4983801640fc85f898322ba0184041800b0a964cec4bf8981252a4e4c8c6857322ee510c08381031a420cbc1a18003026a466455790a90c72465c35e85a10e6618224c1d15d013e0764030854b267626044c19393270e3654103820b218e510c846916d02960fe40d44d9583b243e4862823f0206041c00481a9054a365285fd08b001542f6a28860aa07f002ca1d903f211746342b3917c9a43510c690503fa2ba0184280800b0a9609dc99d8981130e4e4c81f4609a6764c6c3045087a10e005c006806b279e295439d8608a10f276c050903d007e42f48454d518c72062a139c1d9210e07e48b5908b217a40f439d84e70c1209cc2cc85a1044635448c750bd807202bc2d193cca177135c24950a9863a0e72843c06b03fe276c81e80af020608f40e7935f0292421c845503f80d6276c81f80af020608f40e7935f02924234843c0311161420e3808872a0db10440e9503992c623a2810c4cd09e936568af8ba69b0b017c8bd942f22c9354618e80f4976b4bf499d4aaf8a3214742cc85a10ef2465c18e808e94ab16642d080f3063a463a0cbc7cb1381002e0cb806d001602a4053803d14a92aae98d860a94ab4b04a2246c18f0214721e2c061285e34a48b041978f86418c1e28bb5032e1b04863800b14aa45f497d823f22ba017499d89812726041c19b91668d83457404183c500162ed40cb80a9155e04d4360805d267626049c98aab1a43040c057903e95570f14a2146c180ba43d481c823f015e2aac08181db2112421c8bd899b007e45fc3608608955f0f148634aaba2be313a0cbcbb500160f140379439014e009c01e803f032d29566c2903718c1065e8af90c700ba2954a218d51155e065c55580af2052076c8104a5580ba2954627823f217640a487e944b015e0d0c46a810498c331846ca819b1a4136166308d95033a361282ec3370559410623f842ea04f010c7afc78b0a59)))) (q (q (ReplayFast.packedGroup 6 0x9c016802b233e429c4e1c78d13430f8c14f43139216406c4d0802f00560c4a4dfc819246115863cf89ca87870f0c2b049a18006475c91c840f0676242c80d805511b6230449e880b27a5236e485901b0116021c0f281eb246243a4853903b1032486c2a7920c91a716642cfc78525fd15863c1828e80071f0c46d919f0006158491340038a96242c80d8003209e00a42cf840f2472022c45f92951222234c90649118f0a4fea2b0c54b0ac1236e82f88db0f5624422b0c5611223486c91c879d1216406c001904f0052103c98c48db8f1a1ef2469c55b24361e7401493188c7716443ea428b875a10a2001c28b0005167e485901b00b201548df8c8f20d5108646d816a877b0534129435fa37e0c663cf82ac85174e8c91842739216406c6a7854f00924832058c1ed22a1000e91380b1000646fc13992311216406c647906b00aa1eb4207923906be4834017808b117a4bf418d921b00f6159495e8bcb06aa0e54210427392160a2c80d4003a3e6103c91c890b203601643cf827320d60d0c156891512324e4c9cf81050006090c043855303d60c4e90692311032429a139d2390f3e103c8a8812b23e6242c80d81ed04e60a2e2a8919c84e72ddc5078a0d016a242c80d805923e627b45e5800121d222f403889cd176a0ab490d832f0aca049c10a81af231102c6913840f2472242c80d905f016213bc8a888090e7609cc8df8059051641ac0958bd3057b1c0443c428b8f3e2682139cfd70f5a323c13985f68163489c82f92391216406c7eb80b1062a0c648cf802d051646fc3d68c8f27c209cc83590e9218e486a145c90b2036489c82f80b1062a467c01682ed081e48e402c879f0116242c80d8059005a22fc45e92ab139a0a2c15783b907ee1192058c0b1057a0ef497d8313237d0ef6485901b004e00b414e919e862748e43cf890b20360164207824320d604ac1cc832f01650af682f80b1081e48e4485901b1fae1d6c3c6919f005a363c90d8273237e090c835812b074509ce03d82bc8163103c485901b01620c4c8cf802d1b1e486c1de91bf191e4f8403d906b21d24af49af805522a20cbc04688d304e50ef66c7921b081e48e4485901b00b21e7c121906b0256270c1cc90a7065e4e749c482ac84871e7c02c83430167022c99482ac8163125423f84810862103c91c890b20363f547ec800d004e01240238045241a467c85387851b1e486c3d5939d016246fc02c879f011a22fc6a892ab032a0a3c21783b908c902c63c2827509fe242c80d8fd51fb2323c95e93d727c241ac19783f721d201540a5808d117e22f494a92ab114e502448892ff0a3a0a3c05980b103561c6c121859f0c760ef44df4d8f881e48e4485901b175b1e7498c4421881e363c44388931b35103e91c890b2036103c013923720be10848278049008e0114906919f214e0b1416782d10f0a46fc8eb91f30f5a323c9f0906b21d2015497b8089175a22fc90d92950a3a18f49dcd23124764ece2b29398a33704e41d14421a46e009c485901b0842475c16482d3059e46fc8f9919f0f5a4f84027804b0f1a43a490690a700ae077404488c1133e430c8cd9226a32315dc3e050c3901a168c3054421a46e009c006890b2036430c8df82c5233e012c3c690a70842486c8c893b183ce45429d1c5770f854e76485901b03ba4e1e5d490e8a187242c80d8c8f257a41ac1978055015e320c90d935f0112430c45e535f9216406c8ccd199175340ec918440fa4722ea482790bf081d4b0e3d687c0a33b486c485901b07c24b0c9068553244d1056485901b0aa2153c913937d2419103e485901b081e48dc20a919f058a0b448df91f327c2466692f90e8882b242c80d8fd70f1a0a7c14e84ab233243a48ce91bf05960b248f991d7060e10528cec077218910568cc90e903b23f5c1e8849309da105423551999216406c0f281dd23e60f8c853440f9216406c014919d243646648358055011222fc45e88cb2112103c91b431386260f7414c440f9216406c057805526be467c16291bf00f6103c95e535f8f56242c80d80290f1a0a7417680cf0b324c6c90685a3244e4d4e2b087bea637156c29651999216406c91b919923ae323c8df82c5233e1e343d587c10aca48c298ac7b905754676485919120354666485901b1fae0b2416791bf233e01cc86251918f3a016c014918f26712ea691c890b20363f5c8cc919f058a0b3c168802d246e46fc8eb91f3191e4f843d6906b21d22ea418c82bd00f6486c6a790c7a5ee2eb26a7c90b2036152c2a8854f218d2eb602a91909753242c80d9199233e0b148df82cf23ae48dc647906b00aa0b448f993e121d200b491c919d0f1648348a881e1047e353c1978355049e2ea409c92270aa609cc46980889753242c80d82d123e60b3c8eb8b7517520a145d6846107454676485901b191e41ac02a93e121d21eb491c915103c208fc6a7832f233a4f5c1fb8911117a25e40444d4fa7c243a4485901b03c2323c3d692bd057201ec6a7921aa5f74f848748c8f0f5a48e47eb82bd00f6486c8ce82b925ee353e83590e922a208fc485901b00aa353c09c92270aa246426a7c39908be353a97bc90b2036497e0f09150a33b48e4647906b00f6486c485901b27c243a43d6832f2336489c2a8831b13024e4c8be519b8f7e15dc91851999216406c8cc91bf0592) (ReplayFast.packedGroup 6 0x483401780b1237e3fbc9f6921a9fdf27b47eb80db029a01e40e9868d24613f5e485901b13da256c835805512024834017808b117a273406d80b1237e000c1fb842b09aa134c26b82af27be05343cd921b246e01e40e788010a7a1d743dd49eda3e6256c485901b20d60154480920d005e022c45e89cd016246fc4f690e9085626ec1fc921b246e34ee8a8823f0426159469d4d958eda20f2632c0db029a256c485901b20d60154480920d005e022c45e92fd016246fc0e681d100f219c490d87a50a7527b606d89c383fa48c24adc0031216406c480920d0a9e486c2a98fd69203036c9188819246d236e3e3892506051e6606d80b1237e242c80d82c50596467c8f989c3246d002e45e9409139a22fc13b917107f2052c3aa82ab24ae002a331d2f7233d195e3cc804f0539036e85380db246d10563cc866287834a2c33c40db9216406c1e0939d243602c48df919d233e0b1400187a7005641ac02a841501b6022a1e0c0b1237e242c80d919d233e0b14015906b00aa036c82f808c81b7417c45e92fd016246fc06d933b2435036e4ad92308163242c80d906b00aa000c7f791d7246e02c48f989ed27c23654874923b01b6429c0ee922706cb0b3c3c183c7010e241c14740dba46e02c48f98fef23ae242c80d826d233e0b3c06d426d8096270a06dd237016247cc4f6890b203641ac02a80db121a4e7c82f808a81b7000c91b80b123e6365491d878327c243a44f6890b20360a3492f90c31fde475c0018c6506f231641b29237016247cc9f090e9218641ac8a8824f27a102c686192371216406c8358fef23ae000c3d9805505a64bdc8cf802d11b622fc46092ab12020f0c91d80b121d2079432b83b90782429c93a826d031902c6485901b016201dc91b890b20363fbc8eb82d325ee467c016906b00aa236c45f92ab078648ec3c492952186000c3d9827d0cae0ee41e090a7029a1eec2a580db209e0c9c8bd82f516f21e140a0856d2419036e06d8045241a40f63c2903ca5f71cac92452f7a46e46768ce8002a18748dc97b920d0f16430a97bc1d9246e242c80d906b1fde475c02a8003005e4bdc91d878125f647cc8ce919f059e021c45f92ab051e0f1c853931b841248c2980c00d053d4bee485901b005e000c16988db117e4aac1e19226a5ef4bdc91b426d8446454411f84e304d94bde6ca8002a4eb1984918523990420eda06dc0450a0e199c012853101b6064232bc90b20360b4c0168055010e22fc95583c324761e2445e92fd051e1d343c2920d0f76242c80d80550cad489e8cf919d8f1a279a32bc55b0a96195a8ccc0490a5546263cc804f0a6145f617a8bc0a18f1f4c17550c393ce000a7f7c00306b21ecc91b82b913ce3f66001875d10021cb40ea4fd78bbe489a7eac1510c6d363e3b6875d1079354601489dd80aa022a4dfc68d0ab24b02464c04b07d245aa332c3e5053d198e027852e8caf4ce490d45618bae108634386810dd9000e0019236881f1084147435d8b324bfa189c65f115109ce3c292ff051a1664176935083571e2c2b6856080070c4c00191d7081e48e4485901b1fae06ac90d805b06ba152c139854f209e48c49068663117e22f495589cd06be46fc3d680730cae467c8bd8783273248ea331c819214e242c80d904f00524ec4043435da47206ac90d800323ae103c1ae8aaf237d0d761ae920d247206ac90d879d1216406c189840f1fae01cc32b933d233d195e02790c48bdb013493a4561809227721aed2390356486c3ce890b2036103c01793188357242c80d81ab00ae4e1a0d5c00323ae48e418985e1244e203403a87ab081e242c80d8fd706ba429c015939d010e22f446089cd281224f41af91bf0ac2152c7f785530ce248c4906903b0d021e2c8748363029606ac32b83f70a5e4a8c024804f065e413c8cf82f50715158691c840f0006475c485901b06ba429c015939d010e22f44e6835f237e23044cf88bf25560c4c2f09227101a01d47eb8561241a430c82785ed233e011c86245ed9216406c01587ab0f0a0a3c1e393b88ac323044cf88bf2556178491380751fae1e2c2ad92710bd2182c2cc92cb255e4c6c467919f0092198c827923b071b1e0c8bd435d8626178491380751216406c7eb838d06ba009c016802f0052467c906904f0f1a156c29792af24e219942dd88ce871b242c80d8553137d0d7600191d724720c4c2f09227101a01d4284840f1216406c04588bf117a230494a89cd127a267c1af91bf04fa0e3482780b5008a0d74012814d21d10e361c6804b009a467c488920c871b182c2cc85a3241a1e2c98d435d832a48e4207800323ae0d7c8df831300ea1eac1ae82ba86c717a42f6435f8f3e4c021aec0450006475c91c83130bc2489c406840f1fae0cbc1c5838d05da13842b0915109c647cc1ae836306bd0d761188045016a01d4284926f004a053c0b6817309260d7421784668ac3045c9b443138006475c91c890b203641ac19d831323e623244e690890ac246fc9f0917d21d1353e3058a0d933e2302464c31323e627b4485901b0006475c02a840f247222f4464808b010e283482780af1a9e429c9ce81dd243643a43ce93e11a3a46fa6a7ca0d209e152c485901b1a9e48342a791992435353e4f6878b009a270c296919f0b320bd406749bf937e4832506c27326be486a4f6c90b2036)) (q (ReplayFast.packedGroup 6 0x3272a42c7c7124a0bfaa41c703279d52063eb8878a8ff39fca3ec72d25ad51ee03b82b6a8f312741d38435050a0f24a2a8304a8ef1e4c14d547585b64f4261ed475187a097464d547584b2098468053d1854a24fe260821912be24fc4a8893727a14d8e456894f080924e647e8938a37f128c69d4d578dfa46fa6a9c4a709e9350e14d87970f2621ea558c0e525112ab69b194751aa6350c5568ab11356355aa3ac89b1aa951ce1ca9276a8e30b6c1bc8302a8df12d443c546d8b1e172aa35c4b5046d51a61e69455928a24a29e9c92712864f4aa1ac1590c814f4e181847b07994e763c7808e97671d1c3a4871f13d7198435f48b9917227aa58ccbb316324d8e44e8d54a4eb065433c51eb8b2e50d272ac2b326c529562658a5497672c645d98d569ca70b8408b836a9ca30fdc1528443235e51048f54bb39632350c26884a51766383e1cb84f69aaf355c4478d54997b11840554b83815612949c34b19997a2e0c9e98c91273a49d49e684b11cb21c0c91e8159247e394494f8e530dee1ab458c8e55134618947078642a4eb49d4717cc030e0238bc391943d8c321d1a717d4691cb12c6658d8b19135e5154a1e8e2ea8d3223c72d543b8e0212cc39184d710f2222444587e32875519606f9464a8cf0b841c981170ffe136c1b7546581aa0092a1ac10b017d4f4e12d93d3286950fe3c8852ea7a74f4ca0c943ea8c70f34a30c8b913594f4e131825b27a5517e9458408a8bb1c0443b545b8dfa0fd2a2cc70326d1383e94f923d1ca605e44188e0ea8af20a443b544b8e06512aa2ac6ad0d66395472994518e36069c4249262a89b1c8c3a2539d89664e7493a544b91e248f402280d902da0092a23c2090e894e769ce8c02a88b130438d81a710920934204944392a223e2a20c7b3057150fe44e8c16a83312c4a0c543d89661c0444788791cb61f8c26b872311162224a1dc7af032550e647989aca86b227468154198e0643a293ad27519ea098c68053d3a7a64a025c1c4a528320e5c11c8b829b37038c6cd53d1880a08fc1a24d9b84660ca419181771be92e0ea0c93d11b362e0aa17c397015537d63c9829e9b370e5c6cd8e7f04ba38dc6824d9b894a1c0443c88771a76503405587e71c7637d42308e810f86366c1be82a5234a0ae415b876700ee01cc41e86b322a150669e88b83094a506438088771a764f343568c19284316cc268872311121ebc954541997363064a0bc4d1094a4e1c27b4b9b982a09745cd5387a5021c3c9c353d1911e4f42a06c4a50722489a9fdc62d0d354f469e888911cf94f9e4a283ce9c6f038c9404ceb9c6e097467553db854a101a9e9cd0101c630529e8c88f0e02305c9e7c61926fd4f363809368a7931c7c9e3c6ad0e894f0e35692e8a78306041f753b9880a08fc1a653b180e600929d2c20926d31c843a24b83997a4da41cb8b82a70f0c7443c5369997a129464e8239111e327a99ec93712a532f60ec825f04b2098465e9369270e4cf29c4c4cb09ed4e1e9c493a5111e4e1c68153a59a024e7638790e8a67b313c99e87031cad4e261cb9389047239fa9c4c397047234149c3c0e31fdd4da60ec8cbd04c209645cd8c1511e24da418e870310f14da60ec8cbd04be300c60b823926bf223c60c533d997a313c8748c0326372ecc12f8b82997b12942588c4f997a4c6c132825b189d4c6e64882591a854bde3929250a4eb097412d8e56a4bf0e9c152893f126e0d1a92bc4a92461492e973883ca487057c115523b8d9e16ba91bc187247948c61ca9227899a13da326c64d0dd9486e3819052a41b067420451bf8e3e46fa8f9c49d0dee03248ebc167045d46fe3528744a36346c48cfc7ad057146763cb829aa2a3419c8a2823f21c143a60719348a18723ac47150bf8996116c92150a79b32113470d506ba5060f3a830c04b0531413e0ca883f085140d669680c91989406e3c6829a9fdf1c0c4ea4fd984b2340a7ebc703269134ee265845f09e931963c2917a9897010414e4ba993da15a40df80a693db15a481a49c380aa021a483c1eb22ee241c00049bb829a07f4022906092b701c4925490b8f4a0ab2480c83d075a4e923ccd31f22f5193e3a682ac885b431c24940b180e6193a001c0b1000617bc21646c1869624dc49f442d885a486a331c723111110b697b919f000602c406d91bf0f4a42fc485901b005a10b498c46098c7a1b02216c0b10006242c80d80db237e0b1433140db80e61822058c90b203602c48df80db085a0b143cc804b233d10b606d842d263648dc05891bf1216406c835805512b62404906802f011622f44e689bb055e0fdc21688bf2556036c136919f08d21e141dc828e937710b44ad890b203641ac02a8901241a00bc04588bf2556036c3a6923704da467c14783b908d2242c80d8901241a00bc4ad906b00aa022c05891bf246e1e6c45e89cd07ee0aac1978fd90f7910b64ad890b203641ac02a8901241a00bc04588bd139a02c48df842d07ee10ac9ef921b175248da216c9ed085a26ec63292490e5e31924ddc0db138610b68f9895b1216406c835805512024834017808b117a273405891bf21d226ec1fc921b246e34ec8f980b1237e43a41fc890b203607944f6906b22a2093c21649eda3e6242c80d906b016246fc4f6915103da3f5c7f790e907f208fc8af8c4a9fdf256c485901b1202) (q (ReplayFast.packedGroup 6 0x73c0eb8203084d39ce10e82391e592f7e2d18bde8ea3076c3a8445989ca11626e5c05703ba021a66ac0af019d31b69d18ebe91674e8c78542918522026c5ef42919b96010410d8cd5004e39cc636815f02c2147c4bd88b305223d8a739c09917bd372e0218041007e39cc10d8cd5090a1b7c24786e907e619bc6da81671b9553562ef8fb6a9a709747a354d18bde3edaa67cfb50aa23efaa66c7a726f9532e97f94c9a63a022aa62c48f0dd24604a6254c7844a3d1aa62c29b104d530e20b938ca9833b542a78ed51dae154c2f08ed8a95f088410e94aea97f0ce41648d6ea97b1a2c21454bb890a1b7c43c54b9a9720cec19b8f78a9731bac37286df0dd23b9c19c8ef8a96f088410e8613024d52d610f8221053a09ec3b08024a96752cc16082cf1d5d52ce7a882c91d5952c67b182c11eed52be0988126a95b4a5430442478336091a972c707095e4b9214dc3e5053552ae064822ca9531e443c786688fa31f4437654a784fe09f41b554a58dea490aa51d281008a294a9dac26904d62dca0e3c1c3038e009298dc69f0d4618b43614c9b906a20e43bb41c989aa1cac0e4825299231d9c3ad883c989f13540db824e98071cac0dc82508bdb1cac0dc825288e313540e2824e860b1e542f6852f01d703ac11d4301860a11c41804aad8e4e4ed42fe4a5f973209745d84a45a40240342a7920e8b6f29141318a5e8473300c2db8aad263608e46278c912906326aa50c1110a8a17da601c239155a16dc6488c9b189e1c0c9e78c029cfb1a0c3764c9184c2098c6484c9b9cae097c64d45b784722ab42db948d04c639f2529c70f14a539f644e8e7ca93f1cb44444b1989320ddc58c549d8e1e12d443b549b8c264bb2a37c70f28dd52663cb82a0a92f1c3c92c54959052190aa49c7270a8a17f2a46ce5711363962a0ac17b282951fe256947e8b6f08e455685b704b638ba67ac37516330b6c18145b784722c6467a94830e064dfc38185b70e7e4da22dbd2810e06294c0bb85b70e06086c3768a5302da12d411b874510ee1ab49738636a9031c0c3a34ce590ae339267acd03113a33d2a3dc84324c5429e26d888a9cf71c0c92c4bef81ca4a025cdc70112b9294e25a923c928f12d494085c125a108e62548a531736251c2308d99047252040554239865e294c58c8aad173608e44a38e1b08c22fbc3568d3b1c720a9442e8e811cf6211422181a721b251ec8d94e1b89a237c25f7caad1632294c5cd823927f2305a4a3c94716322ab45298b9b1c362fba73cc3a72889386e11c8dc91b32340c8538e1b09420a1430c8d3b24621d2471c8df30d661ab426082a5074e39e473d8167034e0f2420293a5929a25025f7cb9b182d251e58c8aad14a62e6c11c8703247a4e940558703247a05e40ac8fef018208dc1b98dc91b3239e470d849d10620a14a45894712562fbc43c5481982e0e546f942399b9208e4a469480a9230a0c17e548d894e08dc1b98d99182e39e41ca8df305b61c3c940923d018205640bc8e1b093a0a14418948b28aa0bf2a40ce7d04ba340a9afc28305fd33763db82b8847312a411c8e7d11223a025cdca53155a2c6466e935f1735416e266839c97df1f5c1824b9b9736129c5ee870f29022fba609c3a509252fbe5cd8c150e1e416c0bc8bef02b24a0406084a7046e304c5e5948d12522514418948aa91b12745e58383050a0c129afca5326be5086254870110ee5134a2386ad28414d7e66e935ea91300fc0525447895234ea950c4a71a753d9630887429cef12a443c4e758e06129c91e84d10e46511c27a4cdd94a62ab458c8cdc9be3128c23084f499bb2a0466e4dc780e60ada6cbc37905b61f6c06483029a030a941a34ceba1ca08fc8344ce5837e10a266ec4a919ba226c6e34cdd99ba1f5c3ed8e7719ca09749688cfe99cb4b4473a4cdd9be23374a46889b2542340266ecdf10432118422f87c31cee33946759493093a13041d3825d1cea365c1c1828524624b4466e87e505b60a6c7b294849cef2ac444d8e749be337c4a4494910862118422f8ce519d6524c1d3849d04ba032473b8d9707060a141828929128a1c1ca2b83caa923524ca46c25d29195226a488ce52912524e44d8d00a91320c48f9816711da2514a44549188c2226ca46c88f1cfe386626884f499cb339412e8e189be337c4387923d02f2226c70c4df1a50208dc0608df102b21c3c91e4df1893a48c46f8947112522514a46889b1ced523e39492d6a91b20c4a44d48929171274142844d079d522644d8d969be3226c6f85487899a0e542784cdd9be2097466e547f82f208caa39c79305393f6626694729b2b21dc61ec879150b1e3c6ca87ea94a7294c58c8aad1fb22a141308c3c8d131d9c3444c3d911e30f293fc38324fd4a865588e74987b129c10d8c3d0e063fbc91e804529063064268872312ba1d1444485b70dda06a43418d0582a2327e4118636987b305455884a70e1e21dc43c939d28fd2a16542889b19350bbe17783c89767105c03b92a0950b129c10d87031fde48f4022887710f21e3c5d985c10fd62a043e587cd26d24d4439086610bfa108435f4a539fb2223c5294a818e024f3a529caad187a294c12c8a85150226ac6824a57894613d2529ca5314ae26ac64f4fd9955a521c7ec8c9ca90f2ab4a438c17094e1c0c91e88770c322ecaa43ce7d04c2) (ReplayFast.packedGroup 6 0x9c10d85990a4e17bc0a08ef717c22e4c5088055015e33540ae908c800352ec69094bb0f0e040c06286eb0922122c36f83e10b9a00048c5931511ae46041b78aab1f7e3ea437286e90d3a122c4468edb1f9a168c1b245378c16283404443659836210c610400182060f8400080c50dca1bac2fc83650dbe1734a6e84850916222c2798db51d763b0c75b8eb30b46139475e8e610e9e14da6dac48b0dca222c37585f90f7236d41c7874f22e64a8c08b8f8d0aa63e447e18fc69f1b3e347d88fc389ca21fc607438f9f52154c7df4365a9823a8a000d4dd018a0d94a5b85650dd61b7c1f085cd090a122c2798edb1f260b4c1c7800103da3d0a1c7c2d30436230449e94bf1f86202c1c754bf902a230449e82d304360e3e2728cfb1cbe03241c7436586ca52de08194bb0f0e1ee43dd4d4f9a9e00029d9d27b0d3945ce245848f0e9e40ec214453790fe3b121b2c5651d79040e1b2810329761e1c46b8ebc86cb52ec081878729ba0d9416488d71ee90d96a6e8103297614dc767805922e60d947ee808b117a27341af8d211dbd4b0e045932906bd45ce29b80c51db2154c1b28ed48a6f14dc0818fdb8f56152c5d94efd80b245cc1af4db59f86154c7d74bb3a7de52ea29bd4dd018a040ca5d83651a4200a43d58509043e088429b827b004a012c5d98059011622fc45e9295139a0d7c7d78f0d0c123f6c9d98fca976714dc110821f0a1209ec012804b00523dcc7bc8f6f1dfa20342d18d4f1b9621a678a903b1ee914de01485371ee63dbc7a88c650ab74a1448845378052016404588bf117a4aac4e6835f1ece31947d7436582061eaca5d855b27dd040e06294dd0922087c24282211dba3afc7e08f770592040c7e783651f5a4ac41918f6305ea53dc5e0436582063f3c02c82c90052168c2a9808b117e22f494a89cd25fe1d344e58536820701641648029043e0884406833906be245448c893d273e0e2c04582f50aa63d8c9588fac818b53744348ebf018a1244081848b0bc20dbc1b28ef71f9e0cec4c3c13d17850d9616493151eed03164348ebf29ba3b7408194bb0922087c242848b04423edc1b2836d04fa03147e78fb70f3a3afc0148fad0a9e3d1c02d821d26324ce416989871f2a231c04481d903ce07847858bb31e41334e1698f948a77530c790436590d23afc0818fcf1dba537410e92c304fa0d947d6854f108e3bdc29d81a086cb537476e94bb0922087c2428221018b141c3c892b10b7a0094191804d018a3f240adc56b29f503167858f6305ea0b3c13a805b0a0200a4242821b091e3f441f98783078e0d948bd8db519a6056c48280c511454b0e08188691f9e1e7475f805b29ba3b740148491043e12141108f7705920ce41568919273e022c2a78fad25620c8c7b182f5297d21a643493a31d7921a643481030dd61b9496187ab0bf94b0e434810329761e1c9a9941aa0bf3b3c7bc8f71108e3b9a434d05f092252ec3c381030916087443482390a764fa41b64fdd805200bc76a48698bc2088410f848509223f7419192b129761e1c08194dd1e6a3cec017805b10d2261c463808b05924fa479448699e92178479d879d10d13f7608194bb1fba183c3c38491091652dc961836ca98b3cd42a78f3aa96f040ca5d8fdd0c1e1e1ca5b916328371bac37285fc97b32f649778bdb06f23032977c37706fe2f925eccbd917d60e145f34fdda97635463c3825584aa1faa29dc221043a185c09342bfa5de033a081d4bb020614ec15f49179f6a153c7d4453b8f0e023c3d394e0884f0b3c63242bfa976040c7ee94dd1dba3afc7d68029057e109c7b18c650f0a24349cf879b0f32354402d853a8f37153ca6a44278f2654043c98427011d14ee7db85378bde3bda213c21d0c1e068215fc7cb05920b3c1698f771ec63e5413e87b30f2652d4a6280150eed040ea5d94dd0922121419195052a063b7417687932a02040c110821f256208742ef8585034308e47a341038052088410f92b11f5a177c7db805b02061e6c63e87af0f66012c7e98f771e160b2448b808b1e4222f421392fd0ce214ea081c5df1f6e016c01481031fa61e849f182c91eee036c15d8ef7065e506a081c5df1f6e13fc15f81a102050afe16482d31eee46047ca410380b600a4045810311820cbc49e8388834313a47a341038052016c04588bd21124bf445f85e51dee4c6429b933b015e040c3ab8f77114e0afc0d08f20a83702bca0d55078922122c40085e506d5540e3d394bb090a1244a818322aa0b52ec242849106463afc3d395038f261ef2a80c221043e4ac42a585df2a024bcc75f55018a9654042a792f31f6d54062a592f31f5953fe0648bd89fbb1e447ee54fd8ad616f4a7dc65d0a5153e637586e50be5211e0578846a9ef17bc0a04fdd8b7a023a7bdcfdd0f661ebc7bd4fdd9fba1edc7bc453b80b614eaa7ac7cb265d53ce10d821d1486291c12d8a50828f185c0a354f19efe3e0ca77c79129cd5376a6e8f86a31f463c4de54ed847e30d2a75c21f043a1a340e75361843e08843b99360a9d31e442b594e78b7a14b2a72c0912975538e2b487be98fb087c1108c7ca9bb53747c254e18c1e1efaa6ed4bb0dd61b949d194dd0aca537e04887a70be55376a5d93a30f0e1f04a6dc6eb0dca1e9c3d585f2a9b33e0c8c8c7872321535e2be87ba884f087c245848f043a))))) (q (q (q (ReplayFast.packedGroup 6 0x29b45638ac4959714ec76e800129ba124410f84850442283c0128041064645f47b14ac58922122c1b78ac4958f14ec1488001043e086c110821d02622b1c01280a50c2a281450594d3145d2b1e0008291026214ec76e94dd09221214020803f06463d8c78582f50436531c5c94ac58522000437586e5295e4c542fe4a6d9f9e3eb4248821f09161b7c37482211eee0db419c8a6d29620b1c3c98041053e3e5401284f907c63f443378f0b0c7a2bba536c21f043608846658acb004a00fc7a38863844a3c2a29dc291000252ec37584910dca122c3c3857b0f7e1e9c3d687ab06da52bc2fe4291a97614ec1488d211f81109e94292fe852352ec21386eb0dbe000413e8a590b9a14ec69080db29ba218c248821f090a08847d685a31b0a14240128041007e0c8c7b18f0b05ea1e1414848638a76218ca5d460b804a14242fa453b8a763f04000842704fa1bac10f86e50442182c0208a6c8c17537400084270a76182c37586df04fa29642e68491090a122c19194f9262a0dbc76e8fad022e2f7a536c025149714242f9460b85da182c4cec0412969182e5368edc8a771bac000842729761b943c387ad29c617ca003c5a3000d109e00094dd29761244242848b0442087429d83230c162674213836d29f2049c2848a4b29621e1ca6d94e29497087c1108d6f14962b240124a4b8dd6086c36f821d008602642e68d19199635d462c80c904b23b2a213c60b084e292ca684a4984360874524499d8c16109ca6e899d1496182ca5d94dd0002109c4ce94db0f0e538ca7c499da9a23ddc19c8fce8c171214248853b06465374a5d860b2972267455acef7066e3dda546cf51066e3b924cec6eb0dca4f7497c83e10be9182ea6e860b091612441b58427090a14ec191821b133a2b6c53982f501923d7457692f907c23d8a4ced4dd0c16122c248836b090a14ec191800129761bac36f8a590b9a2674a588d6f14db0bd47b1499d8dd61b944ce4a59843e08842838043004926769ee85f88c17124421384850a760c8c00094bb0dd6087c37286df04423b5c28485f9133a0094021860a933b122c248836b29ba3b3c76383370286284a305c5cd0c15109e2998485092214ec191842700025374a5d86eb0dbe2674a7c8a4b14b217345368a898a9a3eb2536d4b10436087428c8a6d0472364c79a4a6d81362e445e680c917811466a58851894b352c402185199ec60bd428c4a49949229b412c8a9c949752ec24284910a760c8c0008a0d8f0e536c9ee932325f1267629986eb0dca3b3c76682c1133a4be476e8575210a17ca4cec99d1daa1e44021852d0aea3b724cec54d155e3b7c305d3dd1db914ee2138221043e4ac437586df0b9a09ec0008041004a14eca5d860b133926fe5318a9504b22af24cec221043e09ec02080250a121bac37285f310c7348476e460b8442087c13d8041004a31f495887930c163eb4a6b8fa88c17086c10e85a30a9a28945448ab5166e027c52c82590ab73d1c2be8f428a77142400084850436122c10e8ed71f3a168c5448ab51e76089412c825b1e0a296458f820509e114de248848b0442087409385ef06d9109e7b98ed90002537410f821b0dbe1ba4110842705820b1c7e080831f2209ec958804104da13e40128fa31e0e3f14337863d151a089479f4427800252ec10f821b0916088410e8f3f084e09ec3c98041004a0a7c5378a9f04b2096c52592771599109e76c800129ba1244242832301060bd42138519843e08845628ac70049109e10d803f1e0e0894664438984b60e221b2c53329f109d616493ec800f153401a860b11be267400388cb019d031640a860a81874fa47b84001818a537400080c32976040e37586e529bd03467b38f9904da3c32061c6eb043e086c36f8221043a3b7475f8fc11f6e00a42a8850100b6040c06882f51ec609ec95885cd0b063eb467f8b35166e030c012804b1e1609d445f808b01120b2416981d903ba3ddc29d8f9484eb4a54453815d0a31034676e8ebf1f823edc081805b0aa200a4375821f04361b7c11080d11ec609ec95885cd0b063eb467f8dc5166e009402582931e16385c0af816701124c7428c40d180b6154401480d08207016c2a88029043e08842d18fad25623d8c068c2cf10c61e62000c0c529ba52ec248821f090a088408180011dba3afc7e082750f224ac41918f6305ea03442cc83651f92088410f850904fa00940268f0b137e156479092c10a5207743548c6a86cb1664110821f0a1209f4012804d1e164ac47b18485091e152c30092c10a523f2432e86a51fa20fcc1e38db681a33b74110821f25623d8c17a82cf0a1209f4012804d1e16009c7e489bf1e42372c45f88cb298e034213ad4dd018a00047e082751f9e203475f8edd0442087c284810304fa00940138fad0aa6168c1b28f6300963c2c29b84271e4114de110821f0a1209f401280271dba3f041b28f6300963c2c2d1855323163e5416981eb1a9d109e02b81dd0a6d09d6a6e80c500023afc7e08edd0442087c284810304fa009401386eb04361b7c13a85cd1f5a168c1b28f6300963c2c06d8141298e2e721b2c5530ab6109a13ad4bb0f96000476e8221043e1424081827d004a1ee406294dd0922121436f879125624cbc1918f6304ea0bd41b281930a12123c374882725b614a42ac8fc886cb01347858ebf1dba) (ReplayFast.packedGroup 6 0x29c0508ba90af619a42fa4dc580d6000401e853b18fa22cc2458005090a13c41008d1d0f7d36d610d821d1a9f2aa453582691579347637286df0af6027c3a18a6c91673d1c45993eb1e5122ce0028f2f058e0b0c4594a7b9e2a0b1c1618f1713b63c4a53acf6305863dda459cf2513b63cb2148ca1d1e8d040e2e09346800b00140ff820b0dca1ba408182910f0e15a49d989ec820700141058fc902061f0a334c129025e0002081c57b0205156e2bd87c2852329ec002c6eb0dca0014459855b000a087c10e8001007a029c63e899d0cd215f478f81cf039a106c14846698cd230e24cec3211339156e2ad80050dd61b94459c06900de01ac7908d210bf9156e53a80050dd61b9437488b31a3a353c790841b1b6a1a649e28dc50af2156c37586e51b9704bc2fa4dc5843a02a411c813b15133f045448fb69b6b00144598f2129d63f226a7c21f043a07347904d1d843e08740e78f2095df514c37586e5262a4b041ab85630bf122ce10f821d0f0e14e445981cf0f8615f478f4a75800a087c10e8f0f00d6073c0e6841b11663d1a4edc04119fd22ce3e182918dca1ba42b4857d0d31001600282910f9622cc006803d00021b9436f8a75027602a49b689da94eb003401e80010dd61b9453a89db015204bc2fc48b3800a003401e800105221f2c0218aef0dd61b7c2e68ecb1e6a3cfc53a85a31e921b94245888b10123a2c4488e8e8523001414886eb00861b7c01e800d000222cc57785cd1b252bbe09d80a90af23d0a459c00d007a000437286df116629d409d936d015122ce006803d000200fc02186eb0dbe08744ed80a9047204ec09785cd15de22cc6da8d1d1a9e3c1a6dac7870fd52bbe37586df0b9a087411c8aef03b6353c3e18d1c9a9f076c10d821d1db2353c7794d1d843a3bdc11f8c550c02314258fc78722c52bbe7808f070a9a3c149f98f0a93b7003401e8001007e1bac372809b0b6e22cc2b385790ab72c7c2fa4291800a00fc37286df052202a49b6855b0b6e076c459857d1e15156e2ad80a893b34bd45b948b383b63c222dbc21d04364d02148c005001a00f400086e50dbe04ec04d83970e8e1f0c23692e50d863f22002c8b3000a276414880a713b6028463e8d1d1b6a14ec3de8221043e029c36f8aef004a1b946c285670b6d2bbe3758aee8a77087c110853a8b6f1d0c2db8f469b6b1bac37283971b264be42ae85f49b27121436f87eb0f1e21da68ec21f04421dbc3b88024852301bc00289d911663612002c8b31ade347445981950dca1ba405380a1052204a46c98c390ad215f434d8f75000a0b047c24d938dd6087c372822104fa182a6b7c6eb0dca3bea68ec8b30dd61b943c98cff053a0c8477d80009167347409b813b000202540368d6f0f260a7c1f188b29adf1f0c61cd4b11f0d22ce68e813702760004037806d012a04c40c486df0dd21e4c27c866f187222cc0ca821b0dca1ba410e86bf0d4649ec7a381db1dba3bdc6a7c22529d930e6245849106d6086c7ba8f091f0a3bd476d8f43066e08940ed8c389a3b02a42bc857b1f9133fe18b94729993121443c46658f2e1992207c783078e103a4f8c7a313e1270e164833703ca0fe44e19329055531ae3ca815a98b349341464c1b8a9e4ce25f0c21b044203bc30980f697bf04dc8644bc1843e088413e807b00492e4e8c985f8966b1e1401d931f05192c7e37586e504420874093835b0be52bbe2849336959b0d5c03991931599228e162808a8eab09dc84489cd055a0aac0808755033e228a576c71d04952b6e2a894d0959b1bac3728acb0be52b1e6c88ccf04b63492536c21b043a2b1c10d821d14d92a965dd825917412a46448889f181d29ee1058fc8949b3ddc1a18fce947f087c110821d0472026c04f80250b6f086c10e85b714f628fc1358a908b6f16dc5268259154916de13285b6959701ec98a4ac7958e2e3c1318ba0958f09a412d8bba958b3ddc1648f8694eb1b9436f874694e31bac37285f890270b4c7b64339800200347588a711d4a01cc75f848509222b141948ec11d460be419c85e51d463b0417c86eb0dbe3aec2e888130b4a373219cceaf1d6212442458ec306da0ce453a4ac59d7e00045388ea500ea01cc03887871d5e3ac4248848b1a423b0c1b683390a722b1249dc33912760d7a562cea91d5e3ae4372848b091e1ba4762842f0d4619cc2018de282d74cb40b54a75a1fa52cc6b74a71800229d475c80791d523ac403d8eaf066e122c07d849106d629c22cec59d12c529d675e8c6d0a6603ec6c24a7181f6087409e8eab047e2eaa50ec21b043a2814505825b1439109e01d8785084e3192536ca5f181514ee3b087630049146602f8d1c83131e44021856f29cd0006000851914b2062228cc53b1dba5374248848504f6004c13e83230a31062629d8edd05220004a6e94bb0922087c242821b044229b42f28ef7158a3d1c0c48a7506463d8c56382f51e1629c401f802494eb124410f821b091608843c98041053e31f40128a9906fa0e1c53a8a7f06d642fc9eb4ac7a9623d8c3d982cd0ea23e54334d2c91e4106261128f0b007e087c10d86df0dd22b1c053818b031215e441d8668958f081c7e44ac58a763b74000829115963d1c10f821b0442087430b86191f92273c785822514de32dc667802504c2026461b4a6d8a763b7400094dd2976)) (q (ReplayFast.packedGroup 6 0x3dcc19b8ef28137122c0008075092201ec1b5807f130d0016a5d809b000a041456281e302b6000403d8005020a078c0ad8001158a01cc04e41e39f0e0b3c7b1409d820a1bac372809d0bf904160028356813b1f2c002848f0dd22b143d9809d2592078c1678fb71dee3c847b1850100b61e4c0ad80011dba00740068029015e4cbc14f829d07c60f941768f0b104e07740a5834f065e041446a93931196229c4c088c119aa1d5c60d80890b323eb42a592ae83c700147c3409d99a63e1a048d05f1ed5001636f809d000a056c19c80910f5a078c3c38001001a0a7c1f2848510ed078e0f188131ed5078e16482cb1ef9056e0238c38813b00149f594b31ed63d541628eb0813752ec040809b013a4fac0ad8f75058a3d820adc787062e33fc0ad804701221d943f592f90c1e1f0a0d6c04b19fd056e0278cfe813b00140408ebc813752ec7e48081800a1bac36f808102b6026c3c98cff062e011c02785cd04aa027456681ac813b027475f41ad8dd6020404d8cff001a1b945c9409b810200140ad81ad159a1bac372809b03c63e5204dc081000a056c0d68acd0dd61b9404d81e3887615942fa41ad8abe3ab475782c31d65056e04080050dd61b943df815b0f0e06b20adc6eb0dca056c5668b930dca1bac978815a835b235ca6f415b91663afa099c0e10b9902060ad86170ac6078c0ad81330272218c3c98cff062e012c9d18f47043a08e404280810442087c95884910436122c36f86e91f5a3b747858ef70f36153c1128fb70b6e3e5414d81ad0cde3f4452683710c7a337a431c56303c6056c09980050dd61b9410e93a3013622cc7a38f95232608e40408085035a17f22b1c1e3001a33fca748563274608744598f4700f614ec11c45638c2e056a04ec09d1f29056e0ad93a31e8d157e2af82d105963d422afcf6d058a3d620adc00502b615dc2b189db0abe00340398077020633fc04d8f950436087477b8f211dba078411f8b75171e0824431455f93b6157c0ad49db8ac6056c2bb88b3062e0e8c3df8a7a91673ddc1628f628f7f0c5c3c984850dbe0a6c43b456382b615dc1ab455f8abe1bac3728bab232617f20adc56302b62c7c1abc0051d7d056e2b18b1f0b6e056c1ab45b78916123c21882cb1eee1ee4a11807b121e52f42a44357843a08e40428081163e12442458f951f5a06b47bb82c51ec60c5c1ce879b0bc20dc20d6d18b15961ee4a11807b1e420cbc1ab854907ee3bdc338823f0359158e10e823903c6056c9d1853b9f6e153c7d6415b890a1b7c2de879102b621da0f1c00518d902761658f7681373afc1688f62800b1bac372821d1166078c04d8239013a09f4036945314b210ec00287b9151204ec5d585fc865b08fc790400583c6001404e806d013610ec7e494530dd61b9419693d70bfa01b4245848f17522bba21dc7ad27dd027604d843b03c6276c3e18a74813710ec0f189db013629d42be8f7505863d8204dc43b11661b9436f853b0a12159c2b18bc10e8600fc04d809d0b6e07a4784453b83c6514c036854b116614ec3df8d1d0dca1b7c09d8a3e8f7f00140f1945300da1efc68ed41b1757088410e8357024d14eea2986eb0dca15e42f9443b83c6001421d853b1f292ea634694bc94f7122c24284f48f7f01b42429487013631f415d453ba8a61bac37287870f5a323c3df857b0bf110ee0f188b3000a12142458f9508763bac03486690a7613d41d1453b80d219a410e8221024e0c7493c8ed300d219a453d803f1dfe089410d853b1e32076c5b9809d0f8529ee0528d1d014114ee03486690a76089477f803f141b07e4050453b80d219a410d821d171e2e6412f8b7304023e4a21dc00503c63e547b688b30922087c10d848b044203ec29d806b141a29ec18e8ed308760dc47cc8343142a2e545098225004a00fc77f443b8f0e4bcc2bd843a94f71244245839d1a420dc2506c13b01f61bac37285f908771e1c37586e508764bca29dc00503c63e543c388b30dca1b7c29d813b14f64bcc506854b012a15f41cb8a3f8e8628fa53dc0fb14e1283609a813b141914ee45980051e3208fc247848b084a03ec0028f950f0e3db437584910dca122c10e8baf054a2eac1b892f30af610ee2b485f483c722cc0028491091608745d4853b00d201b41b581e3012610ec78c8f7d1dd63db411f8337175510ee29d81e301260014247848b175201b42128069116612142788a7b1b6a087411f8bb108762eba0f1c53b00de01a437586e503c617f26dacee7058e3ba20f1cdb51166122c002848509e214ec6e690851b6a22cc2458005090a13c429d821d04363734054861900da01a45d48ef71f2a29ec11f81e318aa30d41348c4c9b9b025430a8a6c9b6b35bc29d4c398f260c8414e453b9166122c002848509e21b9436f8001007a14ec05380a10a9604dc3a38a3f843628fc4cecdc51b6914ee000803d0a7631f44ce88b30916001424284f1043e08846e6802504fa30e43df8d1d8afa34726e6c0011166122c002848509e21bac3728509143a19a409b85f49b8b371412d82631529371653f825d16512ea6459848b000a1214278821f044201ac000803d133a2ea461c827d254a00946e6850900d6087c37286e9043a073c05394f30d321aac6e28db49b9b08047e44dc584c2097c5944ba980d6000401e86eb043e1b9410e8dc5039a) (q (ReplayFast.packedGroup 6 0x4c1c78f85010e15c47bf802f12f34f8c7c548d5824617d23cdc0870f3615dc7c2479ba9761d3e00983571f020e3c739456d8ada53ba1c7c54b0a9e1544a7843579f0a0d5c2a5838f00ea3ba4284801317823dac02c8087000a52ec8428f89020a0d0c48a93930e9e5014768474f8f5623147bf855329b10e3e28480131782021c3d594bb043e08840128027071e3e122b1c5990ac50e3e7b5848b091e1d3c81d85651f1610bc78b84031615009e3c389788027021ca5d800d000201240098f7f004e153c2a98f811f063e143d59190804f004c0138f8106af021c10e8f2d047215947c24027801a004ca5d8087000a016c9f58f6b004e1e9c1ab835d865e218a013cf6b0a663e241c789df1dd1004e00680870922122c00987ad004e0d741b782ba8b6f1efc0f593a112190d76006800106ba009ca5d8087002616dc3cd88d50dd61b9410e85f3090a122c7a182390c2a13dc53648d58dd61b9409685f28f3752ec043835d0026009c37586e50f3617ca465c26904c630d2459c25d18751e6e3d691908b6f1eb400680010092245c8c885b6804f52ec69080868027004c1ae800d0002011c02480272976021c00284910436122c7b78f511ee2016c2a7879b0f4e0d5c1b5811701162cd445f82ed252a234c07a479b801a00040248f6f1ee2153c01380b3975a3de2009c35d001a00040248087000a52ec15180590026245c059879b071e52e445988bd139a0d7c15687a51f7122ce013808a908f1b94245888a8f371f2c3d395070ffe0d5a059c00d000201241ae8013122e52ec043878700fe0014423858125e5004e02c82a306ba009ca5d8087000a1e6c42387a706ae0cbc00988631f7a1e8c05948638f4a509a009d4bb000a0d7404382a30f36211c3d380130f0e00543e58777001a00040228049004e207402c808b04ea22fc7ce8f05295a3eea423c02700b2022c45e89cd25fa0d7c99d8fb88f37003400080490dd61b942db91910f4e0e3c2fe45b78b6e153c2a98fb28b6f3e742a88fa2871f1244245836d0002088410e94f9025a049a1aec00d0002021ca5d87ab06ba09549f887ab00923ea4024838f00b2011c01380052976022c45f88bd252a27341af85b725fe3d847e58599166a0bb49ee45b7808e0014a5d874d0f0a0ab47b3832f06af004c00a84850dbe1f2c1ab880086bb52ec043800d0002011c0cb835d27e6012400285b70f363ea47b08f9310271e1448347bf8f0a45da3dcc7b916fa05845cb47b982ce058c5b9479b8dd21b7c00680010092011433580052976124410d848b1a42508c565836f15562f3c5c8816102ce2ddc22e8bc48b6f021c0068001297601149f98f0886bb065c043821d1eea159411c8f2884ab1eac3c39352832f3f6c043409b8f562eca043c197013652ec2a5884d1f0e0014248821b091608747d6802f0a9e154c7db8fc10a12021c5e081031eee04b41b58ab51e8e177c6658d191f9e096477e40879f92154c7e0854f1f6e00bc2a5849109160034022879b1e163f3c2f08ef706de015412a80871dfa22f47bb94090f724b0494d890f0ce20fdc8c28f2084ab07640ee94eb1e41065e00285b71eee065c7db835d0f4a09521aec5b71eee016404d8f8729760d740ad8f62832f16dc7bb805901363e1c0cb8fad005e0014a5d821b04421efc006807506ba3bdc0458f63117e22f41909295139a03dc82e859928911efe284809b043e08843df8f6304f6011c01247bf813616dc7bb8f87000a01640cb8fad005e022c45e89cd06be3f3c2ef88bf252a01fc10d8b350b3e0bb42cc93d501e916de04d8f87032e3eb4002821d0b6e14245e08045008e3c2c7b18785120e1efc7ca80571e42530c1018fc88f7f026c7c381971f5a16dc2848bc1008e3d8c3c280451e1600bc00294bb01162cd445f82ed252a4aac97f851d0c120a3c2cc86391fa20ee454245b7832e01fca5d821b044208747db85b71ec60c8402380f70b82160c0d045b780b6065c7d6835d008a3c2c3c2805b005e0014a5d821d0116241c45f88bd1f2a4a5495592fd0a3a182414786391fa23f241dc878f107a20747e989bd1e42080ca61435d832e3eb43c2802f000a086c110808b166a22fc176929506ba03da0cbc0052976087c10d82210a0e1e4402485c7109a14c407b934705da0c847b1802d0b6e3ddc13e8bc1004a3edc029807300ee022c77b8f21117e22f495592fd051a0c6c4de87831f9e3f4c7bd81968b6f00b403f8059011622fc45e92ab139a0a341af874d0f063f3c4e58fd11dee197409685ef0b0d158e17680f68abf3e0413e80732632087c1108027005e00942838f7e85370c8407b4255804e4c6204dc0052976000404d825500e6157c14d800100a63e1c76e8f771f9e00a4961455f84aa1794000825500e6026c2af8f871f6e3b747bb802904e9157e56d8fc084ab026c12a8fb686e3121436f835783260ce6372848b111109560008053001a0014a5d8f871dba3bdc0148255011622f44e683391e4201dc7bb87a513950ce6a5d8f871dee3b74000800d04aa211c7e787cb00a60014014808b117a4bf404d801b003a01fc24286df032a26f403e8fd30f66064a0cbc1971fa10a6e000800d1f6e095612a85511f8109562a78fc929d23eb20f1cee506363d9a082c79f06be0ab41a18ee881373e1c000807500f6001455a809a813b) (ReplayFast.packedGroup 6 0x2c49aa8537065e034404e80f08163025c00081052976040c04d854b268e171c05882210922087c245836b01662a345098a15004902ce002809b0a9652ec082809700024d1c2cc85c70442086c07782ed016602742b48fac812f026c01380050dca1ba4037806d012e01a4035869b091612441b5821d17862ddc5d38bd10336031607b8f16813703147c3800501360004245806d092201a41b58bc3018a2ad207bcf15066e3b82062c09b000252ec015d08500de00aa059c221043603bc17693470b3252ec08180050162027407b409b820a026c052409d8f0a02ca04dc105297601546b740918f0a00ec0484027804e026c082806f0ace029404d802700de159c28481050442087c01280012976015463e85490d1a1bac37281290bf242147a38ef7065a001410e8a9c8137009c009809b0aca3afa04dc0270026026c75f4027804e004c00294bb1f0e3afc7db8105013a01547a380011dba01b4034806b1eee3bdc79087a5015e08fc4f7409d804e004c75f809d29761bac372930f043a00044268a890341027601380050dd61b942a5809d0af23e1c7db812d032e3ddc2fa86eb0dca19a406285f2832f04b4110821d00ce50dc77b866906ba049a096c06d00d23ddca1b8ef6820b003401e80008207086c110832101dd03de7ce8f6f286e3bb2078cf9d01863dba068c6eb0dca1b7c3748d231ea2030e0338862816700ec4c340b19eaa3dfc01d838e813b009c0098ebe812318241e390f8810f02747c1402780261f0c2be85711d6215dc0028087004e1e9ca724087a7d652ea02ac1370205014e01d8785051900ae37586e500d217f2013ceb91d763b0c75b8eaf0a9a2aba00dc7ad004d004ea5d80870036152c84294bb0026006c015808700a6245c2b694ce80a700aca7c93a3010d00ae0cb801ba976021c3c3801b00561eac9a9402ba976021c009801b016215b40158357000a3e7402a800100a6022c45e89cd012201cc7b8835f0bca3ee2048c02b2976021c009801b0ada3e7402a80b1000a0004029808b117a27343c38d211f7204140614055800a52ec10d82210b82040c09680f71de20c8402a80f11eb9006e37586e5012217cc048802b2976021c00d80b302b63d743d6827d06ae004c3c380050f96078c7ce850701a21dda0f1c27d00fe087c242848b04420874287878501e2014c02b80251e3a4f8479d84f11f1e08e427181ed120e160452881fd1e0902ce00d94bb02b602440158f7100b2006c00994bb000a3d740788f9d01662132078c02d011622fc94a821b04422cd42b1859e8167021c2b88fb48123006c1ab8013010e0014a5d821d0a122f0446280f103c60a6c0488f35047215947d440918a122f04110821f004a09ec048802f011622f44e6835f0bde02ca048c0911edd0a6e02c805710d1078e28480131782078c02c80551dcd078e245850900262f04248836b06ae088410f80f1004a4d8400d8087297623140f18eed1ede3e8c19b881515ed078e13d808729762314284801317820d5c002802f011622fc45e9295139a02440f185990b3e4bfc546864e83c7001400985091782021ca5d88c504f60244017808b117a27343d583570f0e086c11080f705da1eec59a853d151a0ab415587a307ee217c7b44091843608847a880910ac62cd2078c08729761eac3c3853f0f7502ce10d82211ece3ebc0168b3501160bb445f80f7252a234a048cf511ede00b4a64859e80370244002835700560004029801b003a52ec0438ed70052022c45e89cd1b0a01cc7b8835f1f721f2c3d380b30abd0246000808700ea52ec6908a708057021c0488029005603c47ee8ec910323b6a078d4bb010e0244016802f01e23d6c42685711ec103c60ad94ba816300b4017821b044215b47ee8f5b0b820a6a048c05b0026021c00294bb0436088404880b101e215b42e08103025a03dc1768321011622f497e81e3166a3bb418d8fae81e302c41b240c5844208741b38073024d02c600980912976021c3d380f108b2016c002808b1182267c45f92ab252a14cc06883570f0e1bac10d86e5044209d498c874d0f420dc42fa8b9b016203dc2cc85c725fe03147d140b1a9761f2c00284850436122c1768321051a3d447b48f25265e02c420c84f313390dc600294bb043a0dc222cc05b000a022c45f92ab29761f2c29986eb0dca08744008117263217d43a6837197c2185c176832104720a3479240f18436088407887e901dd03463d387cb0ee61dd49b080b3210a157c30b810281671f2c1b84091a976021c690805b000a022c4618959117a4bf44e688bf000214041ab80132976021c3c386eb09221b9424586df0dd202cc1b780910f5a01dc98c874d0eae1e7476f8ef91e461e6405781e3114e0a7c0a582b9077203441fb81e508b102ce00080730165024629980912972242a059c2750165157e37586e511aa20021abd4bb06ae1d3a1c7c0052976086c11080f101de166417683211eaa1e144c34357a976004c1ab8f81071e021c0028f850ae23dfc017855f0f5225e22afc79b06ae1bac37289810abe17cc00d801d2976121436f86c8930f4bfc942828c8abf021c7c289810ae23dfc017879b2976004c1ab8f81071e016c00286eb0dca4d8404588bd139a4bf44fa8f6b0bea004c002835729763e041c780871a423e243ce855e930300141ab8f812976)))) (q (q (ReplayFast.packedGroup 6 0x5272771c1611cc506d60da915e9dc33b6c7364a8d951a3b446c84edf8df2126c76ec16104551ff63fe93d706d539560dd8e549db7223c7374ed986ae03e439887af17513ade2558981064a1b7c1f2887a87a312ac1e88eb69daf11146c44ed5802a008c0c54ed3929a1012768c44308ae322a767c72d111622243fa88509d9b1fe464d4ecb895620e43f388749d9339344478e4a9d8f121c27a4ec59b5a223c6d54ec385a60b248d74ec1907e221275ec12122bd3aee39490a69d730eb42124eb7861e124a759c25300e24922758c0a11d5a00fc1194eafa20641541a1911c9d5b00f40504ea98242093a752c6d90dba17f2751c58f0bf939ce4f387bd1c8f1ea44464e17854a110c8d04df78a7a378e39385f2947f1c9c51f4dcd854a392a039c7b700e60aea6dac7bd13ce1ea44434d8580d2029400781269ae718dc3764d6f9ade0b4416590ec9adf3f941618fe29a6b44241658fe89a4725344744a5985ca29625e0c72f04a62f049244d1d8fda222a68cc03d064533fea208cdd110d339600881d299bf01b40a44cd380da4f5a525c4db1495332e6fb82a51c79320e0ca825292b31c244ac4c3ba88230ea63ec71d25b931b61a7944125360adc6e38aad80ee2ab2630d4330d3530ee94d8dc70bed30e642b888c986b06541244c1b890e0ebc5f0c12124912f462578196978b14cc33f4a4b8ff61fdc5254bc1835e048251fca3f0d351f562ca87f50fa92ece29e858087ff0ffc368824a975b0c0c3eb87db25a23a325d5c83f24e92ea69338192972f20fc8bc4b93913a3a825bec89d1a252c7e8c491209633080c1294b0b8a7a17da2a0c1bd0a821a7a2d6c5110b592bde1408a4c95df0b9424943ff8432491449883ff0f8d2bae0da942a95b701a4052412182424d92091d29d1bd50476091811c823f087c1d7925c8233047c08c4acd8d1e1af2075c18301d52b2658c8ac5925623ba23dc47b06892ad603b82ba95571cc49284aa18e5a222a54ec17303060092546c455087e322a290c7050a412a260ce81f094f732ac0d38c5494eb123424183ec823304640124a739916391c0cd8d3e87630ec44134a7187da0fbc025829c94db2d845b2877694b316543ea4a4d875e0092525c4ab24ba49bc1d8877687ff0d141ff824490a321544284a4982e6009251fc6e70be516462c8859305d5033693780cd0925285602390fc94274d2491e804526a1283e1d8849293eb1d7c3ad885e91a7234c1f949df892649bc172877693b7142c5254981895626024e5d24709d5270e0248530937b007c0e949b980da0ada4cec2e10956004c93083228a4314842e5498781760baa4c0c32512f30f4424949718e6213744464959830e08ea48dc7fb0eed245e1e8832a90a321443bb44758e1211d2488c60f25c1242e3fb863a920f13542494669895a19a246fc1a70e36092246ac7ed068d234e246832a918b12b491e48c38e4e17e2005c06300151e661678798914f153446f45b58ac616d22b6c70b0ad921be02c89c280c301846414869801e4dba182c795060910362c7840c90c7133c70747838e26498a015c7830055206e26b8ce48f47099ca5242478e36091a3d0c4b3270d1e7624f92428f3700cc488475782a641b23a7c05f20b91d3643789b8875721bc40d427984f20eaa2c6c5030b191d0e250855e871f1c841c742a18dfe0a822cfc03b0b3d1bae033890a8dd312a470c460980721822364c4b121d119a638492368c9f1c04a26460b899e50a21edc21b12e108de253823681ef1e4c07b40c587b60312058c79501610af625482bc8bf715d481345c380f64b022dac73101f20d5c92887af10bd15b62de85b5264a21e22b1c4cf0bd9157e37d94aa8a7f1bec93594aa8a6f1c9428ec6b30e8912469a494a301e511d691e9349016a05d20c0c4af030220ec1f741d58e460752182c5290e1a0c1222cc7b50d221522206d37b0b99102e258944a878f038ca3f438f8dfe3d921b8d2d504910cb611c84dd065905ae057803102d50d9e38d819b04910d96397835d822a49221abc73109ba2222196d24904710ab61b6836f016a4ec2150c58f0c22174214dc7230dfe09ee3088746820b04142fc41e3809a194ca1f41a18e1a4d220cbc7e925a104b60609280820b4d5403a85f28207137469a40f7808e0c8415040f18b72170c37640d1881a11d420540c5829e48e2059d295255640f2058c04d123502764f687270ad21e2c35090270e0a18b42fd409b80761e1428e40978e0a163c467409580d605340fc81d2810f1a2c42e405584b209845d0402b878e0a3a013c79129f9004e00980271d7a025c01580690cd100ae01394bb012a152c02a802b1f9101562a58105043e1b9436f8221000201544268743013614245e08025010e122c248836b1f0a3bd47ba833715e2181c57b4087891612441b5821b043a021c79f8af115420974539409b9f6a3ea42a68fbe812b025c0828027000a52ec375821f0dca088404a800100aa026c305821d04723cb4771848b04fa529c57583371e51026e08286eb043e1b94110809f0c16122c13e94a7159229247948ee3066e3cb204ac4910dca122c374821d00de0254036806b01260dac34d8d7318c2031204bc105000a087c1108097013609f4507802481370414110821b012e000407782ed29764d1c2e385990206026c2a58005043a) (q (ReplayFast.packedGroup 6 0x10d41d381ef22ee24fc3e38cb111ee253c47488df04924f6c7ce8e9b032a20fc7d48e94874b38aca238e7909520e92202cd2504b2318a1d2c3a527110f2638392db10ed0e96a2390c7072a0e5c1b9835d074a380c6d68d151ad6376465982db093e0964142815f095229240648e8d0e164b4443b87d710520bfca2a948a874b223c8638395072e132c1ae8d131ad248346588e011bae132412c815f05b63ec41d284a9233a41dc792818d09261c1c73b8877016e1f3c4f18667293507be1d3825902be0f2420282c503dd0f261d3849f04b2057c63e8f9307911016264825903321012987c9e70f4e4d6a982c1f111c2238c4a688eb081211bc76e508d9062423297cc15f25eb066c979cf1f06cd4bc62538fa286130c248b952e199664b566b582591a293be612c8ef886bb1cbc267835c880b3d5463e433da48a25343e38245067a1012863cc31111e30ba830d37720c208ca7d1c21b25a939e67d18d7f089e318a53dce791c9529ce53d8a729fbb3f7486352d58e1e2ea273ccd691c5239e474d52c989a2527a2dbc02f0b6d3d860a9849294f73d8453d442d803e0ecc2164dcd9c0237346d54f3f89ba086c25a8f3e9f9703a40bb8232883f106c2334153883e054a7ddcfcb1f753cfe9378f3e86130d5c253935909ba1cc4129841b272e03e410d8153092602ec18493fd04654b0e1a4933d01a145ae8b5829f0f2621d2960d26726094ac60b08e20a5471cb42ef92d69e6b08749378f34a50b13442548db50f121e1c43a415382a620941db4f9589823e527a8c4c310963d449a593daa3af127c37c91d6a4f30adc4dc8077041949de10b82191985320e3978c82a4eb0e9c21a871d098e212c0d393db28860932930c7a122e5490e2679086a47308ec4648322a46f130c7a84ac59a162b146224d0b82be342a906cdab050a375a82dd05b09e946768ce947710e907be261871d033207bc1245193850a43ba79dc8291e754646816937721e1462e24b83cc85e30bc41e4407d8a8a01f2198c331080906d609081b5004946163da9304a307058c932517d89821324726517785b612744565173894e4d3a8b1c6d125b944762ca87eaa1f310dc1e650e9801e007c0c750c994a6528c0c743db8e5e086c937870d07b6163c9348be0a18f208448d50c38966124a846c49f1fa23e72844c4d70e5a40fc3fa888ca10b1f8c3f388509db3137410e926f1db221e2836ccb120bf057c0f8505d886e102276cc7e31db13f3e2688fce9f63057c24f82171f320f243658fb09f33127c0af8f990f3940fe396877710a21fe4446503da07a41ea7dcd03f1f72384281fc449087238c281ed38d26e1409e1d383ca9fcb1b64a054fe389863d44425819d26993f763b98023076d3f6e24793449f6720847d941978966065a7a8c7191ea1342e0b18d0a9fa3059c7c74fcf894a13da7e6c19b03e13f2e224844f19293f1e44e8d689f8b03e41ad93969f87207442d4c39911e36b2417c4d7187120b6416882f0eb13efe0b3883107993ef64478e029f77384422a8c849f7310fc7044fb7889213aa562c15f02ce329a2afd471158a157a7dac81d1922216a7d9c70710793ec64a2895e9c5738a44478e2a9e033c046f284c31c0529262508ea1149232ca7d7c7d70fb64b4470e4bad895213d2524c15f044e23bc4958bac86c3292447640bb86c202ea7d6c3b3092511de3c6829e869b11347154349869a11dc1a44f23898a3c8a7d4c727275d3e8e226845719093e7624f86f902ce08aa46fc4c111bd3e66476894507913e560d3871b0812510c1244f93928a23e27c8c01705d53e3e94183cc9f1b011c8b54f8b895e3b9427a4f898d0a44627c3c84510923a727c2c4cd23053e0e24c82fe92371fdc48d4ce59eee33940794f81838a040a7bfc49906053df63e685fc94e312bc538887a9ef701341f54f79a5c61e5a7bbc017001a03ca09fc4cd0db21b7c09f92d681df008400a80ee9eeb1c7426482489ee712bc41d870710f52bb62648aec9ee34e5c26c84f706b603e27b7c1f90f2e01041f54f6d8fb644a27b5c4d31ed3128c7b3c45b09e93a8e2fc8ea30c1e45627b2c4b909d53d8e28785b098c314f43938c609ec306740cc8d629ebb1db43b2885e9eb7239447c47b78f6e217a1b6c27f04fa0db27acc595119d3d56a2184048f2f0fac3cb829c9ea3212c4404f49838a070401247fd8ffa0dba05dc0bb218d3cfe387821b28de3b643e580f89e771f5c43a4f358e164b443f08ed881d71c3425680ea9e5f21249064f298c6a1bb25f0c72f24ce2f82791d245126209141a281950546109246ac2a311a93c863c983ec9e3f23e4524c8e503e121a633484ad04361c3481f83db10d22924462479787d61e5c1f74c1b8e5e306a483c3ad120d3c764478d6a9e33223c6ec4f179966223c6584f1591ca07c4789c15914a53c3696f8e9a94e30fb43c98a7083df23e447281ee9e172b141814a5789a2295a784c4cf1be13b865c98ee09e0f16842cf434b898e1fbc1a54f058e0a172a780c4bf098e393277ec72f24a1347626292451262092c1a587111a393bee6b5888f1ad13be64478d129def3b34a3e4ef5958a0bf2779c4c5098e35aa69acd35224d2e4e4498b929de31cc49334e478f4e391a776c8491dd71894774c71b06e13b363fa8ecc9dcf430c0fb4edd8df23b72772ca5307ce) (ReplayFast.packedGroup 6 0x22cc4658c4d04ce32ea465c26b119522ce13088b296bf1e4429449c38f22270a57fc04101492bc60bf824892f3010456d43dd87ba25e2562c3ad217529ee62e843f18bd297e52f8a7b05860b447f94a7ba35e0b147fd4a5fa2da45741658ff0949b463480982c5237129269da8b9904ce2e024dec4ab00920134469493f833642c2499d1a51ff20b2c8e249238a921d9c31b491f94be09a41318b8e91f71e442c148b1a48a4b72416d26f149a124a40bc33b066e44320d0c0e503411d660bf824a8c5712fc9ed46298c5209841358bb08c532dd41318b808b371b9c2fe445188a210f45e3455f887e2dfa23ec7130ce9104e2228bf8874b005c4de43718ee61da442f433d8e121b22192d3e511bd0bfe08a8c0283230064006819085bf131410c833c849b1c6c0d3824c85531dcc3b0883c854f137479a42898e0e1cb427d887310f24b6c23f87f9111507d626a8364833f04549cb40b781921f6c2af400f816e4a7439684d125ae22243fa87f9033e003c7148aff04f236dc0fa92f119cd09e6268832483eb0d7469b929d1bba13146bf8aff16061cb496b87f90fea1fb42688889094207d470482a5034a24cc49384a91f5e064ca38870b019238720fac4d1111220fc96b87ed07ee4b7c71282ff0e360b6c2508219098a35fc6428e7904b2066c1b3837111f623e447e86d50c5618a449b88e5251e11f413c81a503ea19f44bf82a70552021499c400f816e1cb496b87f50ff21344444800f0436129c9378fa2801f02dc94e84d10e5a4b5c3fa87f9033e0c9425480b7253a1cb4268888925ae1fd43fc82df001e0a2467f84f706e60e946708af515e237946d98285233a4a140c983c922ba1c2c6fd8ccb02ce03243ed9478874b02dc268929d0e5a4b5c3fa87f9033e13dc1b9800f11121fb41ae8289089a49dc67f883f000a46749378ba90e161c1c20984c5074a36ec66b8dcf074e127c0b3883127b64e941e643a5850a127416d83a5093a33bc71e8e4123e6059c5244413a4ee330c6958d3f080b127c14282db097e0e961528f5324bd0a265698acf199e36246b8849f074e10e4254819307921c2c6d08d9d02ce20c47c791f2801f02dc94e872d25ae1fd43fc819f09a22224144821b094e4a6469d84f5072e104c216849305620bac1199349001e503a1a6c15f03361314979428989520a221a4d047044a426219ad0f12036449a144c0b7253a1cb496b87f50ff2067c1ae84d111120cd496f8d3b000a4a149378ba90e0e06345628288866b4b7c6928ccf1aee369426282ff1a4a39e420292f918c50b7e05b872d25ae1fd43fc84d111122d8416f92f11a250b7e05b929d1c021cb496b87f50ff2067c1ae8d69098a36ac2688889107e1fb416f8e4b1b9a10d41d393db12a624dc0d28dd7064b129470741a586ea069216fc0b7253a380439692d70fea1fe40cf835d1ad213146d592df089a0b7c17fc45f0dd10b7e74d8cb104b2066c1b38f5b20d9067e268888914564bc45e98c2f17d20df45f984d1111220fc96b87ed1742067c67f8bfd086a0e9c25f82a527b6253c4a988eb126e0d1c1a482d905b603ec5f184a505be2eec17f823f000a4a142498153219d0bfe5178a2b1f3a0f2461142df843a3d8412b419f9742085c5e98a2f14562fcc2688889107e4b7c614844d033e129416f845f24a22eec38d9085032e064c94283c910ea307437791e91f2e308c41489c10c4a21ac8ec88b50b36259216fcbf3174228bc5158b8902be4a141e4818d05131af4850419f985e2f4c5f4837d17e60e745f18285095246749429166816f38ac0cf84a7016e3a84618835d156235ac74692310432380c26282df051236b47018e4d054a0e9c1be8dd920c20a1424e82db0fb652147ab8f532502508ca208dc7027217da16fcdad1d42129c61892311c060df45588e8d099613dc1a683971bb20a1424e82db0fb60bfca4e8a53125220a40ac93e685bb52749ce946e816f223c05b4287886213d205bc86d033e129c617835d1ad248c410c84c91c0202dc72583a7050e0a26071839704664a6424483230652012c6fa42879b5648346eb849d06ea0b6ca4281ef8fae51ba05bc4a7185e48c4700821b099613dc1b98397241a375c24e82db28de4a043eb80b7182652120cfc19f1c55069616d8346833f0e94863891f033e06946d68e4d03de0a1c055940d1c060df414491a50f86185c8d1880f1012469c69091a885130d3c15c8c6d0f5a3e1c8ea428785460a9470184cd1ca507be72683a71b5a10d468a849f06ba35ac6ec8285070612a48ce92311eae43bca3a8e02834b223c0cfc91f074a431c1ae92771d42344c6d58d691c9621b424f917d0e3a10d41d381ef1962211425484f7246212246e68e01080e24fc4a7895312aa25444ab88eb115a248c47e89f905ba0b7c44087f3067e0cd453d824d0e4e06540d2819f05aa2d8c5af828305120a1c192832311621f9c3f180c10eb220b48eb881707563a5453686230d524ebc3da869a927f375c6d5832f06ea24fa48fc3a5218e0d741b98397072a3c0449f8f3b1b5a34546ec8e031c9a127c14282db086a0a9416a891d123e24c4493928d068d3cee863835d074a0dcc1cb8395111e24fa792c931129a4ee2524c8ef11da24ac4a282ff1e760f3a49fcf0124ee3a846898dab1ad237346eb8e011c9621b424f871d05b6))) (q (ReplayFast.packedGroup 6 0x1d84284801d002a1dcc1dc90130a961ad45a8883d106205a47f5913b216e2b4c14f875121fe45541629181221d404e10587690ec214242838ff196761f047e4d131226e153c7f44f979f2e1cac3988b5910862daa7cbc83f0a12143412992510d4613747c38b129f2b3f9c890854f224535be1d3843910923e526b3ca2f02b2359c00745cb8c26172a6b3c0151acd174e28585070fd2039c2e94d67894611846f880ab090e0e5c3cb4c8580822cec51785858ed21d842848507013e1ef42c24b3791262daa57bc21b0e1e499a554c3ad08b60fba523c77f155209945234a9f966e181459e4a7f96a205845314a6f87e608241f64a519ade3fc24f7c26702c23e5a4dfc89b165d1dfe3bf8a5104b229fa3bfc25f04b6290a052c7010a1614340524001803a00549a38000814b087405244f98e021d12273c2c123710f8e26792fa878f133498843898712139c27491c087134484272911482d71c0c3a240cb8efe4432052c7250dd9017662489be8083152c3b487610f82141c9038c85002a00742a580a50a0e032c809813117be01043b087691f92430402e80a7053a0a7c1e383b903b213f48dc904d20ce09dc03387a507120b1c8f381ff09f20f8c870922b214218f40b54389a0ce02bc8a28a6f13de08948a881f92141032e284921480bb005400e854b190a0294284850715ee017490a40418a961da43b0850900821f0490a4041802a00742a58c85014a141c0208af700bb404c09d91cc8083152c3b487610f82005400e8c850a96029c052850720262f7c09880410ed200742839207231a41348a29067007602bc17a8c6522ba24248dc88cd127a4f5c15d80cb189e0cbc1c48a9e8083321400a801d0a960294283901302622f7c1b980a70ed24634826914505820b348dc91e727ae0aec0ff8c4f08be0cbc0208d6700b9404e90e854d240d3fe67fc8b2f11322dc27fcc8a12025321628385091ff22bdc64250378e521bb2809c89516653fe63b087690a961eec8094f578b820c740794d299a5244aa6a7c7610ed214242838d4e93b71c844ed4df58e421bb26e2c5090a0e44c42a6913695ef152c3b48af69b370e5485f4d4f8c2e2b1e3de857e92fb185c46cc5090a161cbc46c490391da269c32048d9822a17d2465c72324cd147e31e851e8ffb098412e8c468efb1f2c3e7836e8ecb1d6c3b287ea806b016481b931d00691d4602b918e89c71c943a244279bea3fe220bc83b1ead0a662d18426806b1df401a427191962b1a137cdc51a9d04062a694011e0d01760ec9067015e45148a890e100ba040446c890304de09c411284e3214208148f3404180da419c14c80a7007e010423f8232853341348a291cd28fe026420b8d9b0532463416691e712fa07fc850875121c1105e24182e104664184102918d059a479a020c06d209a419c8a291cd008200fc8c690a104660b343a8848323ce438420b87fca3ab1c048ac51a78416029a506c06b141900d601a91a6812b0fdc33880949343012c4d04aa580aa2a945c44807900e24ea8e5c12b26a146162849184805300a404551a78b4e4bfa48fc91f1776302c12d8ba0a34722cc995916da2da097c12c8cf8a2db35241328cc2a2bb1e94160874f249a014a8acc4a910ed443617b828c95ff01b457f50c78e82108285dc4a704651f7e40287c905f61f7a84cc4bd092e0e9c27582df12d541de0b083611db941b639284cf04a53e360cc92dd086e3c7a349c58f0d2533561f28f8c922b1d3c66a88cd122905ae0a5816aa06f00a4164808a914700b44514a15862a28527f9c7a526693fc68789105058a3f9a7d8d20d1c513ebe60b8601183d30463038c109f5301b415d4f9784523e4e948873c922f12a443a44ab8956123448b4f8f8f3a4f941b34f5b8c2a4ba27abc3ad08ba4f0279dc89b17453cd626d88869e0322445d2463b8fc218ea761c7e5106e21ea6cec49f045501ce0398d9c9cf30ae415b875b2601387612f8e1c849b13041264e53894e4d62485c2e9121514de37e8536805700dc0154863894a218a6cac78927d11e8e24f87a286db1c046ca4273807609ca156c36d05591d5602e87549ca312749e94e41865e39426cdc4b11b3514fe250853e95ef1d843e04a9d895a2a7457b83f2996f04540a24c49989229ac1338a46989309741308a42986f30dc6248267196d383e3468e0e986f09741308c369acf1ccc6b34e2b88fe10a20abc16f02ad359e6e28aa904d229aa38ac7150e2e1c4c6b34e1d897a0d9a34dc7270d35166e370859a9c1f01e42a449c38b8e270a6fad1c90a9e472a6e6d1d90a9e477a4dec9bd0a550fc61f8866e9b6f1d6c2a44da5824a0e626d0c4af10f53676952903719b93626243847f07d933b600f801101e53336387887a9997128c99f4959895a256202ac73300a901463c88050920f08744834bc7953a48f2499cbc7126532ee24d822c990b481c2a7921482af18d40ab4c6d8e1e284a62ec78b0a5d2dd642490e2937b013c4de405580aa2dd41338b8e80ab015412e8b72989b21146764c4b977e09845c64c13895e326c43d4bc79d863fcc1638ffa8b971c2c2e5465983161e5a1f8d2af07e103860708024884b0eb426b8424875f1e4c6254157875e055a326c6590c992d86396897109ba456412949df8956277a465c8cb04c609a465b48cb9a3e097466648b39196) (q (ReplayFast.packedGroup 6 0x2b920c0c50d052200840b48181000a17c42e9805c8be305a40c087071cee1dbc6c993cf0bc7141c07788f48a1b1cb4000432d8a12142c6e5429185220002010c00100420a463968af6824f52743308a5281db26fc02e402181da00840008619173502863bf8a4714d5008600081690ffe03b414880210ee6129439684d11112049c00e801509ea06dc050906d133e18543a088cb0c9a2882010c72d09a2222425287610ee613d429c8021024f1ab469d93b680431cb426888890a12007400a8507004206dc050906d133e049c30a8741065a14ec4654291852228740bf4291814a05fc4cf8615155103b62f180ec82ff1c0446540ed946e03b402e8a9900021cb43ff8af90522179430b817f033e28ba0bfc00100ba1bd49cb8ac10e2e05fc02e8af90e2e131412481950a1a17c41cb89be8a1b00040b485090a1a122c44181810d7117c6563805c85232a6437a85090a1617d446c80fb158228bc3ac40ed80022e6c30c8a36800303b4148850b0a1200042fa872100ba181c14fc89116e1000600082910ed21dbc40085f1022e2bdc4be40ed8ed21dbc4008291000203b430d8117053d186e07685090a16141c9ff85cd01ce0a7a303c0010ed21dbc40082910a12142c2f187210dfe17d41ad801324cd178e44d805c86d3181c3008b4880031da43b7880100021b64390805d0ede1d847fc940d0fd639da000c7690ede200414885090a1617d41b4835b022e0004933870100ba4a1c7fc42918ed21dbc40081690ec2178c54f861b0c2a1d043089267090a1eec43c808f281a0a42326c5090a0e1e5a29dc53b1d7d060628585070a1a06a432681808c372a7c30d805c953f186402e8a9f1ff12aa63b487610f763d1a54fc7690ede495c40046b98d461ae205bc4a1016d2a5625484f281db142c283870d01da1732512c89b16910f1e1c883c692fb142c28380ef0e16173214fc50b0a0e1c2c0cb80ef0b9905a60b493cd00ba0a7c6a7861b912228f22c2ca25146d0a7e9e6805d00822cfc44a8b3c82d34f3402e897d152a05a42c28c4882d32aa454f850b0a0e0a7c30d870d02d10a7e554876f0ec20a7a2c2caa90b0a2a7a554d3cd157a0172502ca0504ba282a54ad397153e179454a4a9f92fa010411c819f144125f65548a9f0c1e25f2563c89f250e2cba4beca9f227e1da43b085090a0e17fc56385ff279a0174284850b0a0e25f439685f50e161734933812b00252a7e9e6805d00822b4c54f85ff15292b4e89f93cd00ba2aa430b8abd913628da4dfc89f137d2aa69e6805d0082226c59e4a958ed21d842848507158d28963028a248ef71bd43bd4a7f9b8a4502531c76f004213dc249839705d529562ff899e945f2b0412e8a988eb31c5c26287590e79267e3968509003a142c010930d0be525f651b8607144124067d786051821230676e81611dcd216e2a586c300811f0610e8ef08f2f5314755477b84ce1cf494887a282ff05fc39e4751898a3e3a306c441050a0e9c7cc45d391362b5a14fce37053d15de37c883124c913c67ce830da872190a0e6c08503ed062e6e68ffa82d303942e6405d80ba2a543b78761145e51bc71b8bef0fd501765b2805d113a2ca202ec00f15a64b941118023002a28bc278818b061a116c58981cd15ea0a943b4801d27ae05a402e9078839b008c00e8395099a0734089824f07c6074a0e6c769003a4f5c5898a6302d2008c55e81cd033241bc838907305921b0c83a857d1fbd0c362788a6308ae128c0b48769003a0c3458993d7211e0a94a438af4861b05a477f8507212a128c3b080150ee60eb42658aa912020fac3cb830d061e174c811909b0b4e2d12278c4a30ed200742308fd9057615dc1d684cb14aa3ae427883971edd15de00e87691fb20aec57a846109461dcc5898443054a15dc30686e910b5183622185090a1a46cc4228b6b09a21ca4278869904021a8a2bbcb130ed21dcc5ac885f109246ca02ec35d00b913c63b48761003a0054a4384f105760e5c3de829d14bd106e38680e504750a7e3f5946e82d305a453181591e262a5453f815f053e2c0a137c4a3155106de011801d08361dea0b4c159190a359c517816914a609bc2bb8b03036e080c105845d1f2e1d4430687690ec21424283854b0f824064905854f24311d463b4877310be216c332c4dd0bd906de6b38b29036e114c56941b782d205645178a53152a08943b487610a12141c0db820d013e2cec3e091df23b2411c2a6813723c506de0b48159190a359c5178a5304de1da428487730a0e08040db81b91626217c5ac884923c23ff48ee854f0c1b25f459d457782d2359c0ac8a5304de2a54594816716a20874285850d0e0e1bb43988b36871304e41c4429f8a0e143441d81818e0e19ba0b4ca2f1ace2ca4642815902d20a7c106819503022cec35786b516b22d443128577087e2c4c0db8abd097a219c7744577990a359c5948a2f02d2056414f820d0302076428485072242448c7f3803900b60224460899f224e2cec5948577224a22743064181853e1424283854b1f2a112421f8b0316260eb40df81810d710a7e3b48761013e2b4c3e08453224d05a6642820b0ed21d8428485071fe21da40b48b03003a11749eb8b1315a6321410580150ee6141c35786b516b2217c5a8884922223fb489982c50c7a4404332915482d33214105820303b2) (ReplayFast.packedGroup 6 0x1ae41b54b03899e1c94759906d0c16087425482bd250e13d41a880ee95f3069c21c88490982494a1f4c017001a0fa21f7c3ad08ba0fba57bc5ab0da6190231dc4d928510ba6174863a95eb184c9e54ae5822a457a09acae51c9604d4578c89f1c652bae26c8a5495cb520c5ff43e98e4a216c0868250826b2b947258aeb1dca02ac3d08f8b099a527438784a7247a0fa47f7946f0f1e362c0188ab1026a1d9415c87bd14bd2bae5728e4b094e2ffc5588e3727f2049c1b64ae5a93a51bc253821b14a64a040628bff2462260c24984d1158d2b5e4df888884f71c8413d4aa9894e1c0c7eb8aa924792b4e3978475a4923acc23a4ac79122393a560c8310c852af6429884f0be12aa683689eb0c1519463858ec3043a1cbc349862f0b1e17e49b98aa90c3a194443d4aa98b1e17e49b9861d1e090f6e26783da944b49945128366953f14f434d40ed85c203b21b8c2e106e20e4c076c36b24da03b41914a9d8b1e3a8a54cd397152b179407c4a7f88aa41da535c72309a22222531c7291109295639294290002094a525d29d1bcd291e12f84bd14873c7c124430d861a08aa51ec4af10ed28de3918701111226fc4454a2f8e065132278c6f902ce13c2512c9a711f128863fc87f50be128762a98028941700b4162805918b20aba18fc30f063e124a1fec3fd07f246aa1fdd0d507f6432a502c2c906bd27fe017855300b2532a4f5c0b5008a00024efd24913b711fc9a449cf80d204a4a1249cb8e021c9425a923d1fae528ca148253016a00024dfc7af10f21f2c0c9461d8f961ec42f841bb8dfe18743a341b1836206ec06b49ab8e2e2bc439e499f8e5a16543fa85f892fb217c562885892b701244e185310f2a21ea000c00112b5246e0008bc691eb000454e48d98002277a465c001182520b6000882c879300041e4428980020a22451c001210921a60008f48836b00040da485b80022baa428c001207d205e00090889003000475e47c18002246a3cbc0011d991dfe00088688eef0004754477380022f023b7c00118351da60008ef68ec30004767411d80020472090c0010241046600081188eb3000452540cd800203323abc00110a111d60008474855b000415646b9800253d2205c0010815071e00081c682e300040b8465b8002326a0bac00102e9193600094648c3f0004a1d461b80024d0a307c00125b5181e00089aa832700040c945f180021dda012c0010049178e2a98f068ba70c748e545b7809643122c4c0430a5516160a681f9007e02ca2bcc03f00d605340e99383031d14ee03689ce80531e6c98e80288a1701644514507a2ee25b227ec75b10b10c060a8926908fe48f2114c1610451078e2e881e325d90186057806081c30a1418040d78002035c070434380020374a18417f82fe317c2248c5a82ff113c22a8d7c81db00043c994f4814300449c5405d8c2e1622020d11b1fd20b24884400189fa00040bf8041113a2dc2020c893000100560898c4e8003028400a80010a162c6c020850700ba1ab41a1801501da2cca286c9a71325142e050850700ba142635b93cc86871c8c1a140ed802a223c59740a1802a03b4050817f147a223c0508a3686e30b841c9836e82ff0004423817e814b1c8c44240a1802a0dc40508b1b113a2cf2050c50700ba4f343b483710ec21eec0508a7f1e8e1d0439f92668143141c02e93cd06e2005405280a115ee1cfc9e680150e0202943a380a10e3e294c4f5949c86e30dc427e4507802a26fa27ec01501d90ede97286bc86e3000430f89da86d30b442db43439116221426b8370865b135c445402381f6008a154cb1926b10a7e39892d6827f132c09f429188b64ad20dbc4d11529068e888915306864162011c8171d5d005600a805d000251f4011418188b61ba20b4c4a11db904fe22d828a81df1d5c24940c78346031c16682c1235d031e8e282c3234900c682d80aa8047226c14f401d89a2221a00ac001279a142428580150e82196a00ac00113b6475425480a500624f343b087730e7e499c24584f52746501c7a393cd0046007400a86b70d56187c2bc81cf018e3a9c521401580264e8c00e8015047203bc09d820b014503be28485070a75031e4ff82591415019626a825280631c8457b402193963872000c001004200c402e80c70e5a0da403285ff0ec2142428389bf1136134425484f7167a222419685390b05031e00080210062019402e85ff0a12142c283870b0b9a26fc26884a909ee04ac396937280cb01742c28a550e161f02018c001004217fc5cd4021804200040188701199205fa018c03101d90086010876f0ec21fac01880ed05360002018c001030200c4032805d018e12a443b82a909521344374925707aa298c00285d2818f0084063876f0ec21c2c3f540c78dbe0004018818109a212a43749257122e298c1ea82a880cb2a04018c29100421dbc3b08031057a178c3f5403180021344a4f816900020a4401081810be212a4268803109ea12a426880230ee6117c23084f7073a0aa41db813f10ed00c602e81b7095203bc3b78761003a3b5435e885b0d8619c434786e9230200c43f5860f12f900c628484fd25a241fc89c9031216a442c512850d0062031c032814b04ee4ef47f941b789a21dcc50286e90e620d5c12985b5036d17c601084a90fae4b4402e8a250a1a1f6c51b450d9136)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29c048c57d2291019e01d91330a9a18240488973059a4bf488f831b28a6454a025c0670066450c01d9133005e154c02590b900ae0274880826d119244ac8aa81e50f02022445f929525fe16842d1800302b640ca04ec03b226600cc8a1855327d6000c4078b668097012c04ad13d00b740ec8a4404b9e9a01dc2db910127c244ac3d68ab50096053401d91330066450c2a9802f00fe09f4299805b143a2d948199059008a02540458581117e07f4059406780ce3fb204ad14301f600ec899855300fe2f2c0a2843b06b23664001880522a5012e7a682d105a6440488f804b21fa11dc1aa83d724b9019e29d9148807700ec8a74063a676444201dd1490ae21f0a01bcd9522a900ce9d19148805b2ed489e40099e9a002489e802d1fda00cc899809d229d00ce0198037228500ce0199059001244f401d803320b200b47f68009227a0b040318299206600f4094914f0ad22dc2031c80d00664164004913d005a3fb41608f4d0a96453c8a487ab13da383c34090b906c6018c49d82ed05ee0bd400190330b924e6a01dc5ef22a500de01990590012178489e4033866e00ec16080332286453c01b8053121224f440a838a806f002489e802d1fda15a43d582f727de000a019c02d1fda00cc819803d00be002489e82c10bbe04dc8a9879f06be244c95580cb00a6000c17685c101e602b428c403380be1e14004913d05820bd463280af120a0a344e685a306be00da016c009227a00b404a9133229e1eac0c485532292450c48785e1217241640338033206506268a7809522661e140168059001244f416087992066019c82c85e12286142c4ff8b3522a616642d082ed27ba000a01bc03722a502568a7800907c244f2033c009227a0b043c280670196014c00182ed012a453c9ee818922a6450c2a9850a8313002412a913c812b16642e089ff2285019e02c8905121a27349cf835f13ba454c2a980378bbe450a019c03b066e0b0463280af0eaa2412004c2c100ce453c04a80091fda15442a79143226645240d5903305ea53348a9835f100e244c00192ab004e0e348aa4009812a152c8a787a500ce0b04004913300761e142a69143229200cc9c2912b006e244c955917b0196014c1e1903300060bb48aa85c10eca4e6201bc35f0e9e454c2f29058801302542a5914f0f4a0b0402185fb0f1614bc2cc8639031245249d3881922aa420401b802b120a24244e688cd0e9e4164094806920660bd40678009081e07640534189a29e1e2c04a854b008614bc31c82c1229245fc9c293a7103242e48959155210200dc0a581df081d02568a78373050609d47f68273228600cc2bd8095226606240d58003064e0be45ee4095a29e09d47f68273228615ec019853305822dac04a92cf225509d6016827484e7453c160943720b201a41579033007a2ed4094890512e609cc8319132855f0b045579153053244cc2ba90f50f4e0e34098d39922a900ce3d282c1026e04c4819905905ea00cc48a915d0b3244cc2fd914e812b025484087bf120a24348a492fd255a3fcc04d86710c72080435f40958f4a019c2c2891312fe0abc04a8ff296e3422c8798b6ba27a2dac5b6d38522912dae85c82c11a51142e285932914092d9e2d090bd1e0d2d960148369206627ac840462f8c5e1a4a5acca53293a19843274b518e0e2cba5a2c4b519992cbe3c4878710e5283622f885c93b7094412786d913b51b8e32f89c286e3004400681d286d7134c170836b056612cc1b8864d043e3eb21b8c4b309a60b8400992b706e1179e37185e687fb13041fe42298df208a22bbc1670aed147e01c851e940b0164502403f807e28324e5cb2f13952cae1328ede8523132c148453b8afa14ea20bc4af082d2c963858ec295af04d46784ad5898a3c92567c21d17c10db6254836c885b087c216428185023f72544c4b1247129b61d28ce4937b2d7c4de491b895a246a428c4d710a128e62228f2e94671114544479980661e62409c2d110251dbe2598ed88ec30a043b746b589ae1d8202ec09f0d6a0172515c729259a0ba455e48c38b1e184c4614a198e522af44444a0791363342500c89b17a927ee44d8775912236ba3b8c7290ed712a4268876395ae4b5a275d1790ffe0ba43ab42bf89b6124a146c033057e0a3213fca0709d61d8c5958b45140e1d8c59584a904fe0a04249800515a91d8e44d84eb89d6281c4fd827f05022c94254888f16ce13442498005159d13ae27587710ed61d8c3ba8a00940f13ac3b8876b0ec61dd444e889f14032a0453649fb950213ae51984eb113a2862275ca3309d6226c51544eb89d6281c2548b51140228cc3b1888f1472508453584d113f614e493782591e8d2d465198b2f16a213444478a3896a3286444e8a32969310cc1d3918a968b13445a245e78dce179c34c4b45913622445b64b3f8d563d6a59ec3e708cd2cee35693c30372300c2f0869e89d7087459d42f985f240a417b902a88070ddc27543fd834e3bb211ac70f04690fee59e83fd07f643421fec40307fa468259ed1c707fa435259dc4cf095249ba13dc6ff04f52cde7f49109058a43ea599c84b1651291e38d819b148d2cbe10d84b524dd0be617d82f921dd2ca61d3905c96371d5c963436f90a6298a076c4d305c20dbc10d84b109260ecc1da80ed01b203a40124b19986221145fe4b1386de) (ReplayFast.packedGroup 6 0x159650d806d1475152e25a827686330e4c18c453b8e3a132443682190a0a140c37d89630a3623a40cd879d15f9147e2828501109619fa28dc2190a0a140c36b88ff0491146638d8e1d11f24a3c205450b96a6061c58244eb963a286c5f78a7c89cf01b45aa8475911e2d4a21dc88f16b5103e26b827688171414280819b0ced0fa641491d487c3128c99943db8c8a1b1c32443d789ce46321e7c79d1a462ca21e4c5030a0a25821e1c61127590efe36386c5108619d21ddc43f088a10e464043ab8e0221ea1c6c16d04d906b639281ad04a50e2e380836b10f221cc23f84af0f2a2184331436b8b7a2d7a1b4c72f0b1e1c34065830184360c04376435f894e0f6a1acc4b518d90be626884a90e160be21aac48724e50d2e26d839324f90d0e71b8bef0eca51ba1a0c7cb1ef904a60948eac86371e3c3e6806284ff09fc569431984fe0daa17cc27f0ec50bde13f876a85eb09fc3b842f384fe2862176c27f14550b4613f84ea859b09fc4f542cb84fe1942160c27f07d10abe13f8b1a836309fc0d842ab84fe187214cc27f14410a3e13f8abc851b09fc4df428984fe2baa13ec27f14a909de13f8a3681db09fc076427584fe11d2139c27f155109b613f834281af09fc06b400184fe000212ac27f1235090e13f88f483fb09fc46541eb84fe4b020f2c27f0791077e13f8fa2838f09fc14441bf84fe46120dac27f114506b613f8868835709fc0da41a384fe216a0c9c27f10a1062613f881682eb09fc400417184fe1f020adc27f0f2d052e13f877e826309fc3bb412184fe1dca08ec27f159d046613f8768820309fc35a40cf84fe0472065c27f0241030e13f8118816709fc3ab40af84fe2ea2056c27f038d029e13f8170813b09fc32d409b84fe05d204ac27f0c99024613f861e811b09fc205408b84fe2702044c27f0c1d01b613f860680cf09fc0c9406384fe17c2012c27f0049018628d887680b706a435f40598e4a520202bc849000d014e37e93ce8097465c8dd82c5202d00f614283ce807712bc41e4039895a068201bc2db069500d60648ac90e8500ce072870d0e5e04544ef402f889a4dd2016c6b71eb500a6385887a8037510466e8884800f001c8a7400b87ca03da003c0071fda25d48a44007807644cc003855322924e8c8a140099a42000a003c0072222016401d9133005e4524005910100120b1488f93a3228600a4819801b22a6090c82c812b005a235c89e80c302020cbc8548002805b00ec89987850f0e000c2f185a1100a1f244bb894b0fb9006e8a480072222002c88093a3228600ec8998d2100061f0c2f18565005a25ca005c01b2172002c8959149000e444402c803b226600bc3c6826d11ae420489e81dd006e447c164808d117e22f494a89cd0c1228148aa915319aa348481980350005006e8a48007222240ec89e801b006644043c68037223e28144f39152806f1e34003911100b200ec8998a15274640cc8a189e722a620244534033800e444481d913d001644ac101803b226600bc3c282c527be0fdc23483b921ed006e8a4903b227a001c98491108017001c8888059007644cc01782cb0036002c48c939f130a02348a481e5217240ec025401b8036440401d91330a96153c8ad913c8017001c88882cb00b200ec899802f001625cc4bd88c7011a45240f290b9207600b2005c033227a006c880800722220b2c02c803b226600bc01b90590072177c8a1808b007a42e43a9886f00164bfc88f90810b4206b4001403d8066025201bc033227a001c88882cb0bde454c3cf917100b642e2019c00722220b2c02c803b226600bc98b800700c5006e00391110596016401d9133005e1e1400d8369210200cc45f88bd252a4aac97e8053051e0f0c17683bb077e00dc8a1803d0bc2012e99d913c807b45543c482ed007644cc2cf859901364bf44e6800722221e1413b84ff1e963d3c82c8039011e000c17987d90bbe44f43d286eb1fe622941a0862512ce0eaa01cd11122a6068c18c4037807644cc2cf8599000e4444004911f00b200bc01485e32066000c02293dd0ba6454c12190588067001c8888059007644cc00d82cb005e022a00dc00722220b2c02c803b226600bc2a5854f0aa644f48a491430f5640ec2f090b927320fe48aa83c3120a273415585df0345001e0199143000e006c8958fed0096420401d91330aa6204c8ca91008037001c7f693e12172015c01d91330aa6006c02590810072022445f92950c1200da00dc0071fda012c84081eb03ba44ac9f090b8800f00ec899804b210200e47a6915700da440495e832f007a40cc0039059015e156c8a185a300ce447ca2991530036033c17d80030876152c2b480612279006e2d1878511a223344eb89770fbe1e6c00d800280cf41648199143007644cc2d180af0f0a0dcc17a8143051a0b345b6912a800f00f4819803b22663d348ab91010f0a01b495e87ad19a6012c8408c8f01b6447c8a98007228615ec9f780030b4e27444eb92ad2732147c8aa400785ea00ec8998039101a001c89e89ed0ad223740ec81bf2172052c8a4939904164554895863d059a103a01ec06d007a027403381290122346a04ec57b17bd019e82c803d22860274033941f2279019e03691490afa469c0538f4d22ae440402590810f5a44ac10880670afa04c204ec06d013a08048a4409d807a)) (q (ReplayFast.packedGroup 6 0xf6a048c1bb077e0fa433f809109ce2a6c3818fef20a603040ac8565087713fc28285030ea906ee21d83bf03762d742aa80910df213fc282857d0a35155633f8091037605840b38a5d1c362bf228dc43b037615ec59c83e909fe14044c4855488770efc21d871b09ce146c2b4819b14cd15a633f83bf0876139c38d851b034e511c58b451b81221be433f84ff0a0a140433b89b1134a1d4a21dc3bf0cfe10ec1df867f0a3614ee1ae8a3a8a3719fc30580910a0241b40ca87250df215ec27f85050b6629ac182883f0cf626c44d286410bca0fa404886390af613fc2808747226a47d437f82252332412221dc06d15850efe1df843b01221be410b851a877f09ec1df843b07d219fc8ea8829057a1f5c38c809109fe141428085030c7e268c4d489af04e6265433b82190b5206548368ab2877f10ec33f809109fe140437786f704f62a1c82991d502b220a41ed89a3135e0efa273c06d0cfd0fa62ff856884e71414281886d0e32258a048c09107d2139c53e827316622d6459044e784e602441f48b310e462c8437e84e70a3a293a273c09107d209cc59884e7154e067c50d44e7837602441f48b230e3609cc598840b136e23fc24a84c5253a2ba21f4c27307d2139c0368a9b0dfa06ec27f853b25d21acc53391d516064b94330865d15862c1c12c815f20f9159613d8b4a8a77186451d43e984e606ec2bd83e916aa39d435f8a2e88eb1cfc3819053043616cc2ec81a884e709cc23a83e9824e4f32139c27307d2194429d81bb0a0a14045458a8f14d2210c33a89b7135e255c4f291d525ca20a453b8af914f2511c520844f10d509ce1f48651037609cc5458537160514ee0dd87190e3a2a3c1398ab887d30fa413d888f168d125612c8366887706ec21d43f589963da21f4c21710da06ec28285030df618242b2864d0a362d3437e83e91572125438e839712c20fd447b86b314ba096429d92dd217e2c3a1f4c1bb042e1bec304851b169a1bf439283e90e890fd61fa84948c9b06ec28d8ade8c1306ec048851b164515962b286fb042e146c0dd8b4d28b612522b2c6fb042e21b40dd85050a060fa428d8b4d15721acc38e8a5d0dae0964326451b90da141428085030e32210c9494495837628a21f4c6fb042e06ec836819507d22d343598b0287d321b438c8388837719fc0dd835d07d106ee2b284950cfe0fa40dd868d0df6085c1e486ad0d4a14142818a5b156e057c12c860915f62d54436871d0992258c28d88e903321d0c5868add0d170e5c85f44958cfe06ec34686fb042e0f2435686a50a0a140c2b28a5b156e09643048b5510da1c7426489630a3623a40cc8d9d04562c3457d84950c8b132c7b3460987921a943568a5b0376096433f850114d64b7c347868b161a066485745658d1a1c7c380874f0c110fa60dd868d0df6085c1e486ad0d4a024427f85050a06289c4fe83e902c228243208259134626b44798edd08e619142b2468d83760f2435686a509fe14145408a23144e27f437c81610c8226b447983e9141209640b4819714210fa61e486a5144e06ec35689fd02c2088c33f84ff0a0241b40e4868d0d1e070c50b8a6b147621148fe9331213d06ee38f87570ec60fa40dd8a8687d30fa42ff871f29011d8e3ab83e90bfe1c7c9ca8a228eaf0fa42ff871f29020fa42bd8a830c062a5a1f4c3c90d4a0fa43ab860915151d5e33f83c90d4a13fc28285030e063fbc82980c102b2520c51387558dee16ac286864087d31c7c1f489a913161d543818757287a288a3abc67f0af613fc2808ab10aaa287a3aac71f0ea90fa638f83e90eab2a1c0dd8a0287d319fc1e486a507d22d045588a2687d319fc381905302b213fc1f483da8c131bdc33f84ff0a0a140c15e91d50fae20a4304475387d218fa3a7c5ff0e8d1bae38f85748d6b0dac63588728cff02445408a1a8ca302443284663a77e1a3c1ab465b8a0a140c37c903902d119464478b2c8c9b23cc3a14649818216aa1e4c71f09f10e2628285010791024613d8091113a2d1a182d3970bde2d82144c94717350886257840e814f163c467862d0442087c05381bd0a8a4fea053c0a7004a149c33541d5834e237c969867681230754048864e848312c447880d9247a03a414441d5912622745b74091912622745b78b9b0bfe0e2444e8a970df60c145ad84ff0a0a14042818649162a02440ea8ae3107e03242d5898f133226bc479867b0cea32ec0ca8241277e2afa324c89d0af60e2454b86fb060a2d6c3248a650d662d4c3038abf04b60ff2324cb5b109212e40ec8265033a0f3c35f92e5160916f627f850123f10e261c486b3060a22745328b5b0a322afc26e89ca87131c0c182889d0b3215ec35f8e7b146a12d4a4e941918790c16182889d14690c1635286ad11262274270857b09fe2dbc2de92df0e0212d4a4e923d26920c1459e8389173516f62de8a968c8b1c744b145b790fa0fdc2db463d8a5614a40068db68c3f14a45af861d8f2a21ca307d16f0c8116f653285bd16a518262d4850d0c7d181e3039396835705b40d54607952a2e6a2fdc49b088e49ac3ce45f18916121413b45e389b609da2e4d435247913c641884f08b7b13fc28286f902c2240c59545b790ba212c003459f875a117440d43c9879226c433b4585936215f64d286408af718542b445758e021d1a2b4c70126fd) (q (ReplayFast.packedGroup 6 0x224c2058b2683e704b4005809103e62d5c5b480910e1e0bd41c4cb27113a2d8a0f9c389025a226c0f98b6f0e1211e20f9c89f071204b427f85050a0611f45988b55293a102c3788829158607cc31f82190e2e268c21d896288fb0e24096870f08f30bd40ee44718bde1a8a21dc70f043613fc280928114a63d1479b8f3d0cbe10842dd85591151102e39583e3099e4a0452982cd04a507ce38782f503e6299c130853b158507ce529815925021c3c17a84ff0ac608dc5618b5504321c5c0a78a3b15620e3405881bd03e63c6a1f4c70f0c5a20ec0c386a70cd90f6e387811504a2277ca5180d301590e260058b5d0712227c5914389825a0a1e387807084eb18d40e18173203d06ee39482f88017002c096c09104ea2a4a038c72d05ed002e0488071145a002c0dd807114460a1c529815902f6289c096843a850f181451a41ef88922c02038c00b28d6002c0dd82872502294ca5180d302da0c2403881ef156e3cfc08481a316aa414444c8b2083df294c9408159018213fc28285030c8226a44ca835f03de2aca1afca532502034ca5181aa80e3294c0b681592946024427f85050a022d3c55d86411e7e01c44d18b69162226bc38c884b0ce90c260488309169e1bdc5a142d18212276a143c1bb00160a1c16883098de21bcc5a042d1801606ec168898f134613fc28285032502294c06081590c822d040f7c1ef0b610b4638d82190a0a140428189af12c619dc9408a53071a02c40f9c4ff0a0207ca143c71b0432024427f85050a02140c5a78b432502294c05886f7071a056432089a3135e258c33b81f39e6e3e7c11f80751ddd06ee5f781ba821304340844071989e01c4084c10900490486267812083ab141428081d48377002c0488a2d0e2606ec0eec89f11362cb20ddd46f09fe08dc5299281128e05642e381bb03ba053c44d8b5283bb3cdc39d8fa483773ccc39d8fa0829f13fc28285030de2183a005c00b0122298444d8a6480e30434238400b8016066c0388a69033a29e426a8c8280e3002c0ce819b037601c444f8195154e2c2426a908681870b443494071832a066c19e84cf22e6093c12986d920a62754022812b22e6133c253821b28de49841a8839d0926053c061400b83761c4c03885050a0219dc4d889b711ce07741438309067a133c729917308620dcca4e946f1e7e49847c58a53250220a400587d702b203040f881f30e720d7c57d8e5115b90d7e529949d09fe049c333835f22ea2b645738285160d0cf644d8abe861301c40dd82870a02141438986771362264418484ff14a60cf4a4e8b21024e199c897433d8a0214143898677136e239c529815903e22284223850a861309ac39c873b09fe140c940864909d50b4631880ca850f07745458287113e29f2143ca6911222a6c398827f8e0e0bda13ac89b152d077628085050e2619dc4db88e711fe086428c82610492237c7ba847907121bbc37981dd153629f41398a8683bb09847ba81dd16422d545a082738e5a0be20eec2610492131425b8f7503ba090e44d8b6e83bb09840ee8b0915d22c7425a8b2505a1077682984a702b20a1c0f841bb80e202445498b4f03762da40ee8abb0a321c6c2058b27136228b4384905302b2275406084a709a202443348b01067a2b84374949d10f213dc21888290fae0dcc72841dd8e62137425a82748377024433481bb157614640078b26837702443348b0103762c4425a84d504fd06ee38c84c31096067428f8437074e517a038c09106122a4c0dd807083b714342d841bb8c7212d4058928113864b42058c4b50e1e256c11a804d016214c43c88b4480e302441848a9300e218e433884ff0a0206ec0ee824323ee3ffc03781db0dee2d0c25a81a11d61076e38c886d09fe14141398389134619040ed912e848719c431c824283bb024427f85011f4e3e6c75a85670d7506ee0488309152601c40dd86f7168602445f78a2c83771c6431c867103ba06ec27f85050a0207840f385850ced077638c886d09fe14141398389134607721afc71910da13fc7d3912f03c20e22184c89100e107760ee864084df01bc6db86a08487024435e41bb812213fc2808f411e720f6c79940718376024427f850306be01c455d8a690e2609ac3788a09154e2ac4559824304de04b42d5426f81222aec3028abe848713fc2828501131e264c4d789a704dd01c61af809100e22da413583e880e302440388f3f152609ac53e4071a77e0654280850506ae20fc33d89b1134a18e4338809109fe11f437886410c7e05640f3882904861af40384243833e280a038d397277e01c418490bb0296090a23ec0911e7e2a4a1f4ca3b06ba2cc2137c67703b61902121c0b500e209bc1b88243231204a47ff435f83760d7c54d809115261bc438981bb14d213fc282850106ae20fc23e89b1251e26944e486410e7a058c53b84af054e2a1c3028a9687b7156435d40d1854a03421afc4ff0a0a1c3c25a83db0de20fa456185c913522654a3787d709ce2d2c5b788a106be2cc2273c4ff0a0604b42d843e98de21c4c27f85050a025274a378f3f10521e3c31f89a3135e19dc0ce810115450f6e0488b691e7e2aea0ddc0910a0a140c10c85190e36066c20589b1136e4a3c4d288ff0376092423c89650de21bdc5498b2716860efe5588a2c8377024427f82611526294c0ac949d1052) (ReplayFast.packedGroup 6 0x2ef41308b8a8d77227c44d8c0c8d43226c6a546878d0e102c343889f0d2f224479f8c0e8d0f04943438a490cca2a42343c1c90e56158c1f184cf01f6094c0ca86871e76099c5bf8b7716f62e2c22182a506fa0d5c07c883f0fda4b0a346c89b188d1a1e7808267171a22545c54681a5d6245a33fc89b1a1d19ee2218677854a15f20c7c019001a063a33ac89b1c91199e44d8dd48cb7226c6b243bd9136224474f40f7a93203dc5a2411d8e5e0ef408e4651a93a2a14a37464d928e1d2226cc4d91395192600c85488c1f1654044460981d200920d5ca5302ee06ac94045c99046055431b45c78fce1f8c03145c594e642b22dec89b1cd516ee44d889f1cd516d64fa8f5d037d16c674f88451c9116ae1d38439211916a66c388451b51107620e88250f6d08b624f822c8acf12c47e540c38e621a4c318862f09ba030a2b2c5650acd16166268d108afb44148cf9126803b1fb441f801c8af705dc07490ba82a30544959456983a629b40a693f484831c0c120400b801622aa2b3c00b1319159600588ae8ab312c402245558c961a4a29dc0a90f863fa2292c8292915147e90f8b5f23fd146e25680448a3321747c380068a17283c4be4505894e489a281c6bd223114060cc89aa89ff137410e84a9053e16d405d938f06ad13ae6e382b700ee414223ad48b28aa03820d6d21b0e06086c39185b314d6257451785d908ea341437640458e063f5c91e8045016b13540d680b5285111e62689286835703640d54471985611e4238889d00da3022198c8f711f222b44a8833089cf12cc13b4479985a223c61544719852226c61542a98e4a133c2548b03055213e221dc29507d90cf64b885ef0205095e531836f015d090e14682ab0d31075639481d483bb1ca4316870710e621e441b81d588fe121417987d11115053e25981970a522d7c3ca887481231e54294400b83ba095c005889b012209740ea8abe8123053c12b889b03ba02440eac35d14690246048833d04ad02460ee84d1048602440ea83ef8fea0bca0eac25711362d6c12b871703aa226c04881011629090e0ee947d029f053c1218256829f224412b409183ba024412b84ff1122226c5b7814f122e1e1c3c885bd254648020a7c75d0eb6077425481e504ae226c5a9889116de002c10b84ff013a1e5458284e702ce099c39b814f1e061ba453282091f5502463ae875b03ba12a40f282570e761cd40058217012213fc448889b16de0fbc5a984d10b3251f42738b05013a37c4765891714ca2b8c9ee87910cb616f49d48faa87df07745a384a90e161f9443c41dd83ba095a1edc707011221ca1c4c61327ed095e048825716d2223c5b1425781220f6c5a783ef164e12a426884f507122984230845f1602095c5884389871202441f78b270016096455d835d14590e2604883ef164e134400583db169e1be41c48b5709fe14142738b01145a37c453081610c82268c4d689af11e610ec0b48b110d162b821f7c00b01220f6c5a786f907122d5c27f8505093611c423c8abb097a14641fe8a611622135c2738b01095e0eb422e84eb11d2268c115863f02b220a41f744eb8e3614142809245135e0924827867489cf002c28284f088f302440cf8a2c88e30244005825b145a067c55d443b90921414280819d0cf50fa62c7891087b7024439683da876318cc1d8438981220fa4394888909a20e221f4c7290122215c4298b1107d21a54347843b1602095c5a78707015e0a3424287d101120a3ca548872815f222c423847f015e1bb43e68878887712bc1f4869710a611c4147809d087621d2238c0910e521fd4238443b89fe14043c8878723f10fa604888571622214c00584ff0a060fa45a786f908f21fd41478257160212bc765809d051a2b8443a870b09421f5c5a18b63019228b42d8899911e624bc116947108762bcc92b8b2684af002c37c849f074e20c421c816728c6095a23ec4b310a60a3c04e87e7052a234a23cc0910e5211c696b83888877002c048825b277e2aea1f4c0910e520f6e13f8388814f1aa405343bf92e218b439884710205030e29285270532030c0988a9d12e1095e00584ff0a0a059c32340a78e0a029a0f9c72b015a095a0f7c7bd03b71e243c38b44825b151434d409b8e5618b4384821b04a2277c8c380ac8017002c44881f2801707cc096800b01222d5c04d81ef14c228b4048946b03b62d8a0f7c09103de2c9c12f8a2d15760c2639583da83df4a040608a5302b21c3c436809108162aec10c871d145a1b245588ae103de072c580849d06122514529815901225274414948b15a10c2604889291cee495c3eb8af319ea2b420f7c09109fe14142818b4f0612183a04dc09116ae026c0f78a6108ae2b420f7c09b077e024411b81cb03de2c9a1dfc09116c628b40edc091169e1c3c27f85050a061b245708a5325022fbc0ac80c116860c2432087db03b5026e048809b11262c9a0e5c62d0e120fa441d8f73030e2564426866e8137024410d84ff094e026c53082370e1e294c94081cb225e270ca3741cb89fe1404104912322421a0434385c512b5026e529809102b210ec55d871d077e2d3c0c38b011f1a2c44384821b09fe140439388cf0b2e026c0e5854527f6197c89643bf812213fc282863908f20efc32044798e3a086443680910a0a140c4d18963077f0efc184443b8122)))) (q (q (ReplayFast.packedGroup 6 0x159638b82f50e1e4b7c394827f04f215943c0873d138e23ac7ce874318cd1596262889b0e2e26ac3bd81991c150d0e38b83430c0a38b472783df82be3e321a1c71713561dec0cc8e0c8467010c448823306ba1ef2119c3d91122010c38b84c507be08cc430821b28de52741a18a53250205644c1856507c2216c7e18199000e219c5214565a8de52743c787eb0f9a1c3c10d829284670f7c26283d9095208cc40b92e50c8a1c5c2b292dd113623dc74c88271bb508ce262871704660f621efc3df1c6e218644d8d1687bf0e5c262871707b212a41ef92e5217e216c0cc89ab0c0a214474c485b9136393a1efc4c50e2e0f6440b82338f3a23a4922824b049203ec0ca877b0bfe08cc1ef4817913638b2409c7d7102d159611187171b7e204c72288e90f6e49142ff8601049609242b28e3a90a311140b08a42909b1d0c0648f0a905f0dd48c9482d86ba356a413c8eb02d1206e22080d090331c3c17a48179052245a40ac99524751ece30b8c608c371ecc55a432999b61d0c6d8432795ae1d0c6de4297812a171c194832705ca186c14b8062902733cc3a18dbe87bf18043028e8087bb34b43a18cc4825f53fc5ca4051a5be1ca496b82f50f1a0fbc26886df0952042c0888279017611e4095812f0dd211a434b83dd105a0f7c0284781988232a405b8c6e8eab18b43aa45fb84ca17ea11cc68904710fbe1f7947c81ef127c3c04047808e03da061c21d018500de1bc803687c3132c1f045b78ce216da3e4c4c30f9100b6381802c8abb07fc238426f8aba09ba094c06902511f7e1c88cca8af310cc84c41f983f215e23e4c19d16651d4612c87508f8b09647c741df896a077a021c89f00851a6625d84bd1a65159607d819504671e3440941f3895e027443b40438eee08cc021887d03e6099c13085651e7e35143028d4a8acb1ccc3e28a488087010c11992df03e61ca42b28d4b1cbe303471987170c024b740cc84451cb223e429e88e503e205643e48e650c5a1c1c0ee86a70cda1a644388853051a02ba3e4c16104aa33ea0f9cc930c0a325a021c23309ba1ca42ff83570aca397c60686011cb2045429e824f0afe1e342fa868f165e165c02181f28acb18141f24233913e15943e482331bd231dc69786f30fbe4b7c6f084c10a01159644f85650eed204e393853d101a50cc14686a28acb0f942b282330a2e1bcc96f84c51356066444d8e328acb1f2435045179136325a28ac5170a2a1592406c6171615201e765828e8f93227c3e4480186661f1a3fbc37718e91f7e4488dee8f6f1bcc3db47dd913637b23ecd2e51c251f263bb84dd06ca1aea3dbc0c913dd1a5e257883910e90b4604e88748467227c34b40bf8e5609d405f80dd01a604240568250817f1cac13a823305a202b408480be8d2f224434b87330f6e099c13087c5061209546a647c599fa067c8d147b791221a5c64c819f04aa22ca2cac6171bed095694080d31c6e1c3c10d946f293a1e3c3f585950fea3d646c782550222524a119c4ad030608ca34bca490d2e18a2310c89119310f9644d8e5e817f492424480bf13bd0a4e393879b2495076e72381da84734d7415541ff8d7650343e086bb0e5209fc35d84d10e522224427885307ca1edc7e78239140218843578df1094a13d400285c70eaa0a4c43a8a9f282607fc59b46218f86065c39986208f6f1ca496f801a87cb1aec3e084d10f6e1ba21e8c3d107ca21d23dbc72725be1edc44547c19136224461941db83b61eea3dfcc330c0a30821ecc891113632d2183c89b19390a4e2528317060e0f6473b887509260a5c1498fb28f7b226c6b643d9862e0c1c8b583d910e91ee635785808f6f0fbc76584688f5b12944c084f28f57224470243ef89a20fba310c621120245023d2c87910ea1c1c64843c7990e311c64685ab19510ace6c585ab1b4503b61c883c7056603b23cdc707119d1e6637a89ee8b0f1ca441745818b0e16043c589e68f2f1d7c3e240a78e4e029a3c6c53d27fd0f5e1eb91cc8587449c87d82c322110f661ec8492856f4a6c6e39441056e337455647858d5e2a7a3c0c3a702be43e23bfc4b30e0e077443b87e301120dbe3fc836e8eef224444d8e708e6f1cdca4e946f06de1f8c04e457f81f20d5c4278298808715fc02185868ee71ca43f187e70eb20a3c9664771a71a4b8a3b5c5290f2a26f23b4c28f14c51d8e38581fc8eaf05c4176475589661b6c31988770d0e21e23a9c6330b8d087e10f8f28809b010c026820e8e9f163c2f9840d05311ce63dc8b9f170e057c5f842bf85c20afa2afc55f1701104e22a84128e6f1c3c258815b0ff22d142e3828d07610ab63ac82ac87771cd41dd8455089231fa39ac3bb1912113c7034709888a360a36ec6db22c91b5e1d6842e8d37036436b4363819618d41b1869a8daf03a405640bf8dba02fa0dec633104d06ce0de81b28c13036430446878fce20f2315c6f10c550ece1d990c28c571bcc74342398d0e08e42bdc6d904ba3cea2a0c4430c55147e44d8cc4847308e4258940d113e2244607872909b6429c44487f70ff6077a0d9c1b3004908e6343823911361b5a11cc73b0d7648fc25886870e6608dc2bd8d3b0e1e294c9409497282e21dc3d0946f22d605b406c8c911f6a02ac3eb87e7004a0ae410482050f7a150452682390c422f345e785110a3d1b6644d8bbc8daf) (ReplayFast.packedGroup 6 0x24ac396929d28fa09fc6ff87ed1b4e3a4c26282db034a115c1ba88c1058a0bf2123c2470cb6226c39986e90952134466284730bfe2ef4396929d00e20e5c13f86df0d7a357c31284f11a723b2c22d83d11b6a30ec1eb8d2688e7331438986f30e7a1dec4e289c71a7223ac4d292e508e5091e44d87330dd2091c0cd843106861254972845b0d7a0744858434389a21cb494e827f111220b41a18d0c892b125447488ed248a23941b388bd098a057c94e8dde892b066c26886f30f3a1cb494e827f1112377c7118343907e1314775424784f215720fbd2dd06ce131452540ed83ee03b41a182ad0c56010c1de949d10521c3c38a86f3048e18143df8d6d20a6066c92b81591c0a13145128a431d3219a42278816848f010c1de946f293a1e3c3f587150de61cf44e2924506520d9c12384b7098a03ec119877d072a1f021a1c1f701da0ab402183bd28de52743c787eb0f961db43b2870f0de623cc39d80430e6621648298007258a204a076c1f70e1e010c38a86f3068603b444886c90f7d03b615688f30e1e1b24625873d138a49141948367048e4b7426280fb10b603b411943438d9211c20fbc0430e2a13cc1de81f70c0a1cec44887bf1ada39c468b8ddb09521d0c4749245092a13147028395068507de37988fb03ee1cf44e388eb10c21d0c2b248fb8de623ce1948261033613244d544f38652010c47982ad0086181439d83bd096622443df8d17072e0d0e0cd84f310b60d0c1fe92e51d3113ce26590bf09e6205c21887a311eb057c1b048f38e2a0ef419486f304c2066c39e89ab138a131426484c1248a091c07d885b04660c643e048e7854a43321ddc3bb08ce42b246ed28b24c5235e14282a521d904ae095928091a73d7479a4473998a11cc6af48d18e5a09fa3c1c9af1cca2e5c3c148cf833a066c5d740a18946074405083ad08b63de2077c73109ba3acc9df9397043a12a414f86e9017603ba466c4310dd1232e2278bec88e7085c3128edd045205842394107820e0622463c831230522fe08381928b3b1af4858411d8e1e528c08e8a5288e71904239859c917b09847e640e187060382457d4a326ae294a1f2c89f07c922ae44d8d5a91530e0c8c948a784ce2e72452c89f19f5228e44f8dc291171c1ca5481dc86b70a7c1ad8478807b113c24e803c90a3087c864404380864a74428456591221592428c8510f8121fe269933290e31c3ca37876503e52146428804310df4a741564773913e352a156c89f0eed047e26d8393023e004c26d839305c21dcc8b0924101be0a54156486982fe112c9ba4505872a1412406c1171019214692b804286870984379885b09820d0a3dec11f1d6e1f9c009899d141e02540878b1283ef099c1308cc6825f04bc628825d187d04be1338261197d010e02181f7025e07fc367c39d08f104be021835d03ee010c09786cf05ea1c3c3de88279136315a3dec89b0ff91b3e0fb8043025e099c13082f50e1e147a205c4bf054a06920fbc3d9008607dc205812f0c570984194c8910f7907de021812f07b2099c780826704c20d746628895198d04be0fb812f113637e2097c62b0e52010c0fb86f305ea09fc3878815065207fc0978827105a1b3c44d8dfc905b226c67148278c0a2faa194c1f7008618ac40a82f50e1e4b7c13c88270651205644d8c7a86530ca41ae881486531bcc38b83290e79209e31581f7008617fc300860500a237ca40ac89b1a650ca64e289c7248a23ac96e8328902721fc8a347b78e8618047c9462b83ee08ce44d87aa83ef010c0fb86ef05ea07dc3778043095221e443b878f0c5608cc0ff88130f6d08ce0fb862b0dde010c254887910ee1e3c37986f50466201c409c7eb04363d62315c8910c551ede37986f511223422119c6f30dea38dc40341f7846607dc28047ad9136387a280c89b183d07de0218501046607da3ccc89b1ba11b3e0b0879904521b3c36688ef11da26544d387ac8f1b226c69641f78e524b5c96f81ff05ea09fc387878d1e7602dc3a187b717fe30945c588ed0bfe240422285ab02c223941f7853d03ee2fd434b807f27ba23ea3dbc0c9016e1d0c6128b8b11de23b43db8161132a269c36786cd0f5b16bc40986428f1b07fc44d8be48acb226c6ed45018f8208ce02182330a020bd496f870f0aca1eb440384bf0f1a010c44d882c900f226c68347ad913632923c6c7170e5209fc44d819910a23a122b2c89b1c7d140611983c79122226c7474307833211145214233808608cc17a870f060e0f1c44d835d19890f1e183823300860f1c2ff86010c0a0d740288d54878f226c1e3835d18ad0f1e1e387ad05ea1c3c394827f06ba0fbc6af8d2d07ba40d434b87b711de1f5c40a43c78e524b7c13f835d1abe34e42d58d40860f010c11982f50e1e4b7c2628307078e17fc300860500a2340a1e3c89b188e140456b4307808608cc262871725be15942ff86010c0a0f1c3d6878d100e1d0c474924525ba0144183480780a237223c6c0511c710f1e17a870f25be1ca413f8279100e1d0c4749245049603ec3c692dd078d1e363c68e38900f36e43c0cdd10b5636f22b2c7170e524b5c26888890aca1eb43c0873d138e23ac3a1889b18e91e0626292df11361e023d6c72909a22224429884f05ea1b7c1cb88070b8e0b943d647818e2e1cf44d589c7033223ac19387f5100d)) (q (ReplayFast.packedGroup 6 0x24c3879259008e1cb426b839b028a185c7d881db22cd05f630185ac82df05bc0be802487ff49141ff48258e1e4964a35865090371aa4316888a824733e46e080b70245205e2d58e291d96201c4428813909e0a3c2e384fa900f1fd40ad8299051e0ec23fbc4b303ba1f8c0f24387870e0dfc6bb42e385c647aa3e9c84f08fa171c52c47b38d5e185c04f8bb2870b0e1429f466d9b7602dc6f2450b8e4e1aa4383862d03ba222ca0e866d0eca1fac28587f5108d1e0e354942c8eab1abc3d947399cc64b94708473787fa35bc34cce9525ca38a2192cd6b1c9a0c946ec444989663a84080875b0eba3b2c0f28e2909ce3a5201acee1253a040444e8dd70d3238041bb80350a7e1f5c22486971c510c9619287428ddf37040648cf88c0f104443d419380264adc0c944f18f864732273c62509e110067488f9d1c490b6670882d9095e21fa18fc401063e0edc27344f3a0da13cc30545b38e3e1c043c144f38b6629ac2f2868f0e91139e0368b8d111e2e2a197c577287247ca18fc401063e0cbc3778c970c0e13cc26e84e68ddf1cdc37784f30e6f0c7c200832f0c0e13741b2889d1715181e5408b8b0c0e13ca307c6890c6d181e54089d90e461c0c258923d11e2086c3278b9b293a2d6430a946f0d7e1f9c3f187370eaa158414789bb0d450cbe200832f0e722274303860f1931190e07d936a865f0c7c200832f076e183c4ec84b516f6178c5c643b795021002197c32f15022e12197ca81065e2e0444b8b8a865f27649408703096a124405c832f073e1e743218c9719321c8c20783b68c871c0c10d8b8b171a2de4391925b05b61f6c5298159250203047bf8b8d125252745ac89a710522e1c37b86428f3b1e743fb8c968f3b0dfc1bc8c688c1f21f4279860e8efb12bc13b433b874e49d419d8f5088f7110c15280d10a8208fc23d440197123c5c3be827917121df492b8b8918e632c463c837905b6328c3ed877d0f3a311410b84a1019251c449289f312620d7462a84c50fa632cc43687ef0e3a236c1a38881054620fc200800f0522322a3e9c35d18aa1314658837905b61cb437492d7001e116c3f68c631a02322a241c48305ce12423dfc4ad118a05cc13693488f27032477a87428a0f12ec21983a70a0e091a18fc3d717120f5c3c98ca319621efc622831f18e60e5c23c8798863f0c7c3cc47cb87fa32aa3dfc3d70f3b1e4c65882870f33223c659479387ae1df664a889d19610f5e1eb877d0e711e0e9bf85db8bb61d123beca8100da223c5c645db8bb61a123b6d14d1016446a3acc5811bed0f5e1eb873995022e2a377c8931969183e4498c968a17183c95f43b38e7241ea0bfc2e109a60eca017c02f02fd13ce44e888f19310f5e540889d17010ede1eb846b00360edc44e8c891c2e317a1ebc89d18ed0ede1bf837d18bd0c7e05b929d18f10bde5b980c916f106b653587230b66086c38181ad02d625742ec8e7c825f0f74039804305ee229c09782c50a150bde039818107c909fe4a8881a830301cc403804300e60f740c082f70e620d5c14f87af04fe087425484d10e661af44fa8f5d10be2074412891709261fac170830b063e33fc6da83d71136367a17bc73105ee1bbc13f84030e2a1eb43ce88ed134e226c4638e84830301cc40383dd03021ba4218807300861bd43ac81d108e213cc32090b100e6010c39983b70f591d6637a843108b61c5445587ad092b066c320418180860f7416280730e66201c37a87151156066c0c081d1061e1eb497286bd127e22aa0c0c04300e61c541ee82c51156201c37a849503021eb224ac19b0ea219042188495072a06da38ac89b1d111bce40d933d08151b2622586408d4310dc320c8f50f390c3e187879c8b471b1c45d450b84d6099c67b44f3833a066c69e449588ae35d2239c4d7111a23542174411906620dc0c94403895e241c14f845b06ae1f4c42a80b3013a1a5c3c98a7487bb01cc1e343619ee620ec3e783ed063e4a9a1a1c707107629c2193c4c110923ba2187c15f089e0d8217ed247048f126425d840280e7227c03940ef888e417a039c89b00e603b4156819f181901ce076821d099e12a403991731ca64984a37949d14a64a04a51878f23961fac12787cf09261044062407381da010c12382c500e6099c79d40738086091c07680ef11360b1479d873104fe1ccc35e82c50aba03e41ab87af0952133c10e8c250c4a13c45fa8ecb0eb2142c6da8a01023201cc48b830b061e0f5a162c86301dd091e076835d0f8108a64488816834b224443040ed81da0694143822904c21a82114c0ed034a0a1c35080ed034a0a1ca37949d0f1e1c3c10d804304521fac3e687cb113639ac0cd872d1542221437684b7107e188c7744229913603b40d28287181a38dc0d241f791f2254406841a581da069445986a10086226c3798cfb1cd607dc94e8ded098a1d441b38e1311ee4b9447589a51cca08a431281610b4619020fbc19b0e2e1bcc39e877b1356271470984c525ca1e0c6f641a5834a099c130851e834b010c12381a511361bcc6628d2d1aca0f7481a8473094223bc476892b134e1cb494e827f1a66357c31281610c82168467a8d26834b226c0218247034a066c38b8343058a4b940c081f711ee23ac193874307fa1e62162c8cd0929069602182471136343c6ea87430192128447488ef1262) (q (ReplayFast.packedGroup 6 0x4fdc4cf87f9051a0a640448fdb0c5d02ce385828d05d202ca066c72d022e03320dfc4850902135c385858f0e5a184c2fa899f159610bc17e81bf0c3a51b218cc96d11d625ac49892450e5a184c9fb899f020637ec20082db0e3630d4396858f09ae1c2c216828d020611cc24783b51ae5040e385828d02050bf63f087e501650aee06b93ca850321dc43c878f0201040e5928411117d01ee309872d0b1e135c38593f70bea0a34216842b085201ec1da80d70205062622a8a46822734fc5198d628207184c2068188819b1ffc1c4407d91263a8201acb93006a13842cc8047113a375c6b4849908aa3cfc68986fb04ca1d0c475896d048e38040898103032a190483b8698806b2e4c2708599008e076401a8a8d00fa227471484e10b32011c72581991bae126412f929d25ca380474a824720ee25bc78a8d12806b2e4c2708599008e097c11e84d709c21cb401a810111121d6c3ae81df16f901f62708ee109c2166402381d907720aec2338447097a097c10c80cd0df617ec79882d9253a01f41c28db2819b0aec1dc84e10b32011c12f82fd09b6227456b8d130e6e086c25a946f293a194474d87650f1e20cc75d828101990c0e146888885fb111c1dc889d04be375c70082fd04be086456b916300f90b8e25a9060857712f42708599008e0aec37d87c503fa2e4a15dc2bb17250b661bf83771bad0aee15d889d28de344a15dc89d0202344c3c7949c852b25ac922836703fb227478641fba8a24b4c12641c78daa2f120c9ce371049011e023812d9d16227472e410f800a0e0c07082d90605011e02380d590fa3b8203ece011bae38a42838e4a808f011c18f81c71cde519c6f5819f1a92043c71881931b220a9418c84651ee6398c03e80951cd20adc3ac85ad1cad025642483cc80fb3dcc7318d9128ce37ac41f834f079a39a40ab812d01be035404a81b3012601f2096c2bb10a607f436d828f052a20e425982e3095611f453781fb025a05ba1e6c443034e514494580d0863338c46c884431bd60a941e6875b05720c648d789f50f861e2c3d943d3a74a2be20c9c047063e071c7379467033e3524396810f1c6238dc67c87e30fce064c70883cd0876142c00d83d28a171cb4690888487a738dc67c9467033e35243f187e71cda364421d8deb06fa0a948d291bd22120c7442490451cd216040fd83d2887739b46f58d9106fa0a941a7828f0a72442473491a5034e0c74867904503f6089484843cd9c6236442218deb054a0a2c18c82b727d239a41a5c84923dd0c666c88443236646bc424834b0f850a2e66e8539235d064e7188d91088639b4a338deb06fa0a943f3819f1a920ee41d384650afa064c145831d1c2e4fa48e2428b9c62364422194671bd60a941dc84650afa38dc67c828b02b2089493c9042851738dc67c8e311b22110c1d382051cc61c1c24f84b328ae0f32102c49f1f7d064e6c884431cda0df415284c50e5a2504498894d15aa11ec3f68ec08323127c8eb88311fa1043e087872d03261f5c15d819108ba08120c8c4b3021e064c3eb82bb0516398c71b8cf91c2206440da8311a5be39a20c8c4b30fae0aec1458e630b4a169c0c8428b8e0e181a0dad1d7287215da0c8ce111b221134060872d09ae33e4259863902ce20c40da810110ea1e943c48795032242720dac1b51b1e32444449413011647620dad1ed23b64794723937c83271cb408784d70966064c22e83ad036a52ec577820585160eb425988550166027421d41b5836a0a2a0c9ce3719f212cc70882050182064c2858e6d23ae23bc4768995134e05f42bb8e571cd2215c3ac419389ae12cc3f187e7063a0c440c94205821e12cc71b8319040a142e731870710f6104415dc2e50fa908167088d91089a33e4259863902ce20c4285869f1922064495d90a2832318e46c884d7032207ec4648209040a0aec195848d085e504c526469fa14a0824917450ba3e247a464892ba86331f9c08041c79cde4a7473784491cde39b46e087db1bd6071c18c8cf90df61bbc2509471125a22dc117815912d224944d7894d0e5a38c434f8e690a160dbc731817d1cae185c29e86af0eb2027c3dc8a3f0e961a54057469f95f2514439c41c79b8239b46f583790fb6135c555882525be352467c86ef1cd2131437d84a1016e1c6ca38872d02022a84492892d11121d743f68931135e22dc41f936b045e08fc0ac92631cc61c1c20881c70f2219bc31186788893067c6a4434b8eb239a218cce312502294ca359497018205647318e111f7220c424e83a728d251c20bfc1390105011e023889d1d4205fc14bc19f1ad105fe71b8d131d42096c396817f1c961cdc74d836f0fee205c74a417f9c6e344c750825b25be112474d410f89b60e4c17084b30632043c009817f256e0a5c15a87fb06950aae34f86dd055621e22c0c0c1044a16043e1909080fb044403e45818c2e027c357853d0eb2160442987d28eb3185c04f86af0a7a50443ac46779afe382423286768c373b2c08045ad8ed61f0c28891b487a70f9c1e98209037a1b7434f8da10a86171a145c4d7256a0a2c30d888c808f0c7c44e8ea1253a375c7008377033e35a425e80471a26096c29f843f006a392a023cdd71c020ddc0cf8d690e1e294c92c946b02b238a474a8831008e392c5a48941129a2be412a8e9a808f4a04529838d0222) (ReplayFast.packedGroup 6 0x1cb40ec80470c262fbc67c84c506f21c2c70884d7012e398c1cd8d9101de121434980a10b1e1484a36864b09e103be3858b251a8639cc93f40a185fa222204bcf9d09ce23a473489310b0e0ad43f6864280fb01f478c809700fa3c7204bc88f014204fc1ca80ef00fa048c6598e4d033211140a48ab11a2a128483b8e970026025c28c41499c9a11141ca8e8d0fb6004c2828d1509421d0c19286fb019241dc4778e9d1d2e26543838f730c5a3d643cd87eb0b1652a42d786a70c0639fa09fc88f00fa028409180ef0f3245f47018e4d0332111409f8ab11a2a128483b92e51d2d04fe22281991d1a02dc68a870f0cd2294c3df8e9702b204441fe8a431d3a1c442a28871068251ba091c0a101de366c44780a101de116c1d684cb095201f46598e0306f20b6c77981231a2a128405b8e8d0e1604fc474892502d23a5c41d8f7307da1f5c9af413f9c064914791836701f63a74461842d0575048e22d821b15620f849408dad1d1a260c22b8f6c8227175c35140ef801e028601a807d1db500de7378deb016e3974393870b0b1e087c15d80fb15da24e401b407d806a01f40778dc11a5631cc14384d119ae4b946e78161014236ec260819907fa374c3948889107e111498240a1a5ca0a1c6398d2b08b64b7c35e8dd3014235c40cd845721ad03be03e80ef02460a1c972813f18aa330c6ae816902c223b447281130e520be46ac80b7253a34c209fc07d024603bc09f814909a21ca4444883f291e1fb417c92e5050e4a740a884a1036e02dc33681b11bf506de71e8e8303630664222907682a333bc6708ccf03321bca0a4c12304e6048c077807d02831344257872d28fa046444487f510ea27d43f5413fa5ca0edc6458ca70e160bd43e5412381de01f401a8d49027e37ac09180cd1cb9048e01a87db024600d464a8e31151a050473481cb0e522a3426d87ff101a076c361846b23cd0506387819909820ff446f92f5064e398c47b81590da6188c36389591076264433780c11ec504fe01a8d49192a03bc718819900fa1cb409f82e91cd207441fe83271cc6188c7878692827f00d464a8e310332130472e80b719f22a340878e690396398c37b8a5302b2290c0f886cd11c62694a4a949c821f0ff49728e6281df01f425783ad01de116c14392df068606dc0508395084a04fc0a48019001a1962077c10f006a352464a807d095e033417480ef1bd639a467c84c506ce23dc4758169020e398a087c0351cba1f6c01a80ef19f21bbc2508743016e23bc6f5892b021e3642077c07d095e1c3c14040e5885a3e440e7407d80fa00d40a080ef001e32546a48e31086e06640728cf902be119c81e83ba81cb1c2c0724141806a03bc03e80350282003c64a8d4902be05440668dea82a31c2c262872d0b1e184c22792f51cd2161c42b82b5043e04442f780d70e9e0ed419c92e703790506007803500fa1c2c67c80e5843612d4072841b0e5a163c30981e30b9a1bb41f4815080fb00d403e80e1801e370203ec07d006a0384077c00f1c21038600782231cba1f6c377874311de24ac0708d9080fb00d403e80ef05ba51bca4e878f0fd651bc3e6949d0f1e1c3c10d872d110a0a4c7ae40ef806a01f4061c70f096a0a0203ec00f19f100d644e803500f901ee10b84b909320e9c0af8357107e2ca41e7894f12a21b2c475894312be0bc41134035913a00d474580cd1726227401a8e8b1bae380416c807b1c960a5c5f78d1304b60b6c25d8499087e091c4b5924507fe237c07d82b51d3501ee44e80351d161c2c03d8d690282227403d8d69043a38046eb80351d161c2c2708f3f0e6203bc5558cb11a26099422a80c3048d01ee5c9889d1bae380425d807b1962097c22a8295048d01ee44e8dd71c020b6c16c8499006a3a2c3858bef1a26096c0df84af082e117474a86f900f623a4492822b02b20f1443c8283036101ee44e81bf0b3e3a6c38d845d075a12bc01a8e8b17de344c12d84d71bae380416d82d90976491403d8f22837f227401a8e8b1c020b646eb8bef1a26096c25d84991c523edc44e80351d16375c70082d917de344c71492df1d361c6c12d84d705b612ec4b5896d248a3474475824901f63e740ca81bf0631041e7b9883b164a0bf4083407b849203ec0ca807a83830454397861327ee08e49b9414189aa0454397824f0b1e184c2fc81c503824dcc06b823915e903be2578ac50e1608742c886ed095e04540e48613059617e4a1982b125da09bc1cd8140818725b44758b2b12de239426a8115049e06540e281c101ae030c0778e208763184c385840d02010bfe257828d10f21ae495a41af843a1c2c2c78365022a1cbc30982ff15ca4fdc23f86ed035e1a241658636870b163c1c240b38e1611741d68a71095e136c41c80b2868f15dca3082048547135c49889af068e0a8c2128bab256906c63eb8f82828722342f9885505fa14842a441178c26045c1cd81bf0362050a1c4c5cf0ba2149c2c980248187184c06192ec870b087c15dc7270c26230c9b982390a8a0aea1a7c34f0fc21f943ab828f106a0ec21a7c70b1b42242c3b188390ff60bb2174c7290e16163c30982b5043e044406b93cb081a1f844038768856b1ca4385858f0c264fdc9b9821f133e151406b840d05320a3c3198339206d02ce41a80b302e24ad417482b50139045e592872d0e16))))) (q (q (q (ReplayFast.packedGroup 6 0x634066907b2562339a073c62513665142023c01501420edc0238015072e32f4007409f813e051a050c0e70fd20282087ce370029002e2c6800a818b03144cd4103915a253c2a040e18e321f24425819d11b9034624e894305de22b2066c18d1a1641ea05fca7303a20eea04ac6bd212d01f61c083771aed00de06b8388806b0454127401d82be07c403e8640802b00d400a8e6d017e00540708e4b006e3a8401a8e6d003a03344228dab08863f6470082a51bae0dd4263846109524b9427a8e95012a3a6c15b91052366034414182d5123a24c44a6847a81a3362441c828a819b007400a80371d42375c01a8e6d01c2033405f8e4b108a36ac15282db06ea32c42618441047a1c740cc80d112a6255449b88fd08160d1496e87ed01f6096468992e50e1e4a043df8ee5021e04e405540e1806a005473684cb09523d9c00e40cda4ae380205fc35d1ad100de00a8dab1bae00d473682871a261284268801d25ca37c474a8cb106ba115c6b4825920ee06640cd8f0d1c95007600a8035001e39b200ac01524ae005401b801d08c21ba478c8fbd01c2005401b801d08c21ba406687ef1b5a39340598443017e1f0c30b8c3b101246b205fc0b3235e02fc15c8c3b0c261d92066c0e1019a005400e803708c21ba44478e4d0166110c720930f2361033600a801d006e11843748c388187163c2e540bfa3d21f6c4028e8d0c26478a050c70b15e9007600a835d0039014673b88770fc20f54249835105d60f8c1d29050803b005492b8015003a045c066801d022e00dc00a80e1018612a4276888f25ca4b8467f81230142040c05f82a500a21c2c96882f50fca07445398db5219d014600e8117002a038401b80c325ca223c9708123014202fc08182a509da33fc97284a9028204641f788750f0e46e4361861700a1048e1db8c5518f2322c6318ca70e16025417a8caa81871ba40614117806e3b9408b80ab0029045e9408139025600dc00a866915621c3c3df80e105ba043e2fb94a12752151c03c8a7303de4382081cd3f04b233ba070c0150952191401b40cd88f2030e44792e0817f338412c8d308143349412c8cce806f003c00ac0150246028200ac0a103b2011c01b8035002a38c46f580bf014207640238d4901861fb43f78e6f0e5a0ba42c786130bf239a42f980fb0e36069c4248533049a23e4947867c818700d400a8e311b8237ac1bc80bf095e02840ec804717de1c2c00e827107360a9420589351242110c16b807f0186371c8d491a513ce348441c8da081871c2c09e81450b8221e200ac0bf095e02840ec80470e1600d406680c31a92005448387cf252d03366f584af0e161fbc1408e6e818700d46f584c5014207640238bef19f202fc20b8e630df20eb422e8dc105b60de425784a10e1600745388ee11052167c734871b0c4a0a8c49289a324ca05641129491078902fe01a8edb017e033405040bf814207640238037006a3b6c01a8deb1a92370470880a103b2011c05f8e111c620e9c26282db17de33e425082170e161cb42c786131f72030c73480a7056a087c731811101ae059c37c8831040a4bb44a089490a1e1f1c4cb86d50c8d030e1d384c50e36069ca22884915f203ec4a7895526e645dc4da81c6817f4b7c05080351cd2135c0ec804717de33e4396858f0c2602fc73181170222050c08886130b1e1cb438587f50bde040c24286ed0c5e18c406b874e817f06d406083b08143028409280351bd604cc708810f1c6203840508c951b820454572813f1cd202fc0e180c31cba1c2c15d40c39b8233e425086ef01861bec49688b7045e4b94771413f95ca06547378deb0fde1c64425923713ee27e4493928f24c6398c7b98669038233e40618e5c826702840928035021e38c41d38c95086e370424e80e11cde130c43680a11bd60de416d87ef1fc639a439581331cba1c2c5f78cf9042e1b0407d825103860aea099cdc105b60de443687db0612370467c86ef042e236a087c1f5014103860cf80a0818712846cb40a19dc24a7401a80c31b82007464a916d096a06846f5825505b6352464a8e31098245b410c8e690e36028470886691cc602546c840a1893a0e9c05040c3806a325400e80c322d902ce7018e4d054a36b200ac907189e00544c340a19092067451c894f12aa22b44da86d50cf1025e27f9396806f067c0d7401d803a0d7401b407d8b46238201bcee1033e007600e80351b8201f401b84610dd23c6201bc01d006a038200ec037003a01f401a8d4908c21ba478e4037803a01f401b8fd9006a07640238ee101660d3c718810f1cd100de00e807d006e11843748097111e380c6d6867b1c99025e8df803783b200d40238deb06f2184c6c8839b006e38c461d9254806f076402380350c26163ca4b8cf909421c2c257841708ba0eb401b8e6314e239a441c8625012e0a7432b8132812f1be41d683c507da0564414830c806f525c67c859f006d007603e8035012e352469b801d1a620e5409f8d24803b34dc1bc8d25050a1134050845f1a7e0e9c15284bf05aa2474498894d111e102c203801d1ad5025e03e809724ae048a09fc3831152406c88d41239dc203360ec80cd008d03be41881671f3a4a0ca4540a1850a113419a409780fa003c0ec8035008e38445f78cf9014238c404b8ee0814316ac6b78e63014e39a204bc0351bd6) (ReplayFast.packedGroup 6 0xe6c06b84af002e1e7409781070e66035c00b879d025e1c2c26b84af0ce21af40118f43158a21e417e87e101ca221a06bd2e50ce2074439986bd2162066c0d3889f1911008e33887330d7a140c858819b0f39007e0008070802f135c1d684af0ce21ccc2818f2d0e0e3dcc56287cf130e0bac82a8017003e073c06b828d05fa008c20c836081af42ac00386d70ce62b2c88b4093895e00e4000821b0e1e01c4a4e946f107220d404984d7158a260c3e78235055e0f9c17f40938ce21ccc97286bd03a242c40cd8092814301cc1f24093834e04d44508c8880e3226c3b9404f809e098412e8c42809f314c1338cc08073013c01c800100e2196c130825d01261184a4b86e90349024e6218287077901c60008039009e01c42ae8397197a1384049859901da027644d8cac8127157471b80a1025e3282038c051000200e402780710126166427080ed195a31c444a80b7195e0a1c62140939c360ef2038c039009e1c5438580710779013e01c8001009e042c06b825d022202742cc804308c2024c0d2411181ae09742cc8043013a525c780410b8072013c2cc804308c201440858111013a16640219497098a1c5c23084a31a7602ac0d2856506e60b6c05b874309421e4c474884d050649143eb824910f2065436d82b70f0a1f0c1618774822350bc0ff410b809e00e400080d7865202762cc8e1b0085013e04e803901ae37c426883c708c2013a06bc50103761f02027c4a3009d024e0ab817928fe034c06e826d0366024c106409d807204ac00092e50086184c2c7872709461ccc38581171cee21dc10f811102161f943f08835013a035c012854325da378c291828d0d721b0c1558291271904ae01c87c10376010a027c6130b1e055c38581170222042c06b802502de173404c804f041a08541f5848f0d09048e62b8267198900e602880010b76226c3b986bb113e00e208fc4af09f60b4201cc4c5055a4b9473286f1007233ec12e812300860f941b7812b0e86047c451412b8e2e23a44759245138e092c124873d01f6065430087551cb1048e17482ac823f3b2c403881314c5046e415862710820ea43a641178e4e1c2c15a83848073525c01c804280a3014408d81171c3608ca08dc117102a08cc1438273025d045e44f87dc821f00e48d140519136377a000c051033e000204bc89b17e9000604b81ff021e000410e822909ba03e41ab87af022e12945558fcf277e4aa40a98680822f227c08b4097821e000444f8229012e045a087c001021e046644d8c86821f043c02887310002227c09782f9022f226c709410f9e7e0146114800180a213741b2800100a213746f886ba81d7226c67d400180a2067c02880eb021e100c9cb811b09ba4efc0ff84a3043a0dc43b080010dd20a7c0ad83d107e5043e02880eb09ba128c086c39d09ed03ae028889f01d63cfc5e8812f0a2d03ae39884dd073e2f6475980eb021a3cfc52480f5025e40ac17b8c92821b2f641cf873302962924972850281d74efc5ec839f09ba03ac52491190d1e527a075c73109ba0874021827501d6163c38681310dda1a541ab405180a2227c7848776819b21246004051913e1f042578051019a0f743104051895e0874267886309ee13d41ec845b07ba1c2c02840f787ba0f6206ac10d1f01033615382ac817708640cc8331048a0cdc1999362804312f40104035843a137407c8357272e00d49df40b3874e12fc8bb85d4812b0e9c15288df034e3d52010c25f0041011e2409040806b02ec7b04015802a028401a835d006a067c7704035806a00542598095072e011c17087df099a1ef2023c0cd008e076406a8035019a025407b801525ca38dc0238efb01663be496a40b39df63b24762819922fa02cc63e888f108a23e413f8e008167345474b80b302c241dc0f8846f1da6238207bc279002903567688ed6812b005401a8095019a0b841c980f701aa3b8207bc0e30e1e2a24a4e40d5808e07648d18015023e2a342358116812b3b8402381d9019a2a34235810f2346045c01a92e5002a3b2c25980d5222602548948119025a03dc06f81390a6244942d0912081ef44a481680f70655046624482e505e5025602381d9019a045c01a92e5002a3b2c25987e3012a0c5c17990ad090e1dc41f5411783a2171207bc5a7163d02560ca8015019a011c0ec809514e5033601a80150d16033206ac0d5070e38041bd8daa819b033477040d59bd639b41be8d90819b00d430d8014817f1b7c3728303108d00d60078ee1006a519c00a40359dc200d405f8deb1cba043c02380151c6239b467c86fb03b2119c066819f22d903367088cf902be127c1d384bf086e12cc11585ab11d223b4731894d128a1c1c4478a3901ee39bc734882910f61f8c3f3828f019a0efc0ca8640819b35240cc8f3105bd02fe01a80bf008e38240878ce704ca10f433b8ddc817f02fc5c9819f1f8d02fe0878035008e07642338447002a08f412f80bf019a1dfc5c940958e4e1f9c14780950d864c6c34e85430ea50256393853d0d461b9c31982990b2900d606a80351cde37ac2248e11008e07647dd823d098a043c67c91a302be4bd41884035822e011c0ec8fbb002a12cc5c9889d09ae1cb496f82811c5235a444487070e1e342c01a841f031a025208bc047002a12cc5c9889d03fa0a0471481890e0e1c3c68540cd83b2)) (q (ReplayFast.packedGroup 6 0xdc04e40418046117c02b856302fe0104503809304ba27ec01182f50e0e226c159404182fe008c22f80570ac6495c25483b90086022c27b8479091212dc19481a5012a08cc15280b3018645ac73c809901be010404f87c2818702541d3849f0dea1c5c10c82330646030411688e9248a092c15b91031e562002059c3b9233a20bc2b2408b808605fc011845f00ae158c92b84a907720dcc1cb919d01160ca40d285650432127c04a84c1046602861d382851e4e0ee416d88d7290a0ae43eb87a4812b216c44a8ac68117008c25483b9072e4674276804302fe117c02b925705ea33fc383808b012a226c6fe85ab1bcd025644d878111ae03bc721408b905a226c56b88d719b1010e0bf802308be015c2b1804308f20ca412e81a480871cec011845f00ae158c1dc839700860ca42b2825d050a059c0d24043804612a41dc8397233a13b41b9845f00ae158c92b8037103233fca4787ed008620b412e889b02ad010e045825d11362b5c66c8043054a0a147a9408b8a3e02843c682170809015e011925709520ee401b83bd09a211e4143819f19fe0e5c8ce805700e20974039808b012a235c053c89b1b4d025601b889b1bfd022e01b867480e700dc3334071806e19fa02bc0370cb5008e156889f004600dc44d805710de00e2011c0370b7a4b7c03980950166022c0388717014e008c44d88a507be2bc2053c0b300e6025401b85bd25be226c4528af10b56029c0b7408b80e61c2c1dc80370b7a0d5c42980c503ba21cc6c7808b018503163f287e1051d02ce5f78072812b00dc2de8bef113622940d0866502a101ce01b85bd25be1ca40bc866500e6064c44d88a515e216ac0b787070c5a206c35481d510ee20cc09f825680e701c40bc825d032603aa02ec4df0189010e24e8130806f1ccc01b804324ae050202bc89f1c25010e94e80379136015c0c081a500860f6406b8229006e1bd43d5875106ba0ca202bc04301ae00dc0c080571136060401b80430ce20b1402e86f5024601cc04a875103361b246bc4095806e010c33882c50302017409184e711a232a2039cc5700e6349c3d1815f032e1c2c476878d22b22514292405780ae0462044c89b19d10176346805784e604ba021c89b006e511c02181810ce2069442e8ac700ba0004194825d00ad01760218ac70302069402e832904ba35ba02ec35d006d010e01b9447006e010c1ae84d11be2060467f805d011234cc6f38d6f00a102262688df1012a09e404440959a72382c6c08443034e237c42481f6811313446f884a9233a02246b784e711a2390a044cd271a5a235c6a0405d99c633a46688ad7012a3312021c03709a237c4021821704ba0d746938d331a72127c25484791a760e5c67f8d410f1a467425f83a7054a212416d82851ea6040a021c03709a237c40c08ce319d20d7466284a908f234ec1cb8ad70166336201bc89b113e010c02e80d703021c4c3998c971c2633ec6f6812f0dea1dec3a881890bfe352c7198141043a1c2c0c08cfb0e620d5c07c80d510aa0bf4273887302de022401b86310fa10686989826704d633ea02ec89f11361ccc02e814082031204715405d835e38cc0c08cfb00861c4c26b872d020222243ad875d0366384c273816f07b62d4417e87911cbe01740a58e590342370a0d9c45d075a12bc34b88391e4106be02181af1a96237c47c928f034e1c4c42492631ade1f640b74043830206cc450889904d2098c021819f1a2d06ce0c081b304ba03aa0d9c071035f1ccc0cf8140812b10d4262809483431bd43db41919086212471a4189833a1a820c0c18115620a1c0bf80f683032fbc0bc817f97de064a039cc5700e6356a0bcc3e500e6008a0b7c89b1cc9059e94082e302fd055e69986651bfd0546111825d0085052e2598707050104461d3811082471ff409140378e0a00da0a4c71928f5051e30c8cb6828b07640c0414386b64e5a0a0c2ad1dc102fe24280be81af0ee406b4039877200e2039c59900e504be0ec812e827f090c43c413d843a0d8a09cc48d083904ce2b586b4815f02bc442413185b60dd408b412b893a0a14095412d9322269457b412b886a409a08bc3a7086a4f42059c219034e12fc1d387130872212405984090daa0f02088c4351ea1043e06483a708720642085c843109233ca02ac3a708720d1a021ccc504d2352a00fc3b909a21ba42308f8b01ae495c02a40178772005c021801f281a008a00fc10b003e010e08783b9002e12bc07b8043075a3dac26d80bf27b2008c438812e8087043c07b80430772005c088887105ba234a088c12f253a0f62087c3b9002e1ccc25792e525a21c2c3f081f302160ab41a787fb0d7a3cd43d49144821712bc1dc801724624a743e0410790863632072c2d3224d035e01c80510002005c06b80e507b103b60d38b7481cb03b426880e504ba035c7c5868c81db035c01140e5904e035e31580e509a2099c13086710e660fd467f92e51f16074406b8c370d7a239c65c40e584d609843998629021e01cc6a240178072000400b80e507b2134425192e51ece209c44d8c8d07fa32a2072c0170946191400080390ce2074400b80e503361ccc972859c81cb0fd497286710e661af40e890b101af0674050c89b1a81024e44d8d26802f005c011c89f0a2d005e00b801f832e028200bc2ad0002024c01c8051003e) (q (ReplayFast.packedGroup 6 0x2e2c12c84f3177905be09184e102d22e2c73d8665260d05a6091826504be2e8c5de84ad1fae023c9cb82cd277d054e46f84710982048c73d8b8b0332091407d87030e4652741b7815b015e2214348859a82130b043928703071a05dc08489de826b099424d8a7e806f066412f80370af225ac36888b081eb05bc02884a320420e541c884ef01ea1f5c968815281eb0e541c8810301d613bc21884cd000a05e4414805108c2116c1ea83e701be4f647c580ef25ca20e4249811d06a61be40b080f513c604d4476817b02d104d64d388b524ca21ac23882ed026903d6077810325a2048407a80c9204905ee0928aa482f301441ca812308c20e4408184ef1dca21d443b80ef0e16048407a8d51019240bc4478aa51ee2022a0b7c01500b9059e2c786110e420f0c11c85f882af1bfca364153857a048408187db0245054640e93b68297048c447828701150516091888f01150506a4b800e827f219c003413ba3b246d416391c8821718b4380871f0be2077440d86ed0f9a075414781e5014a1ec43c1407d82162a045fa4001800201f209cc001063d04d60008b18826300045fe412f800236ca091c001185d04860008c1c823b0004611411980023572086c0011775042e0008e28820b0004659410380022f8a07bc0011ae103be0008ba081d700045e940df80022e2206bc001182903563cb927a819f0874154906d0b66182a066c4570399030e30a937e816711442208bf8814f0df41bd8c0c814301bc2a4409d831a0eca047c703118900560008014811b000454080148113005c2388c03011217b2038c71f009f1ab427c400f802e11c40278001001e00b2027c71f0e064f1a016c057004b1c0c00b93c908e1005ea4b804f013a023400b827b0139005e0168017013a1c0c338821b096a51ac529928106b212440b68f7701721c8437689230c6e166c3af881f011e0eaa00bc025002e02cc01280a6805b00b404e4025813a013c01284a7099a486c27a820928b1009604e87030ce20094038817b0d664a7ca0a85370e921d14370866b270216fc3ca80491eee33b429681d70ade083a038c671004a01c442e80a1293a32440f784650185028609a888f0141030e21c834a814304d444e8e34804b013c04e84d30e06086c25a946b14a6528ca4e946f02da1e3c41e83b5256e0b841738483004a19349dd8e54811b486c0b68177099a08dc15e91d51aa6503454289d30c99005e04e804f0ce2086c258808d0ace0afc00c8016813b00045f980010142027402b84a7046e00c42188bfd18462f4c5f183a7050a12744248831079622e443540a1809e503402b409da542015a038d29d009d015e00080711815013e027809d1cf609ec02b404f8142013a059ce15111e384a027c09d1cf6013c5f680a791262fda050c09d007339ec01c409f899e047204ec04f292e02660008bf2812f00045dd83fd17f9024ea278253011311fc509404f8112013c0498095928e0162049c04f03562092044c001009e3cfc61880891126302a044d4a3024101ce42180cc80bb00045f4404f809e01cc4498a53096a3f5c27083b904360224a4e946f00720172044c4b5081e22746194073809e01c6000889d185d013e027827b00e1013e02780710772015a038c04f00020ee4007404f809e223c606404f809e01c404492890e1a414c0b682370ce2086c039808b800230c2044d23f094e134408640718002013c3868671043612d40388e6f28d63f5c529816d000239bc039c58f0e421844376860f020901c61448022809f013c1dc805100af294c0b694a3293a1c3c11b936913a62e0c1b640518002003a027c02328de1f5c1dc946b2502294c06081590072399c7308e71005a189437b8e5b02fa14345604039a8d65274a37878f0e1e086c3918b9b1922363c41e81df25ce176405240238002302a00fc47f04a5005e06791790ffe005a000c0010071005e09c83548003013c0118001003e386c00b4035984a07ec5ff40018046128c01a8f710001008e01a8023012d00d601a804f80461f0201bc433006d01060858584806b00d401cc0230d7500d61dc802309a200e410e835701f21ebc9df939702a612a43748479006a124c1a881ff2572245a01cc04f0072505c0284039809e505c01186d90082013c01180390ab90106011804f1e76008c2ae814b00810146011857a809f4a7401186ce808730942d58bfe8083008c44d84e7184900e6011889b1ade2ffa01bc4971ec9008e01b8023007201041148041004600dc02880390232013c14381bb025d00e601c83950085014601184d1008237c425486e9250a11e414392571a7602240008cff009e0bd438587ad00ae0974028889b1b010146011804109520e5c8ce925700a234ec59b820b0276441c8a082a50c0a382a02bc89b1a71013e02080371136389a021cf8500710106011804f008227ec07b83d91562065c22581a50aca010c37a82670c1a0252020c0410dd2008a027c023095201041dc8d3b02fe4d6437480ab24ae13d404a89fb065206941b98397046612dc10c825d093e4674050856480830ee401b8431008211a402189fb25be029a021c0230952010c07b83d91562065c38581a50aca21dc24f87a302be0a14414906a8087008c01b92df050e0b140278071008605143d1815f032e1c2c476807322b22514414803c8087) (ReplayFast.packedGroup 6 0x1ee00a814480cf223c0054065833e008a027c0150045006e196801a809b11543844043800e00f62d48849020d00de2108922806b186400a4021882a3dec0104029948a00a42a9854d200d00a6800855123f10086a1f852b249e00a200ec08d001700940078c330246002c5de867105520072007c00b177a048c79f8ba309ba1df403e80250ce20aa4606800f184a139c02a826500410096091800b177a00940678c0c804b002c5de847103922ffc09187010e4a08742708035171600dc5d184d929463cfc9408c33108a0094056869b01722f641cf86850dda1a548e7402582461c04238800b177a072401a8b8b006e2e8c52992811e7e528c01284e1001e1c941288369167e04f406580b1182e273c18081730c6a17a423386a301aa062a01bc49b004a003c612800b177a099483b8893032a4efc619403580162ef40e481230e02003c61286ad0cca06e4601838f1eb604f459d8c1f182e013406a8511240d00960058bbd024610fc22a802197fe4bdc5c5401d91263032007c00f02461c0400584e31779003e091800b177a1c9435986a5171611c400e800f032a06740328bfe803b048c0058bbd0d4a0aa460686b3171609940938ba2801f048c3598b8b00162ef435282a9181a11542388725001e2ffc26a89cb1746224c61988890efa20fc03e801d0d8a1902007c1230d4a11c40058bbd001e2e8c79f85b71865003e09186b31716002c5de86a50552303422a8701112630cc3b792e517ca01ec03e400b824600845c58025006e11c40108b8b0246003c005944723aa2ffc414803517ca2f541e9812a806b003c091806d186621b40108b8b288e2ffc01b84710016127c01a940d17aa2fac21a92750676045c19f8110806f048c0108071171500d60108b8b024600d4012c025174500d600780211716002c01a8c250b56511c5ff403580422e2c09186fd0d6600d4a268c32806b00845c5800f10fa00d42388843000e511c42e40359aae048a007cc0d006a00dc23880211716002c1dc823d0246003c5d1930725be042c021403782461c8c0108b8b001608f400b8ba3260e139c61287010a3900860ec800b0772048c01e8c0d04be111c05d802100ce119c35280370139008605d8bff0332002c1d380a3007a3034223825f097a125c0ec8219047a11c40e88e1d0042013c78888f7096603445f240bb8016028c01e8c0d088e097c25e80bb25ea11c205dc03d181a224c96f8c3280cf0f240914037896a002c01e8c0d088e097c25e84970246019c6128163112630cc2f1840f02ee2fac5ff8a43006e0e9c36880ba80cf00f46068035096a013c2388123007a303400585e3293a103c0ee8beb10662ffc01b815325dd013e01e8c0d0016048c70e88f912a22be44498bff081e30ca01ec04f08e2002c0cd803d089e048c0368c330992076411e80a325ea019c12c8bff10ba07445d1812701d9028e0ac815f14a62e8a033c4a90246132c27b837317aa002c0278471089e01b461984c90e0239dc3eb91d510524bd412c8ba31fde1e84060847517c900f609191d50e0239dc3c7882900da30cc25483b9184a03840b18bff099613dc41e8bd50292208400289b10926250c185803d17c9013e09191d50e0239dc3c781d900160ee438f804f04b215d46ab8ba31b1e20f46488851115e077c3198112809f048c38f91d50e0239dc3c781d900160ee40278ba324363fbc0b586e30aea528c6ab86ab192221440c78c1701461eec2eb8fc8809f002c0918181089e057c24f81230e3e47543808e770f1e12a41dc86391f3a41dc6c7883d192223b40ca80670c66239434e86ab17aa033460b400b824601f409a8c330e3a1324005804f181a039c5ff91d5107603f46128ba307fa11c40388b8b02c20c1a07ec1230016039c5ff804f181a01f438081351866132438e925924362e2c0ac830681cf013c60683f500f9013e09a8035912630ca005c07d047a048c00584e104be05f2005c123181a475460680350246002c38f81351866132438e807d07ea2ffc42288810fda1c0473b84f90aea1ab45c582591746086c7f78ee52946251c0558f570ba6165c2b085fc806b048c005871f105201f44fc88b507ea2ffc01a8ba304b2013c5c54035826a30cc422812300fa1c0c92c8b8b088a21aa005c135186611c4421882909921c7403e823d07ea2ffc5dc885d1076309401a814913624a3c4da89a513f2046c440800b1716074412c844517463b9486c400b8c4a01f41fa8bff026a30cc38e886d0432048c5188e7b1be22e8c26686f917d64994073863f01fa03fc3f987f102ca057428a800a826b01f411e812302fe04d40b78169181a29ac1fa815082d3048c2708168826b048c03e81351716386c60684bd1cf62e8c0bf8701095e178c43c883b106a103c6128bff07fa10fc23886ad02a62f945ec853f02f1054e1b785c6826b01f409181d9026a2e8c38181ad095a303422a81770efa178ca37840f090e2fac5ff815311f24914472896b03e2091c0ac8be504760c8423583ea82ef048c0cc840f17fd04d60bb813503324b7c5ff413582ee048c09a806d181904d609181350303355c612417782fe01f4238817717fe0ff441d8c2482ef05dc03e417f824605ec03e416982d205f69838e7b171505ee3808a3c82f30e3c60f41778442048a0b7c12302de30340d68e1b1746)))) (q (q (ReplayFast.packedGroup 6 0x8c09c80bf01c6049405e80018002013a05ec0e326ee0374092809f0e0602d405e84631fce00ec0778734817f008c09c809f00a200fc06184b10ab202fc22887348187027c02c40bd825204dc9b3944f03f248f2011c08d01b2027c0118059824a2f62022c10b025d008e06c801500d201140118703142608c401f8139013e11b400a80d9013e04c48cd8058808b036400a8069007e1c0c3928139013e4d9c31d89df008a48f424883991eee33b423181d321d21a940354093813e040a034c7030e4a024a011c069002a1c0c392874527ea053405e802313bd02f67eb847f0e4a1c0c4ef93f5043a09f405e89e880471c0c3928745030a030c2f285e100461afa035d1c303da3fda034c059002900fe034806b007e3ab49fa40698e4a513c129806908fe3ac2098c13103da07a47f041319fea079c84940d9802a50642588045019a027c91f802d027202cc09e88f101b203a4381923d04fa13743928131048203b42358ff500ba470c355885d00e6471a066c8f101b203a42588703247a09f426e9419013e033209ed419013e090427480a6826b027c2354131825200fc128412f825e480a02dc5d70ac2016a097d211021a403a085c12f02160444801412fa3f6044c804412d88da4642095d0e503c2452a093d13102264502029c0530029048622e820c823348840899016821f4864905810d20310206040803d1fa5031606285b0820f4504898810b226d04161eb801481ff0f5c0824017802e11c207bd0050216402a06bd2052426043480840af815e3fa2064c37317b22b6c4bc8d18818b21244218e4e815f44c40869136803b227400e40a584f60052042c05700ab04846af811900da223c6b0403b94a2467c9bc40398072301414d8050807300e4238803b096a12bc2598b9917da0cbc5ed403b8dee014401c84710c4a035c13b840f09ba2fe45d8945113622e6c4d2861500ae18fa01cc05500a21c0439192df17f200ec5cc80391e7e51bc2a58b81010a002c5d8878f09b606640628c0506de029440e88830b8e02bc5ec839f0d061a5486940a586de4b7c2f887010e46029414c80ff25ce119c2ec85e70d564e6406591e2818b0a24028403b80a24b7c5fc87010e4600ec0cb8bdb09421d149e486631702041c5d8403b80a24b7c02a87010e46301401d835717621d1402887010c721ab43558139010a187c02b816104b2448459e907c8077014496f8bf900aa1c0431c881d018a00ec43c883909662fb40878bda818b207442980510be21c04391831b0dda1a0c3a2405580a21c04391887301ee527443b8bed173211fc259888917b6015423892df018a2fe40878c0480ab0144380887709662f6c391847f111252745cc80f717da21cc0da805501922fe417e8c0481af20a441880f717d9003e02b800f01ae2622091c4a51a7503f69df80f906ae4e5c07e85ea8243351c44e8d5e823f005410593cc80e301c400a40e781ce2eda08ec25b1791046e3a48014814f2f240538be6822f02ec93d400f8aae003a08ac513001d044e2a9800e82231544007410d8a9e003a085c54d001d042629a800e804312bc010410784b206c206fc57101bd006e853801a82070764434406582da042202fc05f00c903fe0ad80f681fb1a542e440f782f6005207ac38f002903be223843d1af50006000812f06f603da076c08d074103ae12c815f03320c3c3628f8c807721e401d887281cf2e7c12d8c0681c32e9412d8c0e81bf04e435992ca81af1bdc09640d58f4e4f7425985c7103e21da068c455119503365e4889317ad025e04b8bb104b22e62065c603001d02c6058870100a1022e213800e802b0054028407380e611c2026c04d08ae114c2218c88809b013453d40858826157a02ec085001d00a62c18029001d015e288800e80a3015c04584cb00a2116c02e84ad09e9022e0a2805d0e1e04c40288057013e49649728819021a037c08e8471019a0ff2007c00f011638bca46408b811601b406580671831032e540808a801f22740658893001e3062065c0cb112603845cd8e808197186407040bf808a118c7f34099874209041d1402da83200b204bc25f04ca2e3a027c09f009d022e00a80d680bb025c02b808b01de032c0a2872905f2048402e80d10205017602b8097013201440a284d10e5222244278853291e1fb405f81311d96171c6da817111b203ac48b805d07aa3902028c05100ad026604b92df0289025e0a28057012e01442188a5700ad025e02b847101160354073809925ca04741fa809681cf11c404580ef01aa043402b84a91ade04c469d80e7069a037a045c0d5123e2a94065888f011613446f8805081cf017407a922681ab035402b40e1913a032a06ac0d500a24b94230845b0262032c075888f01164a141ab84a9099e13dc0a184eb277e03d41528acd237103562678bac81a302dc94e805c819b08f40ec814b154902f605e81a88197005400540bb8ebe13f2058c7010029028e12c849480fb1bfc2c78df480cb1e7c9d540238046019405185f70c3201f2056c88f0039028e032811500fb1374267807b801622744478c0e80cb1cac129802328521c0410e85db0dd6008a012c87710f201843434023802a19c40328023113a0092032c05100f6005403e8065013b2274005407d802a01f403d929d0d9d01f603d807d06de047a03ec7e70afd) (q (ReplayFast.packedGroup 6 0x46f487383f9028900ee02088670691009642e8a5f007a00ec9054003811a016c09b809d017e01c4230845f0f86000c27684ef073a02c403680e5061601540124049814a0142001c07100ba04dc02480c300fe02743e1811f08be118404680bf00e24b2407980e5250e363c648878f004e122c03192e70bae022c005807300050126024807100bb01b4506404988be023403892c900e604dc04e87c3023e02fc03881d900d6012407b8fd30166003200bc071011a005a02dc4cd026e02fca068df1014a033202ac85d010100de2408ec6805f087407e4011a2823fa40889136801b01dc08680f1287e00bc008800d006d014e0938fe88093489480c8111243100be2dc8b5e8057000435f40239fca0192000c023017e02f402980a90002012402d802f00564e5c9df80f906ae036c02e940300a901767e280ec80ab24cc0a88bc8805700bc05f805300560154000405b8002027c02d92a301c5016e05e805300020c1401580bf00ab042c04b402b80920304029800108e2008c05f80bd015202bc1828fe9024e3d1c02c90b3005601740cd8ba6805f2344000c0bf020a00040298066800300bc0298001174a099412c8c0f019e2efa000c053005e00045df825f181e040c33080f2807f2e9412c8bbe805f014c05f80c1017a00bc02a800708e200fc02e80fe80ab00bc01180bf017a014c05480c1013e045c05787b522d22164411866f024e02cc01180bd017e014c05480af013e3d1c02d402f817e02f4029853a8047197407980230186192c32e809f0ada050c43b8791090a12cc88e86ec8047192c32e8053013e008c0a188770b721214376809b00f5008e05f802325ca11b2011c0bf009202f40298023005e01448f14049817a1f0a022c09d0f85005602a805f002a011403c92cb18ba01240344079813e0154032405f80aa005480b92210222485a02ac0150f8648a406a809318d6050a015c0930271005600a87c324520154015901680b301fc02c402b80fe52ec015805980f2035c08981d9029900ae09580350a1e00ac2f0804d0272457c05f808480ab1f0c08c8014809703ec11f915f00aa015c046804c805701dc049946c802b52ec01580f5012600542c780b300ee1554210810c805752ec02f85d702b200ac3cd80ef259648a2015d4bb02ae4abc2f085df0b8618f402c804b02aa00aa0acc7c32411017e05880648057465c8349233237648d4851805f249a00aa0abc0910166175c95f41558166175c32941138166175c376410d80d201f4024852f0ebe1d6c324863681ef04e405f80b90c79035e03f80c32722175c04986ed027202fc99340d582aa4822009c5730b11000e06b83731022202c009800301aa1f0c90540d581aa1f0c90c40d5821a405480e901900fe030c04985d901aa1bb206bc0d701ee044c08891fc82ab485c086901682a705540a991d082ab054c405923282a7200c40891d282a302bc274808a8297005c0398efd0295013e86e9065240208fc0278054829b05542f085dd25b104765c89303023903fe42180fe812f025c4ec414b9086038208ec11d1a3d02168a58ceb010a48220a4c0e7009a015c9034147809e039a0a2cbfb00ae024c02640e181c22efa00ac1570029050e84180148047008c00a413d8a12005209bd3cd0029037e06f8014826b517400a407d80fa0052067c0cf002904c62a58014825f059c00a412d8aea0052094c4f9002904961c5801482172d6400a4103a4360052079d1d5002903be863801481d32e6c00a40e5857a0052071c95d002903766ab801481b34da400a40d38c9e0052066c36d0029032e9b6801480db01b400a40c38e7e0052060c6a5002902fe3598014817b1ac400a40b98d5a005205ac6ab002902ce3908014813f1bf400a409d8d6e005204dc723002902663928014812b185400a40938c220052047c747002902263a2801480ff1d0400a40778dfe0052035d20b2032044c912406985420052032d37f00290146028804c80b349c40068f5e80a3032c005404f80ae0136028809d180a019c0368c20807f210c5eb403b979a015c5e7403390ba01cc003402d812e04e2011c6fd0d62197c325865d07e1007e32a8fd4801f002c44780512436061c0d68c27184239ec09c8fef01820564381937f0bfe18545eb805d001d0006000803300a20254000c09f0002008c01687250e06022403293f5247a037406981a3003d008e000835f00a1000600a808d0002023c0c181730a3612b47eb8139004600ec02780590c1205d4120803f013e0b3403b804d0826415c882833717860b247f3404d813e01348894059809e008c000808f0306146c2568fd70e06027c10d80bd00d203cc53680b91f11013e01d8023007e000404781830a3612b47eb87030272027c10d80d9017a01a40798a6d00d602e4342403b8002146c09a4023813e0262000c08d00024a040118139013e00ec074846d0126027c6d291128077014401f870300024a040118139013e02d4231803b1eee01a49a8856926ce026c9ab923c8077014404f80cd048202cc01d8315222500069408023013e013c000805100fe2f2402c80bd04822f0c1bf800a817b2f649a8863a80b3027c000928101d2016203fc0c1013e0b3c169807f01d204b203fc2d3059e02d423180e508ee43c2000c04f00fe0dcc94080e3028e0494000404fa502) (ReplayFast.packedGroup 5 0x12c9004015814a483c04e80b9011a11c408480bf201a00a420a919916be14a4041904b002a1de417d8023244a27d41fb8a0b236e106405280bf013a00a429480b9004648944fa808d16be005420a80832332412c17d900d241e11c4084877907ee282c8db842306260832011c0bf013a00a405280912446023490780b908e219cc86e820310ca478a009c201002500367e080bf0172008c006863c8047000c0a080b90b8646dc86e80231f8202fc0739201028e045403e801913e2489200cc4590032327a008c0bf00060504005801101ce227401c402382821f0c0058011004602fc00180e9253a049405280ed113a051c05391c880370cb404d807f0bae177c00d402380e2004c109820f01a6000c238814b245a02ec42e89a108322932010c0a50162187a00dc885108e16d2008c0030021004e0468013253a000c03d4013811a009400d809f00ee008c018809d00fe004c0104031804a006c08f811b042200c4001811f023605040128023023a006c03b809f01da4c842ad80c7027a10540a440238036009403880230236156c8a24031812a52246c2806f1d49008e03b809f013a01fc009802280370094018809b011e156c00d800301da047c893911b09ca029a00dc09b011202fc047855b0196000c076811f02820474005801b264200dc09d8093028d006e08e809b0036054c063836b075e04ec0cb814680630364012800301da047c0388141017e02743e18d850062337c4f080bb261600cc08e800b0276054c097814680671db40054031813a081c05f811f006204042158fa915fe1d9c3ad83c5107a04d2018c025000601c40a08033002300440054025800603b408f807101323bf49df825322be26e423f84890162032c3e180c912f221741fd80c71b06224c6c6402180a2050400181470f864802008c88f01c1000e0388137013a016c04680210022000c01882012486008e01887c31b0a041c05087b10045000e00180ab0042023402d813700e201fc06180250ab6449c01d8123073900ee01d947d259238643fa87af0bb227d424281ea8077217409f4025804a00840018137013a01c400880af0b8634d4055808d00b64a8c1ce8123010e010a008c137017e0274008836b01c900de0498012802304dc05f809d00420764052801080631f0c029401181be004c07b801080430084012c045026d00860388137011a01b4a23807310ba000c01b809d017e009401080a52416002c0268057111e309a012c0f3026e02fc648944700e204dc036885d000602ac06784a901ca023400b805b013a02fc01882b9032e053c18b831d00a2009410082071b0a013c01d91ef2416))) (q (ReplayFast.packedGroup 4 0x23400e8039180e4b9494e8be7014a04e406880dd08e2002c08580e9153200b2005c08d003a00e460392e517da0294026800b002a2e6437d80a3016e2ec40068bda802b023400e8039180e4b945f68f3f02622ec426b8d6f17f1002604680730011004e05880608023005c457400d81621dba004c009011a004c467808d08e1002642e800303a2002404a800d21c5002600181d110ba439c046885d0006074486f80130016004440780088027000c0824007800e034a008c00b08e201cc467880921d500360158007811a02c403280930186011400380b1013a004c05f80b903b204cc0068011043a3bf401780d700e62174087400d815e3d1c02c4007813a1f0c04e8015001a00847a38003017200d4238807f017e006c0898019000e007c0c8889d0189007e00a8f47001a01fc05c80bf013a0084011887910ee1e3c2eb80c300264b9c089801f024220f2011c5c300fe121402380190225006e2ef80c30035008600a8013013a02bc04e80bf0041005600180b9001a00d423880c3002602740088efd277e457c129814b10ba178423f810f00fe027405f836b10f10036006808d013a0122006c09d002602fc05c81d9201a00548a08023244a023404e8003017211c40a5809b067a0032011d14121ba3f043da80190a9201f403a80f720ca) (q (ReplayFast.packedGroup 2 0x39407984a90f1e000c265812907ea13dc5eb8001000a033441e830b0025000e059808d0016001c0678bbf014a000c09c8c010332002407980e5009a04a409680dd004e02d46138057001a2fdc07587c3174a004486d400d811a002c0528007000604e4007803f0f8644c2005c06d000f023400e8c0f000e) (ReplayFast.packedGroup 0 0xad016602340058007014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36171 : (runProg 6 (evenMask 217) (s36171,get4 s36171 0) p36171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h44 h52 h60 h64 h80 h84 h103 h120 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2835 u120 120),(R Z6842 u52 52),(R u1 Z3 1)⟩,⟨Z600,(R Z3978 u8 8),(R Z7742 u52 52),Z600⟩,⟨Z1375,(R Z4848 u8 8),Z1375,Z1375⟩,⟨Z2041,(R Z5577 u120 120),Z2041,Z2041⟩⟩,⟨⟨Z151,Z3237,(R Z7200 u80 80),Z151⟩,⟨(R u113 (R u65 Z876 65) 113),Z4150,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1485 93),Z4980,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2217,(R Z5785 u120 120),Z2217,Z2217⟩⟩,⟨⟨(R Z321 u8 8),Z3471,(R Z7409 u80 80),(R Z321 u8 8)⟩,⟨Z1118,Z4451,Z1118,Z1118⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5152,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6194,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z501,Z3645,(R Z7539 u44 44),Z501⟩,⟨Z1212,(R Z4740 u8 8),Z1212,Z1212⟩,⟨Z1866,(R (R Z5348 u84 84) u120 120),Z1866,Z1866⟩,⟨(R u49 Z2530 49),Z6458,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 Z2928 113),Z6903,(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4012 u8 8),(R Z7803 u52 52),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1404,(R Z4875 u8 8),Z1404,Z1404⟩,⟨(R Z2082 u120 120),Z5633,(R Z2082 u120 120),(R Z2082 u120 120)⟩⟩,⟨⟨(R Z188 u84 84),(R u64 Z3284 64),(R (R Z7272 u44 44) u52 52),(R Z188 u84 84)⟩,⟨Z934,Z4198,Z934,Z934⟩,⟨(R u29 Z1508 29),Z5023,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2240,(R Z5865 u120 120),Z2240,Z2240⟩⟩,⟨⟨(R u103 Z344 103),Z3510,(R Z7434 u80 80),(R u103 Z344 103)⟩,⟨Z1140,Z4527,Z1140,Z1140⟩,⟨Z1749,(R Z5198 u84 84),Z1749,Z1749⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6270 u52 52),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z525,Z3696,Z7567,Z525⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z4763 u8 8),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z1936,(R Z5398 u84 84),Z1936,Z1936⟩,⟨(R u49 Z2589 49),Z6537,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u60 Z3003 60),Z6954,(R u65 Z64 65)⟩,⟨Z731,Z4051,Z731,Z731⟩,⟨Z1421,Z4914,Z1421,Z1421⟩,⟨(R Z2158 u44 44),Z5688,(R Z2158 u44 44),(R Z2158 u44 44)⟩⟩,⟨⟨Z247,Z3353,Z7311,Z247⟩,⟨Z990,(R Z4240 u120 120),Z990,Z990⟩,⟨(R u29 Z1565 29),Z5067,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2293 u124 124),Z6010,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z402,Z3563,(R (R Z7462 u52 52) u80 80),Z402⟩,⟨Z1165,Z4595,Z1165,Z1165⟩,⟨Z1800,(R Z5254 u120 120),Z1800,Z1800⟩,⟨Z2472,(R (R Z6321 u44 44) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z550,Z3741,Z7633,Z550⟩,⟨Z1321,(R (R Z4784 u8 8) u84 84),Z1321,Z1321⟩,⟨Z1966,Z5459,Z1966,Z1966⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6606 u52 52),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3050 u124 124),(R Z7088 u44 44),(R u1 Z101 1)⟩,⟨Z784,Z4103,Z784,Z784⟩,⟨Z1451,(R Z4942 u84 84),Z1451,Z1451⟩,⟨Z2178,Z5724,Z2178,Z2178⟩⟩,⟨⟨Z286,Z3432,(R (R Z7377 u44 44) u52 52),Z286⟩,⟨(R u93 Z1070 93),Z4351,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1606,Z5110,Z1606,Z1606⟩,⟨(R u109 Z2318 109),Z6106,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z472,Z3593,Z7501,Z472⟩,⟨Z1190,(R Z4694 u120 120),Z1190,Z1190⟩,⟨Z1850,Z5297,Z1850,Z1850⟩,⟨(R u113 Z2509 113),(R Z6374 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z570,Z3854,Z7703,Z570⟩,⟨Z1346,(R Z4806 u8 8),Z1346,Z1346⟩,⟨(R u103 Z2010 103),Z5521,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u126 Z2768 126),Z6752,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z2848 64),Z6851,(R u1 Z12 1)⟩,⟨Z607,(R Z3983 u8 8),(R Z7754 u52 52),Z607⟩,⟨Z1383,(R Z4853 u8 8),Z1383,Z1383⟩,⟨(R (R Z2052 u8 8) u39 39),Z5593,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z3260 u125 125) u128 128),Z7207,(R Z163 u8 8)⟩,⟨Z898,Z4156,Z898,Z898⟩,⟨(R u93 Z1490 93),Z4991,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2222,(R Z5803 u120 120),Z2222,Z2222⟩⟩,⟨⟨Z328,Z3491,(R (R Z7417 u52 52) u80 80),Z328⟩,⟨Z1124,Z4471,Z1124,Z1124⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5164,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2362 109),(R Z6206 u44 44),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z506,Z3653,Z7543,Z506⟩,⟨(R Z1222 u8 8),(R Z4746 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1870,(R Z5358 u84 84),Z1870,Z1870⟩,⟨(R u113 Z2550 113),Z6478,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2946,(R Z6932 u80 80),(R u1 Z36 1)⟩,⟨Z693,(R Z4027 u8 8),(R (R Z7818 u44 44) u52 52),Z693⟩,⟨Z1409,(R Z4889 u8 8),Z1409,Z1409⟩,⟨(R u45 Z2095 45),(R Z5643 u120 120),(R u45 Z2095 45),(R u45 Z2095 45)⟩⟩,⟨⟨(R Z192 u84 84),Z3320,(R Z7293 u80 80),(R Z192 u84 84)⟩,⟨Z943,Z4212,Z943,Z943⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5038 u120 120),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2272,Z5966,Z2272,Z2272⟩⟩,⟨⟨Z380,Z3530,(R Z7439 u80 80),Z380⟩,⟨Z1145,Z4536,Z1145,Z1145⟩,⟨Z1759,(R Z5207 u84 84),Z1759,Z1759⟩,⟨(R u109 Z2420 109),(R Z6298 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z533,Z3712,Z7574,Z533⟩,⟨(R u29 Z1267 29),(R Z4769 u8 8),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1945,(R Z5407 u84 84),Z1945,Z1945⟩,⟨(R u113 Z2603 113),(R Z6542 u44 44),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u60 Z3009 60),Z7001,(R u65 Z68 65)⟩,⟨Z747,(R Z4058 u84 84),Z747,Z747⟩,⟨(R u60 Z1426 60),(R Z4921 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2162 u44 44),(R Z5694 u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩⟩,⟨⟨Z267,Z3372,Z7318,Z267⟩,⟨Z995,(R Z4258 u84 84),Z995,Z995⟩,⟨(R u29 Z1569 29),(R Z5073 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2299 45),Z6034,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z406,Z3569,(R (R Z7472 u44 44) u80 80),Z406⟩,⟨Z1171,(R Z4608 u120 120),Z1171,Z1171⟩,⟨Z1815,Z5263,Z1815,Z1815⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6334 u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z557,Z3760,(R Z7646 u52 52),Z557⟩,⟨Z1328,(R (R Z4788 u8 8) u84 84),Z1328,Z1328⟩,⟨Z1970,(R Z5469 u120 120),Z1970,Z1970⟩,⟨(R u49 Z2682 49),(R (R Z6630 u44 44) u52 52),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 (R u60 Z3065 60) 64),(R Z7158 u52 52),(R u65 Z115 65)⟩,⟨Z793,Z4123,Z793,Z793⟩,⟨(R (R Z1463 u84 84) u124 124),Z4955,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2183,Z5738,Z2183,Z2183⟩⟩,⟨⟨Z290,Z3451,Z7390,Z290⟩,⟨(R u93 Z1083 93),Z4379,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u64 Z1626 64),(R Z5123 u120 120),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u109 Z2324 109),Z6122,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z479,Z3613,Z7514,Z479⟩,⟨Z1194,Z4707,Z1194,Z1194⟩,⟨Z1854,(R Z5303 u120 120),Z1854,Z1854⟩,⟨(R u113 Z2513 113),Z6394,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z577,Z3861,(R Z7718 u52 52),Z577⟩,⟨Z1353,(R Z4821 u8 8),Z1353,Z1353⟩,⟨(R u103 Z2016 103),Z5533,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u126 Z2780 126),(R (R Z6787 u52 52) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z2855 64),Z6861,(R u65 Z21 65)⟩,⟨(R Z614 u80 80),(R Z3991 u8 8),Z7771,(R Z614 u80 80)⟩,⟨Z1389,(R Z4859 u8 8),Z1389,Z1389⟩,⟨(R u103 Z2058 103),Z5603,(R u103 Z2058 103),(R u103 Z2058 103)⟩⟩,⟨⟨(R Z167 u8 8),(R u64 (R u60 Z3270 60) 64),(R Z7221 u52 52),(R Z167 u8 8)⟩,⟨Z908,Z4170,Z908,Z908⟩,⟨(R u93 Z1496 93),Z5002,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2229,Z5838,Z2229,Z2229⟩⟩,⟨⟨(R u103 Z333 103),Z3498,(R Z7421 u80 80),(R u103 Z333 103)⟩,⟨Z1131,Z4495,Z1131,Z1131⟩,⟨Z1723,Z5182,Z1723,Z1723⟩,⟨Z2382,(R Z6235 u80 80),Z2382,Z2382⟩⟩,⟨⟨Z510,Z3672,(R Z7548 u44 44),Z510⟩,⟨Z1229,(R (R Z4752 u8 8) u84 84),Z1229,Z1229⟩,⟨(R u109 Z1905 109),(R Z5368 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2554 113),Z6502,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u60 Z2962 60),(R Z6941 u80 80),(R u1 Z40 1)⟩,⟨Z714,(R (R Z4033 u8 8) u120 120),(R Z7825 u44 44),Z714⟩,⟨Z1413,(R Z4897 u8 8),Z1413,Z1413⟩,⟨(R u109 Z2116 109),Z5658,(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3327,(R (R Z7300 u44 44) u80 80),(R u1 Z206 1)⟩,⟨Z962,Z4216,Z962,Z962⟩,⟨(R u93 Z1534 93),(R Z5047 u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2279,Z5982,Z2279,Z2279⟩⟩,⟨⟨Z386,Z3536,(R (R Z7447 u52 52) u80 80),Z386⟩,⟨Z1149,Z4551,Z1149,Z1149⟩,⟨Z1763,Z5230,Z1763,Z1763⟩,⟨(R u109 Z2424 109),(R Z6307 u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z541,Z3718,Z7584,Z541⟩,⟨(R u93 Z1287 93),(R Z4773 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1949,Z5419,Z1949,Z1949⟩,⟨(R u113 Z2613 113),Z6562,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩⟩,⟨⟨⟨Z87,Z3038,Z7039,Z87⟩,⟨(R Z772 u80 80),Z4080,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1430,Z4928,Z1430,Z1430⟩,⟨Z2170,Z5708,Z2170,Z2170⟩⟩,⟨⟨(R Z273 u8 8),Z3378,Z7332,(R Z273 u8 8)⟩,⟨Z1003,(R Z4295 u84 84),Z1003,Z1003⟩,⟨(R u93 Z1583 93),(R (R Z5084 u84 84) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2304 45),Z6054,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3575,(R Z7481 u80 80),(R u65 Z441 65)⟩,⟨Z1177,Z4656,Z1177,Z1177⟩,⟨Z1825,Z5271,Z1825,Z1825⟩,⟨(R u49 Z2493 49),Z6350,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z561,Z3773,(R Z7673 u52 52),Z561⟩,⟨Z1335,(R (R Z4793 u8 8) u84 84),Z1335,Z1335⟩,⟨Z1974,(R Z5490 u120 120),Z1974,Z1974⟩,⟨(R u113 Z2719 113),(R Z6662 u52 52),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z3202 126),Z7176,(R u65 Z125 65)⟩,⟨(R Z802 u8 8),Z4132,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u29 Z1470 29),Z4960,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2189,(R Z5749 u120 120),Z2189,Z2189⟩⟩,⟨⟨Z295,Z3456,(R Z7400 u80 80),Z295⟩,⟨Z1101,Z4402,Z1101,Z1101⟩,⟨(R Z1653 u80 80),(R Z5134 u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2330 45),Z6134,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z489,Z3620,Z7522,Z489⟩,⟨Z1200,(R Z4720 u120 120),Z1200,Z1200⟩,⟨Z1858,(R Z5322 u84 84),Z1858,Z1858⟩,⟨(R u113 Z2517 113),Z6414,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z588 u44 44),Z3875,Z7724,(R Z588 u44 44)⟩,⟨Z1357,(R Z4831 u8 8),Z1357,Z1357⟩,⟨(R u103 Z2023 103),Z5546,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2802,(R Z6800 u52 52),Z2802,Z2802⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u49 Z2895 49),(R Z6872 u52 52),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R Z4006 u8 8),(R Z7785 u52 52),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1395,(R Z4867 u8 8),Z1395,Z1395⟩,⟨(R u103 Z2065 103),Z5612,(R u103 Z2065 103),(R u103 Z2065 103)⟩⟩,⟨⟨Z178,(R u64 Z3274 64),(R Z7242 u52 52),Z178⟩,⟨(R Z930 u84 84),(R Z4176 u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1502 29),Z5011,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2236,(R Z5849 u120 120),Z2236,Z2236⟩⟩,⟨⟨Z340,Z3505,(R (R Z7427 u44 44) u80 80),Z340⟩,⟨Z1135,Z4514,Z1135,Z1135⟩,⟨Z1734,(R Z5194 u84 84),Z1734,Z1734⟩,⟨(R u45 Z2394 45),Z6250,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z518,Z3679,(R Z7553 u52 52),Z518⟩,⟨(R Z1248 u84 84),(R Z4757 u8 8),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z1924,(R (R Z5378 u84 84) u120 120),Z1924,Z1924⟩,⟨(R u113 Z2558 113),Z6518,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 Z2990 126),Z6950,(R u1 Z44 1)⟩,⟨(R Z721 u80 80),(R Z4046 u8 8),Z7844,(R Z721 u80 80)⟩,⟨(R u60 Z1417 60),Z4907,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2136,(R Z5668 u120 120),Z2136,Z2136⟩⟩,⟨⟨(R u65 Z227 65),Z3339,(R Z7305 u80 80),(R u65 Z227 65)⟩,⟨(R Z984 u84 84),Z4231,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1554 29),Z5061,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2289 u124 124),Z5994,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z395,Z3542,(R Z7456 u80 80),Z395⟩,⟨Z1155,Z4567,Z1155,Z1155⟩,⟨(R Z1788 u39 39),(R Z5243 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u64 Z2451 64),(R Z6313 u80 80),(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨Z545,Z3733,(R (R Z7612 u44 44) u52 52),Z545⟩,⟨Z1307,(R Z4778 u8 8),Z1307,Z1307⟩,⟨Z1956,(R Z5439 u120 120),Z1956,Z1956⟩,⟨(R u113 Z2617 113),Z6586,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3046 u124 124),(R Z7080 u80 80),(R u1 Z91 1)⟩,⟨Z778,Z4088,Z778,Z778⟩,⟨Z1434,(R Z4938 u84 84),Z1434,Z1434⟩,⟨Z2174,(R Z5713 u120 120),Z2174,Z2174⟩⟩,⟨⟨Z281,Z3386,Z7351,Z281⟩,⟨Z1042,(R Z4311 u84 84),Z1042,Z1042⟩,⟨(R u93 Z1593 93),(R Z5098 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2313 109),Z6070,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z459,Z3585,Z7493,Z459⟩,⟨Z1181,Z4676,Z1181,Z1181⟩,⟨Z1846,Z5280,Z1846,Z1846⟩,⟨(R u49 Z2505 49),Z6358,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z565,Z3823,(R Z7691 u52 52),Z565⟩,⟨Z1342,(R Z4799 u8 8),Z1342,Z1342⟩,⟨(R u103 Z2006 103),Z5502,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2744,Z6683,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z7189 u80 80),(R u65 Z129 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4143,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1476 29),Z4974,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2212 u44 44),(R Z5770 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩⟩,⟨⟨Z299,Z3463,(R (R Z7404 u44 44) u80 80),Z299⟩,⟨Z1111,(R Z4408 u120 120),Z1111,Z1111⟩,⟨(R (R Z1657 u80 80) u128 128),Z5143,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u45 Z2336 45),Z6154,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z497,Z3639,Z7531,Z497⟩,⟨Z1205,(R Z4736 u8 8),Z1205,Z1205⟩,⟨Z1862,(R (R Z5336 u84 84) u120 120),Z1862,Z1862⟩,⟨Z2522,Z6434,Z2522,Z2522⟩⟩,⟨⟨Z593,Z3883,(R Z7735 u52 52),Z593⟩,⟨Z1368,(R Z4838 u8 8),Z1368,Z1368⟩,⟨(R u103 Z2027 103),(R Z5555 u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2830 103),(R Z6823 u52 52),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z2842 64),Z6843,(R u1 Z4 1)⟩,⟨Z601,(R Z3979 u8 8),Z7743,Z601⟩,⟨Z1380,(R Z4849 u8 8),Z1380,Z1380⟩,⟨Z2042,Z5580,Z2042,Z2042⟩⟩,⟨⟨Z155,Z3255,Z7204,Z155⟩,⟨Z883,Z4151,Z883,Z883⟩,⟨(R u93 Z1486 93),Z4981,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2218,Z5797,Z2218,Z2218⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3472,(R Z7411 u80 80),(R (R Z322 u8 8) u39 39)⟩,⟨Z1119,Z4452,Z1119,Z1119⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5153 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2359 109),Z6195,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z502,Z3647,(R Z7540 u52 52),Z502⟩,⟨Z1214,(R Z4741 u8 8),Z1214,Z1214⟩,⟨Z1867,(R Z5352 u84 84),Z1867,Z1867⟩,⟨(R u49 Z2531 49),Z6462,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u113 Z2933 113),Z6906,(R u65 Z32 65)⟩,⟨Z671,(R Z4015 u8 8),(R Z7805 u52 52),Z671⟩,⟨Z1406,(R Z4884 u8 8),Z1406,Z1406⟩,⟨Z2083,(R Z5634 u120 120),Z2083,Z2083⟩⟩,⟨⟨Z189,Z3317,(R Z7278 u52 52),Z189⟩,⟨Z936,Z4207,Z936,Z936⟩,⟨(R u93 Z1527 93),Z5024,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2241,Z5954,Z2241,Z2241⟩⟩,⟨⟨(R u103 Z345 103),Z3512,(R Z7435 u80 80),(R u103 Z345 103)⟩,⟨Z1142,Z4531,Z1142,Z1142⟩,⟨Z1751,(R Z5202 u84 84),Z1751,Z1751⟩,⟨(R u109 Z2411 109),Z6278,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z528,Z3707,Z7570,Z528⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z4764 u8 8) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1937,(R (R Z5399 u84 84) u120 120),Z1937,Z1937⟩,⟨(R u49 Z2590 49),Z6538,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u60 Z3005 60),Z6960,(R u65 Z65 65)⟩,⟨Z741,Z4052,Z741,Z741⟩,⟨(R u60 Z1422 60),Z4915,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2159 u44 44),(R Z5689 u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩⟩,⟨⟨Z255,Z3355,Z7312,Z255⟩,⟨Z991,Z4251,Z991,Z991⟩,⟨(R u29 Z1566 29),Z5068,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2294 u124 124),Z6014,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R Z403 u80 80),Z3564,(R Z7466 u80 80),(R Z403 u80 80)⟩,⟨Z1167,Z4603,Z1167,Z1167⟩,⟨(R u103 Z1808 103),Z5258,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2483 u80 80),(R (R Z6322 u44 44) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z551,Z3756,(R Z7636 u44 44),Z551⟩,⟨Z1322,(R (R Z4785 u8 8) u84 84),Z1322,Z1322⟩,⟨Z1967,(R Z5460 u120 120),Z1967,Z1967⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6614,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 (R u60 Z3053 60) 64),(R Z7089 u52 52),(R u1 Z102 1)⟩,⟨Z787,Z4104,Z787,Z787⟩,⟨(R Z1460 u84 84),(R Z4947 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2179,Z5733,Z2179,Z2179⟩⟩,⟨⟨Z287,Z3433,(R Z7381 u44 44),Z287⟩,⟨(R u93 Z1076 93),(R Z4355 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1623,(R Z5111 u120 120),Z1623,Z1623⟩,⟨(R u109 Z2319 109),(R Z6110 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z475,Z3594,Z7504,Z475⟩,⟨Z1191,(R Z4695 u120 120),Z1191,Z1191⟩,⟨Z1851,Z5298,Z1851,Z1851⟩,⟨(R u113 Z2510 113),(R Z6378 u52 52),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z571,Z3856,(R Z7706 u52 52),Z571⟩,⟨Z1347,(R Z4808 u8 8),Z1347,Z1347⟩,⟨(R u103 Z2011 103),Z5526,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u126 Z2769 126),(R Z6779 u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z2849 64),Z6854,(R u1 Z18 1)⟩,⟨Z611,(R Z3984 u8 8),(R Z7757 u52 52),Z611⟩,⟨Z1384,(R Z4854 u8 8),Z1384,Z1384⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5594 u120 120),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z3261 u125 125) u128 128),(R Z7208 u44 44),(R Z164 u8 8)⟩,⟨Z904,Z4163,Z904,Z904⟩,⟨(R u93 Z1491 93),Z4997,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2223,(R Z5807 u120 120),Z2223,Z2223⟩⟩,⟨⟨(R u103 Z330 103),Z3493,(R Z7418 u80 80),(R u103 Z330 103)⟩,⟨Z1125,Z4474,Z1125,Z1125⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5173,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6210 u52 52),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z507,Z3656,Z7544,Z507⟩,⟨(R Z1224 u8 8),(R (R Z4747 u8 8) u120 120),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1871,(R (R Z5359 u84 84) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2551 113),Z6486,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u60 Z2949 60),(R Z6934 u80 80),(R u1 Z37 1)⟩,⟨Z694,(R Z4030 u8 8),(R (R Z7820 u44 44) u52 52),Z694⟩,⟨Z1410,(R (R Z4890 u8 8) u120 120),Z1410,Z1410⟩,⟨(R u45 Z2096 45),Z5646,(R u45 Z2096 45),(R u45 Z2096 45)⟩⟩,⟨⟨(R Z193 u84 84),Z3321,(R Z7295 u80 80),(R Z193 u84 84)⟩,⟨Z957,Z4213,Z957,Z957⟩,⟨(R u93 Z1531 93),Z5042,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2273,(R Z5970 u80 80),Z2273,Z2273⟩⟩,⟨⟨Z382,Z3531,(R Z7442 u80 80),Z382⟩,⟨Z1146,(R Z4538 u120 120),Z1146,Z1146⟩,⟨Z1760,Z5217,Z1760,Z1760⟩,⟨(R u109 Z2421 109),(R Z6299 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z536,Z3713,Z7576,Z536⟩,⟨Z1278,(R Z4770 u8 8),Z1278,Z1278⟩,⟨Z1946,(R (R Z5408 u84 84) u120 120),Z1946,Z1946⟩,⟨(R u113 Z2604 113),(R Z6543 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3018,(R Z7010 u52 52),(R u65 Z69 65)⟩,⟨Z748,(R Z4060 u84 84),Z748,Z748⟩,⟨Z1427,Z4925,Z1427,Z1427⟩,⟨Z2164,(R Z5698 u120 120),Z2164,Z2164⟩⟩,⟨⟨(R Z268 u8 8),Z3373,Z7320,(R Z268 u8 8)⟩,⟨Z997,(R Z4260 u84 84),Z997,Z997⟩,⟨(R u93 Z1580 93),(R Z5074 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2300 45),(R Z6042 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3570,(R (R Z7474 u52 52) u80 80),(R u1 Z408 1)⟩,⟨Z1172,Z4619,Z1172,Z1172⟩,⟨Z1818,(R Z5264 u120 120),Z1818,Z1818⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6341 u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z558,Z3763,(R Z7654 u52 52),Z558⟩,⟨Z1329,(R (R Z4789 u8 8) u84 84),Z1329,Z1329⟩,⟨Z1971,Z5474,Z1971,Z1971⟩,⟨(R u113 Z2708 113),(R Z6638 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u60 (R (R Z3076 u44 44) u52 52) 60),Z7165,(R u65 Z116 65)⟩,⟨Z796,Z4124,Z796,Z796⟩,⟨(R (R Z1464 u84 84) u124 124),Z4956,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2184,(R Z5739 u120 120),Z2184,Z2184⟩⟩,⟨⟨Z291,Z3452,Z7393,Z291⟩,⟨Z1091,Z4382,Z1091,Z1091⟩,⟨Z1627,Z5128,Z1627,Z1627⟩,⟨(R u109 Z2326 109),Z6126,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z483,Z3614,(R Z7515 u44 44),Z483⟩,⟨Z1195,Z4708,Z1195,Z1195⟩,⟨Z1855,Z5306,Z1855,Z1855⟩,⟨(R u113 Z2514 113),Z6402,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z579,Z3864,(R Z7719 u52 52),Z579⟩,⟨Z1354,(R (R Z4822 u8 8) u120 120),Z1354,Z1354⟩,⟨(R u103 Z2019 103),Z5537,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2783 u120 120),(R Z6790 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2856,(R (R Z6863 u44 44) u52 52),(R u65 Z22 65)⟩,⟨(R Z616 u80 80),(R Z3994 u8 8),Z7774,(R Z616 u80 80)⟩,⟨Z1390,(R Z4861 u8 8),Z1390,Z1390⟩,⟨(R u103 Z2060 103),(R Z5604 u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩⟩,⟨⟨Z172,(R u64 (R u60 Z3271 60) 64),Z7227,Z172⟩,⟨Z926,Z4171,Z926,Z926⟩,⟨(R (R u93 Z1499 93) u125 125),Z5003,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2230,(R Z5839 u120 120),Z2230,Z2230⟩⟩,⟨⟨Z334,Z3500,(R Z7423 u80 80),Z334⟩,⟨Z1132,Z4496,Z1132,Z1132⟩,⟨Z1727,(R Z5183 u120 120),Z1727,Z1727⟩,⟨(R u45 Z2383 45),Z6238,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z511,Z3674,(R Z7549 u44 44),Z511⟩,⟨Z1230,(R Z4753 u8 8),Z1230,Z1230⟩,⟨(R u109 Z1906 109),(R Z5373 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2555 113),(R Z6506 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 Z2978 126),(R Z6944 u80 80),(R u1 Z41 1)⟩,⟨(R Z718 u80 80),(R (R Z4034 u8 8) u120 120),(R Z7833 u52 52),(R Z718 u80 80)⟩,⟨Z1414,(R (R Z4900 u8 8) u120 120),Z1414,Z1414⟩,⟨(R u109 Z2121 109),(R Z5659 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3328,(R (R Z7301 u52 52) u80 80),(R u1 Z207 1)⟩,⟨Z979,Z4219,Z979,Z979⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5050,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2281,Z5986,Z2281,Z2281⟩⟩,⟨⟨Z389,Z3538,(R Z7451 u80 80),Z389⟩,⟨Z1151,Z4552,Z1151,Z1151⟩,⟨Z1765,(R Z5231 u120 120),Z1765,Z1765⟩,⟨Z2435,(R Z6309 u80 80),Z2435,Z2435⟩⟩,⟨⟨Z542,Z3719,Z7586,Z542⟩,⟨(R u93 Z1292 93),(R Z4774 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1950,Z5426,Z1950,Z1950⟩,⟨(R u113 Z2614 113),Z6570,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨Z88,Z3042,(R Z7068 u80 80),Z88⟩,⟨(R Z773 u80 80),Z4082,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u60 Z1431 60),Z4931,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2171,Z5710,Z2171,Z2171⟩⟩,⟨⟨Z275,Z3382,(R Z7336 u44 44),Z275⟩,⟨Z1006,(R Z4296 u84 84),Z1006,Z1006⟩,⟨(R u93 Z1590 93),Z5089,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2306 45),Z6058,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3577,(R Z7484 u80 80),(R u65 Z446 65)⟩,⟨Z1178,(R Z4659 u120 120),Z1178,Z1178⟩,⟨Z1831,Z5272,Z1831,Z1831⟩,⟨(R u49 Z2494 49),Z6351,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z562,Z3774,(R Z7674 u52 52),Z562⟩,⟨Z1336,(R (R Z4794 u8 8) u84 84),Z1336,Z1336⟩,⟨Z1975,Z5494,Z1975,Z1975⟩,⟨(R u113 Z2720 113),(R Z6666 u52 52),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z7181 u44 44),(R u65 Z126 65)⟩,⟨(R Z803 u8 8),Z4134,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u29 Z1472 29),Z4961,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2209,Z5754,Z2209,Z2209⟩⟩,⟨⟨Z296,Z3458,(R Z7401 u80 80),Z296⟩,⟨Z1102,Z4403,Z1102,Z1102⟩,⟨(R Z1654 u128 128),Z5137,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2331 45),Z6138,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z491,Z3632,Z7523,Z491⟩,⟨Z1201,(R Z4733 u8 8),Z1201,Z1201⟩,⟨Z1859,(R Z5330 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2518 113),Z6418,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z589 u44 44),Z3880,Z7725,(R Z589 u44 44)⟩,⟨Z1358,(R Z4833 u8 8),Z1358,Z1358⟩,⟨(R u103 Z2024 103),(R Z5547 u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2805,(R Z6812 u52 52),Z2805,Z2805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2916,Z6876,(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R Z4007 u8 8),Z7789,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1396,(R Z4870 u8 8),Z1396,Z1396⟩,⟨Z2069,(R Z5613 u120 120),Z2069,Z2069⟩⟩,⟨⟨Z180,(R u64 (R u60 Z3281 60) 64),Z7243,Z180⟩,⟨(R Z931 u84 84),Z4187,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1503 29),Z5016,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2237,(R Z5853 u120 120),Z2237,Z2237⟩⟩,⟨⟨(R u103 Z341 103),Z3506,(R (R Z7428 u52 52) u80 80),(R u103 Z341 103)⟩,⟨Z1136,Z4516,Z1136,Z1136⟩,⟨Z1735,(R Z5195 u84 84),Z1735,Z1735⟩,⟨(R u45 Z2395 45),Z6255,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z519,Z3689,(R Z7554 u52 52),Z519⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z4758 u8 8),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z1930,(R Z5381 u84 84),Z1930,Z1930⟩,⟨Z2575,Z6533,Z2575,Z2575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u126 Z2991 126),Z6951,(R u1 Z45 1)⟩,⟨Z722,(R Z4047 u8 8),Z7846,Z722⟩,⟨Z1418,Z4910,Z1418,Z1418⟩,⟨Z2145,Z5671,Z2145,Z2145⟩⟩,⟨⟨(R u65 Z232 65),Z3341,Z7307,(R u65 Z232 65)⟩,⟨(R Z985 u84 84),Z4235,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1555 29),Z5062,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2290,Z5998,Z2290,Z2290⟩⟩,⟨⟨Z398,Z3545,(R Z7458 u80 80),Z398⟩,⟨Z1158,Z4572,Z1158,Z1158⟩,⟨Z1789,Z5248,Z1789,Z1789⟩,⟨(R u64 Z2455 64),(R Z6314 u80 80),(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z546,Z3735,(R Z7618 u52 52),Z546⟩,⟨Z1309,(R Z4779 u8 8),Z1309,Z1309⟩,⟨Z1957,Z5449,Z1957,Z1957⟩,⟨(R (R Z2675 u120 120) u124 124),Z6590,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3047 u124 124),Z7085,(R u1 Z92 1)⟩,⟨Z780,Z4095,Z780,Z780⟩,⟨Z1440,(R Z4939 u84 84),Z1440,Z1440⟩,⟨Z2175,Z5716,Z2175,Z2175⟩⟩,⟨⟨Z282,Z3417,(R Z7356 u52 52),Z282⟩,⟨(R u29 Z1044 29),Z4314,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u93 Z1594 93),Z5103,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2314 109),(R Z6074 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z460,Z3586,(R Z7494 u44 44),Z460⟩,⟨Z1184,(R Z4679 u120 120),Z1184,Z1184⟩,⟨Z1847,(R Z5281 u120 120),Z1847,Z1847⟩,⟨(R u113 Z2506 113),Z6362,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z566,Z3830,Z7694,Z566⟩,⟨Z1343,(R Z4802 u8 8),Z1343,Z1343⟩,⟨(R u103 Z2007 103),(R Z5505 u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2750,Z6690,Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u126 (R Z3209 u125 125) 126),(R Z7191 u80 80),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4146,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1477 29),(R Z4975 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2213 u44 44),(R Z5775 u120 120),(R Z2213 u44 44),(R Z2213 u44 44)⟩⟩,⟨⟨Z300,Z3464,(R (R Z7405 u52 52) u80 80),Z300⟩,⟨Z1114,Z4443,Z1114,Z1114⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5144 u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u45 Z2338 45),Z6170,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z498,Z3641,(R Z7532 u44 44),Z498⟩,⟨Z1206,(R Z4737 u8 8),Z1206,Z1206⟩,⟨Z1863,(R Z5340 u84 84),Z1863,Z1863⟩,⟨(R u49 Z2527 49),Z6442,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z594,(R Z3974 u8 8),Z7736,Z594⟩,⟨Z1369,(R Z4842 u8 8),Z1369,Z1369⟩,⟨(R u103 Z2028 103),Z5567,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2831,(R Z6833 u52 52),Z2831,Z2831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2843,Z6846,(R u1 Z5 1)⟩,⟨Z605,(R Z3980 u8 8),Z7746,Z605⟩,⟨Z1381,(R Z4850 u8 8),Z1381,Z1381⟩,⟨Z2044,(R Z5583 u120 120),Z2044,Z2044⟩⟩,⟨⟨Z161,(R (R Z3258 u125 125) u128 128),Z7205,Z161⟩,⟨Z894,Z4152,Z894,Z894⟩,⟨(R u93 Z1487 93),Z4986,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2219,(R Z5798 u120 120),Z2219,Z2219⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3488,(R Z7412 u80 80),(R (R Z323 u8 8) u39 39)⟩,⟨Z1121,(R Z4455 u120 120),Z1121,Z1121⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5156,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2360 109),Z6198,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z503,Z3649,Z7541,Z503⟩,⟨Z1216,(R Z4742 u8 8),Z1216,Z1216⟩,⟨Z1868,(R Z5353 u84 84),Z1868,Z1868⟩,⟨(R u49 Z2532 49),(R Z6466 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u113 Z2934 113),Z6912,(R u65 Z34 65)⟩,⟨Z682,(R Z4016 u8 8),(R Z7806 u52 52),Z682⟩,⟨Z1407,(R (R Z4885 u8 8) u120 120),Z1407,Z1407⟩,⟨(R u45 Z2084 45),Z5638,(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨(R Z190 u84 84),Z3318,Z7284,(R Z190 u84 84)⟩,⟨Z941,Z4210,Z941,Z941⟩,⟨(R u93 Z1528 93),(R Z5025 u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2269,Z5958,Z2269,Z2269⟩⟩,⟨⟨(R u103 Z346 103),Z3527,(R Z7436 u80 80),(R u103 Z346 103)⟩,⟨Z1143,Z4534,Z1143,Z1143⟩,⟨Z1755,(R Z5203 u84 84),Z1755,Z1755⟩,⟨(R u109 Z2412 109),(R Z6294 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z529,Z3708,(R Z7572 u52 52),Z529⟩,⟨Z1254,(R Z4767 u8 8),Z1254,Z1254⟩,⟨Z1940,(R Z5403 u84 84),Z1940,Z1940⟩,⟨(R u49 Z2591 49),Z6539,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u60 Z3006 60),(R Z6965 u52 52),(R u65 Z66 65)⟩,⟨Z745,Z4054,Z745,Z745⟩,⟨(R u60 Z1423 60),Z4916,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2160 u44 44),Z5692,(R Z2160 u44 44),(R Z2160 u44 44)⟩⟩,⟨⟨Z256,Z3357,(R Z7313 u44 44),Z256⟩,⟨Z992,(R Z4254 u84 84),Z992,Z992⟩,⟨(R u29 Z1567 29),(R Z5069 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2297 45),Z6022,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R Z404 u80 80),Z3566,(R (R (R Z7468 u44 44) u52 52) u80 80),(R Z404 u80 80)⟩,⟨Z1169,Z4604,Z1169,Z1169⟩,⟨(R u103 Z1809 103),Z5259,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z6323 u44 44) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z555,Z3758,(R Z7637 u52 52),Z555⟩,⟨Z1323,(R (R Z4786 u8 8) u84 84),Z1323,Z1323⟩,⟨Z1968,Z5464,Z1968,Z1968⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6618,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u60 Z3056 60),(R Z7146 u52 52),(R u1 Z103 1)⟩,⟨Z789,(R Z4107 u120 120),Z789,Z789⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z4948 u84 84) u120 120),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2180,(R Z5734 u120 120),Z2180,Z2180⟩⟩,⟨⟨Z288,Z3434,(R Z7383 u52 52),Z288⟩,⟨(R u93 Z1077 93),(R Z4356 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u64 Z1624 64),Z5117,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2321 109),Z6114,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z477,Z3595,(R Z7505 u44 44),Z477⟩,⟨Z1192,(R Z4696 u120 120),Z1192,Z1192⟩,⟨Z1852,(R Z5299 u120 120),Z1852,Z1852⟩,⟨(R u113 Z2511 113),(R Z6379 u52 52),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z573,Z3858,Z7709,Z573⟩,⟨Z1348,(R (R Z4809 u8 8) u120 120),Z1348,Z1348⟩,⟨(R u103 Z2013 103),Z5527,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u126 Z2777 126),(R Z6780 u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2850,(R Z6857 u52 52),(R u65 Z19 65)⟩,⟨(R Z612 u80 80),(R (R Z3986 u8 8) u84 84),Z7761,(R Z612 u80 80)⟩,⟨Z1385,(R (R Z4855 u8 8) u120 120),Z1385,Z1385⟩,⟨(R (R Z2055 u8 8) u39 39),Z5597,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩⟩,⟨⟨Z165,(R Z3263 u125 125),(R Z7209 u52 52),Z165⟩,⟨Z906,Z4164,Z906,Z906⟩,⟨(R u93 Z1493 93),(R Z4998 u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2224,Z5810,Z2224,Z2224⟩⟩,⟨⟨Z331,Z3495,(R Z7419 u80 80),Z331⟩,⟨Z1127,Z4487,Z1127,Z1127⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5174 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2364 109),Z6218,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z508,Z3665,(R (R Z7546 u44 44) u52 52),Z508⟩,⟨(R Z1226 u8 8),(R Z4750 u8 8),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z1894 u39 39),(R Z5362 u84 84),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2552 113),Z6494,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u60 Z2950 60),(R Z6935 u80 80),(R u1 Z38 1)⟩,⟨Z695,(R Z4031 u8 8),(R (R Z7821 u44 44) u52 52),Z695⟩,⟨Z1411,(R Z4893 u8 8),Z1411,Z1411⟩,⟨(R u109 Z2110 109),(R Z5649 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨Z194,Z3323,(R Z7296 u80 80),Z194⟩,⟨Z959,Z4214,Z959,Z959⟩,⟨(R u93 Z1532 93),(R Z5043 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2275,Z5974,Z2275,Z2275⟩⟩,⟨⟨Z383,Z3533,(R Z7444 u80 80),Z383⟩,⟨Z1147,(R Z4539 u120 120),Z1147,Z1147⟩,⟨Z1761,(R Z5218 u120 120),Z1761,Z1761⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6302 u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z537,Z3715,Z7580,Z537⟩,⟨(R u93 Z1281 93),(R Z4771 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1947,(R Z5411 u84 84),Z1947,Z1947⟩,⟨(R u113 Z2605 113),(R Z6546 u52 52),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3025,(R (R Z7016 u44 44) u52 52),(R u65 Z70 65)⟩,⟨Z750,Z4078,Z750,Z750⟩,⟨(R u60 Z1428 60),Z4926,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2165,Z5701,Z2165,Z2165⟩⟩,⟨⟨(R Z269 u8 8),Z3375,(R Z7325 u44 44),(R Z269 u8 8)⟩,⟨Z1000,(R Z4272 u84 84),Z1000,Z1000⟩,⟨(R u93 Z1581 93),(R Z5077 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2302 45),Z6046,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3572,(R (R Z7475 u52 52) u80 80),(R u65 Z434 65)⟩,⟨Z1173,Z4651,Z1173,Z1173⟩,⟨Z1819,Z5267,Z1819,Z1819⟩,⟨(R u49 Z2490 49),(R Z6342 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z559,Z3765,(R (R Z7667 u44 44) u52 52),Z559⟩,⟨Z1330,(R (R Z4790 u8 8) u84 84),Z1330,Z1330⟩,⟨Z1972,(R Z5477 u120 120),Z1972,Z1972⟩,⟨(R u113 Z2713 113),(R Z6646 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u45 (R u29 Z3121 29) 45),Z7174,(R u65 Z117 65)⟩,⟨(R Z798 u8 8),(R Z4126 u84 84),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R (R Z1465 u84 84) u124 124),Z4957,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2185,(R Z5743 u120 120),Z2185,Z2185⟩⟩,⟨⟨Z293,Z3454,(R Z7398 u80 80),Z293⟩,⟨Z1095,Z4386,Z1095,Z1095⟩,⟨Z1637,Z5132,Z1637,Z1637⟩,⟨(R (R u109 Z2328 109) u125 125),Z6130,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z486,Z3615,(R Z7516 u52 52),Z486⟩,⟨Z1196,(R Z4718 u120 120),Z1196,Z1196⟩,⟨Z1856,(R Z5309 u120 120),Z1856,Z1856⟩,⟨(R u113 Z2515 113),Z6406,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z582,Z3866,(R Z7720 u52 52),Z582⟩,⟨Z1355,(R Z4827 u8 8),Z1355,Z1355⟩,⟨(R u103 Z2021 103),(R Z5538 u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2787,(R Z6791 u80 80),Z2787,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z2860 64),(R Z6867 u44 44),(R u65 Z23 65)⟩,⟨(R Z617 u80 80),(R Z3996 u8 8),(R (R Z7776 u44 44) u52 52),(R Z617 u80 80)⟩,⟨Z1392,(R Z4863 u8 8),Z1392,Z1392⟩,⟨(R u103 Z2061 103),Z5607,(R u103 Z2061 103),(R u103 Z2061 103)⟩⟩,⟨⟨Z174,(R u64 Z3272 64),Z7238,Z174⟩,⟨Z927,Z4172,Z927,Z927⟩,⟨Z1500,Z5007,Z1500,Z1500⟩,⟨Z2231,(R Z5843 u120 120),Z2231,Z2231⟩⟩,⟨⟨(R u103 Z335 103),Z3501,(R Z7424 u80 80),(R u103 Z335 103)⟩,⟨Z1133,(R Z4499 u120 120),Z1133,Z1133⟩,⟨Z1729,Z5186,Z1729,Z1729⟩,⟨(R u45 Z2385 45),Z6242,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z512,Z3675,(R Z7550 u44 44),Z512⟩,⟨Z1235,(R Z4754 u8 8),Z1235,Z1235⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5376 u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2556 113),(R Z6510 u52 52),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z2979 126),Z6948,(R u1 Z42 1)⟩,⟨(R Z719 u80 80),(R (R Z4035 u8 8) u120 120),(R Z7834 u52 52),(R Z719 u80 80)⟩,⟨Z1415,Z4904,Z1415,Z1415⟩,⟨(R u109 Z2122 109),Z5662,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3333,(R Z7302 u80 80),(R u65 Z221 65)⟩,⟨Z980,Z4220,Z980,Z980⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5053 u120 120),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2283,Z5989,Z2283,Z2283⟩⟩,⟨⟨Z391,Z3539,(R Z7453 u80 80),Z391⟩,⟨Z1152,Z4553,Z1152,Z1152⟩,⟨Z1773,Z5235,Z1773,Z1773⟩,⟨(R u64 Z2443 64),(R Z6310 u80 80),(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨Z543,Z3722,(R Z7591 u52 52),Z543⟩,⟨(R u93 Z1293 93),(R Z4775 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1951,Z5434,Z1951,Z1951⟩,⟨(R u113 Z2615 113),(R Z6574 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3043,(R Z7070 u80 80),(R u1 Z89 1)⟩,⟨(R Z774 u80 80),Z4083,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u60 Z1432 60),Z4932,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2172,Z5711,Z2172,Z2172⟩⟩,⟨⟨Z276,Z3384,Z7341,Z276⟩,⟨(R Z1011 u52 52),(R (R Z4298 u84 84) u120 120),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u93 Z1591 93),Z5093,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2307 45),Z6062,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z447 65),Z3578,(R Z7486 u80 80),(R u65 Z447 65)⟩,⟨Z1179,Z4671,Z1179,Z1179⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5273 u120 120),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u49 Z2497 49),Z6354,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z563,Z3813,(R Z7676 u52 52),Z563⟩,⟨Z1337,(R (R (R Z4795 u8 8) u84 84) u120 120),Z1337,Z1337⟩,⟨Z1976,(R Z5495 u120 120),Z1976,Z1976⟩,⟨(R Z2731 u125 125),Z6681,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z7182 u52 52),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4136,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1473 29),(R Z4962 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2210 u44 44),Z5756,(R Z2210 u44 44),(R Z2210 u44 44)⟩⟩,⟨⟨Z297,Z3460,(R Z7402 u80 80),Z297⟩,⟨Z1107,Z4404,Z1107,Z1107⟩,⟨(R (R Z1655 u80 80) u128 128),Z5138,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2333 45),(R Z6142 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z492,Z3633,(R Z7524 u44 44),Z492⟩,⟨Z1202,(R Z4734 u8 8),Z1202,Z1202⟩,⟨Z1860,(R Z5331 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2519 113),(R Z6422 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z590 u44 44),Z3881,Z7733,(R Z590 u44 44)⟩,⟨Z1359,(R (R Z4834 u8 8) u120 120),Z1359,Z1359⟩,⟨(R u103 Z2025 103),Z5550,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2827 103),Z6818,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u113 Z2921 113),Z6879,(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4008 u8 8),(R (R Z7797 u44 44) u52 52),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1401,(R Z4871 u8 8),Z1401,Z1401⟩,⟨Z2071,Z5620,Z2071,Z2071⟩⟩,⟨⟨Z182,(R u64 (R u60 Z3282 60) 64),(R Z7251 u52 52),Z182⟩,⟨(R Z932 u84 84),(R Z4190 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1505 29),(R Z5017 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2238,Z5856,Z2238,Z2238⟩⟩,⟨⟨(R u103 Z342 103),Z3508,(R Z7430 u80 80),(R u103 Z342 103)⟩,⟨Z1137,Z4519,Z1137,Z1137⟩,⟨Z1736,(R Z5196 u84 84),Z1736,Z1736⟩,⟨(R u45 Z2398 45),Z6258,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z522,Z3690,(R Z7555 u52 52),Z522⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z4759 u8 8),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z1931,(R Z5385 u84 84),Z1931,Z1931⟩,⟨(R u49 Z2587 49),Z6534,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z2996 u124 124),(R Z6952 u44 44),(R u65 Z62 65)⟩,⟨Z724,(R Z4048 u8 8),Z724,Z724⟩,⟨Z1419,Z4911,Z1419,Z1419⟩,⟨Z2156,Z5675,Z2156,Z2156⟩⟩,⟨⟨(R u65 Z233 65),Z3351,Z7309,(R u65 Z233 65)⟩,⟨(R Z986 u84 84),Z4236,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u29 Z1556 29),Z5063,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2291 u124 124),(R Z6002 u44 44),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R Z400 u80 80),Z3547,(R Z7459 u80 80),(R Z400 u80 80)⟩,⟨Z1160,(R Z4576 u120 120),Z1160,Z1160⟩,⟨(R u103 Z1796 103),Z5249,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2457 u44 44),(R Z6315 u80 80),(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z547,Z3737,(R Z7621 u52 52),Z547⟩,⟨Z1315,(R (R Z4780 u8 8) u120 120),Z1315,Z1315⟩,⟨Z1962,(R Z5450 u120 120),Z1962,Z1962⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6594,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3048 u124 124),Z7086,(R u1 Z99 1)⟩,⟨Z781,Z4099,Z781,Z781⟩,⟨Z1442,(R Z4940 u84 84),Z1442,Z1442⟩,⟨Z2176,Z5720,Z2176,Z2176⟩⟩,⟨⟨Z284,Z3422,(R Z7371 u52 52),Z284⟩,⟨(R u29 Z1056 29),Z4343,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u93 Z1595 93),Z5105,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2315 109),(R Z6078 u52 52),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z466,Z3589,(R Z7495 u52 52),Z466⟩,⟨Z1186,Z4691,Z1186,Z1186⟩,⟨Z1848,Z5293,Z1848,Z1848⟩,⟨(R u113 Z2507 113),Z6366,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z567,Z3840,Z7695,Z567⟩,⟨Z1344,(R Z4803 u8 8),Z1344,Z1344⟩,⟨(R u103 Z2008 103),Z5516,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2755 u62 62),Z6694,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩⟩,⟨⟨⟨Z139,Z3211,(R Z7192 u80 80),Z139⟩,⟨(R u113 (R u65 Z872 65) 113),Z4147,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1483 29),Z4978,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2214 u44 44),(R Z5779 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩⟩,⟨⟨Z314,Z3465,(R Z7407 u80 80),Z314⟩,⟨Z1116,Z4447,Z1116,Z1116⟩,⟨Z1659,Z5147,Z1659,Z1659⟩,⟨(R u109 Z2356 109),Z6182,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z499,Z3642,(R Z7533 u52 52),Z499⟩,⟨Z1208,(R Z4738 u8 8),Z1208,Z1208⟩,⟨Z1864,(R Z5341 u84 84),Z1864,Z1864⟩,⟨(R u49 Z2528 49),Z6450,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z595,(R Z3975 u8 8),Z7739,Z595⟩,⟨Z1370,(R Z4844 u8 8),Z1370,Z1370⟩,⟨(R u103 Z2029 103),(R Z5568 u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2832 103),Z6837,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2844,(R Z6850 u52 52),(R u1 Z8 1)⟩,⟨Z606,(R Z3982 u8 8),(R (R Z7748 u44 44) u52 52),Z606⟩,⟨Z1382,(R Z4852 u8 8),Z1382,Z1382⟩,⟨Z2047,Z5587,Z2047,Z2047⟩⟩,⟨⟨(R Z162 u8 8),(R (R Z3259 u125 125) u128 128),Z7206,(R Z162 u8 8)⟩,⟨Z897,Z4155,Z897,Z897⟩,⟨(R u93 Z1489 93),(R Z4987 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2220,Z5801,Z2220,Z2220⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3489,(R (R Z7416 u44 44) u80 80),(R (R Z325 u8 8) u39 39)⟩,⟨Z1122,Z4467,Z1122,Z1122⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5161 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6202,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z504,Z3651,Z7542,Z504⟩,⟨Z1219,(R Z4744 u8 8),Z1219,Z1219⟩,⟨Z1869,(R Z5357 u84 84),Z1869,Z1869⟩,⟨(R u113 Z2549 113),(R Z6470 u52 52),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩⟩,⟨⟨⟨Z35,(R Z2942 u125 125),Z6918,Z35⟩,⟨Z692,(R Z4023 u8 8),Z7810,Z692⟩,⟨Z1408,(R Z4888 u8 8),Z1408,Z1408⟩,⟨(R u45 Z2089 45),(R Z5639 u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩⟩,⟨⟨(R Z191 u84 84),Z3319,Z7285,(R Z191 u84 84)⟩,⟨Z942,Z4211,Z942,Z942⟩,⟨(R u93 Z1529 93),Z5037,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2270,Z5962,Z2270,Z2270⟩⟩,⟨⟨Z347,Z3528,(R (R Z7438 u52 52) u80 80),Z347⟩,⟨Z1144,Z4535,Z1144,Z1144⟩,⟨Z1756,(R (R Z5204 u84 84) u120 120),Z1756,Z1756⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6295 u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z531,Z3710,Z7573,Z531⟩,⟨(R u29 Z1255 29),(R (R Z4768 u8 8) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,(R (R Z5404 u84 84) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2602 113),(R Z6541 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u60 Z3007 60),(R Z6986 u52 52),(R u65 Z67 65)⟩,⟨Z746,Z4056,Z746,Z746⟩,⟨Z1425,(R Z4917 u120 120),Z1425,Z1425⟩,⟨Z2161,Z5693,Z2161,Z2161⟩⟩,⟨⟨Z257,Z3359,(R Z7314 u52 52),Z257⟩,⟨Z994,(R Z4256 u84 84),Z994,Z994⟩,⟨(R u29 Z1568 29),Z5072,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2298 45),Z6030,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z405 u80 80),Z3568,(R (R Z7470 u44 44) u80 80),(R Z405 u80 80)⟩,⟨Z1170,(R Z4607 u120 120),Z1170,Z1170⟩,⟨(R u103 Z1810 103),Z5261,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6326 u52 52) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z556,Z3759,Z7641,Z556⟩,⟨Z1327,(R (R Z4787 u8 8) u84 84),Z1327,Z1327⟩,⟨Z1969,Z5468,Z1969,Z1969⟩,⟨Z2681,Z6622,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 (R u60 Z3059 60) 64),(R (R Z7152 u44 44) u52 52),(R u1 Z104 1)⟩,⟨Z790,Z4119,Z790,Z790⟩,⟨(R Z1462 u124 124),Z4953,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2182,Z5737,Z2182,Z2182⟩⟩,⟨⟨Z289,Z3439,(R Z7386 u52 52),Z289⟩,⟨(R u93 Z1082 93),Z4367,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u64 Z1625 64),Z5122,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u109 Z2322 109),Z6118,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z478,Z3596,(R Z7506 u52 52),Z478⟩,⟨Z1193,Z4706,Z1193,Z1193⟩,⟨Z1853,Z5302,Z1853,Z1853⟩,⟨(R u113 Z2512 113),Z6386,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z576,Z3860,(R (R Z7712 u44 44) u52 52),Z576⟩,⟨Z1349,(R Z4815 u8 8),Z1349,Z1349⟩,⟨(R u103 Z2015 103),(R Z5528 u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u126 Z2778 126),(R Z6782 u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z2854 64),Z6858,(R u65 Z20 65)⟩,⟨(R Z613 u80 80),(R (R Z3988 u8 8) u84 84),(R Z7770 u52 52),(R Z613 u80 80)⟩,⟨Z1388,(R Z4858 u8 8),Z1388,Z1388⟩,⟨(R u103 Z2057 103),Z5598,(R u103 Z2057 103),(R u103 Z2057 103)⟩⟩,⟨⟨(R Z166 u8 8),(R u64 (R u60 Z3269 60) 64),Z7216,(R Z166 u8 8)⟩,⟨Z907,Z4167,Z907,Z907⟩,⟨(R u93 Z1494 93),Z5001,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2225,(R Z5813 u120 120),Z2225,Z2225⟩⟩,⟨⟨Z332,Z3496,(R Z7420 u80 80),Z332⟩,⟨Z1128,Z4491,Z1128,Z1128⟩,⟨Z1712,(R Z5179 u120 120),Z1712,Z1712⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z6234 u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z509,Z3671,(R Z7547 u44 44),Z509⟩,⟨(R Z1227 u8 8),(R Z4751 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5363 u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2553 113),Z6498,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u60 Z2961 60),(R (R Z6940 u52 52) u80 80),(R u1 Z39 1)⟩,⟨Z696,(R Z4032 u8 8),(R Z7824 u44 44),Z696⟩,⟨Z1412,(R (R Z4894 u8 8) u120 120),Z1412,Z1412⟩,⟨(R u109 Z2115 109),Z5653,(R u109 Z2115 109),(R u109 Z2115 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3325,(R Z7298 u80 80),(R u1 Z195 1)⟩,⟨Z960,Z4215,Z960,Z960⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5046,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2277,Z5978,Z2277,Z2277⟩⟩,⟨⟨Z385,Z3534,(R (R Z7446 u44 44) u80 80),Z385⟩,⟨Z1148,(R Z4540 u120 120),Z1148,Z1148⟩,⟨Z1762,Z5224,Z1762,Z1762⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6306 u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z539,Z3716,(R Z7582 u52 52),Z539⟩,⟨(R u93 Z1286 93),(R Z4772 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1948,(R (R Z5414 u84 84) u120 120),Z1948,Z1948⟩,⟨(R u113 Z2612 113),Z6554,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3037,Z7029,(R u65 Z71 65)⟩,⟨(R Z771 u80 80),Z4079,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u60 Z1429 60),Z4927,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2166,(R Z5704 u120 120),Z2166,Z2166⟩⟩,⟨⟨(R Z270 u8 8),Z3376,(R Z7326 u52 52),(R Z270 u8 8)⟩,⟨Z1001,(R Z4294 u84 84),Z1001,Z1001⟩,⟨(R u93 Z1582 93),(R Z5083 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2303 45),Z6050,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3574,(R (R Z7477 u52 52) u80 80),(R u65 Z440 65)⟩,⟨Z1175,Z4655,Z1175,Z1175⟩,⟨Z1822,Z5268,Z1822,Z1822⟩,⟨(R u49 Z2492 49),(R Z6343 u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z560,Z3767,(R Z7671 u44 44),Z560⟩,⟨Z1333,(R (R Z4792 u8 8) u84 84),Z1333,Z1333⟩,⟨Z1973,Z5489,Z1973,Z1973⟩,⟨(R u113 Z2714 113),(R Z6658 u52 52),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u45 (R u29 Z3124 29) 45),Z7175,(R u65 Z118 65)⟩,⟨(R Z799 u8 8),(R Z4128 u84 84),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u29 Z1469 29),Z4959,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2187,Z5746,Z2187,Z2187⟩⟩,⟨⟨Z294,Z3455,(R Z7399 u80 80),Z294⟩,⟨Z1096,Z4396,Z1096,Z1096⟩,⟨Z1643,Z5133,Z1643,Z1643⟩,⟨Z2329,Z6131,Z2329,Z2329⟩⟩,⟨⟨Z488,Z3616,Z7520,Z488⟩,⟨Z1198,(R Z4719 u120 120),Z1198,Z1198⟩,⟨Z1857,(R Z5313 u84 84),Z1857,Z1857⟩,⟨(R u113 Z2516 113),Z6410,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z586,Z3868,(R Z7721 u52 52),Z586⟩,⟨Z1356,(R Z4828 u8 8),Z1356,Z1356⟩,⟨(R u103 Z2022 103),Z5541,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2796,Z6798,Z2796,Z2796⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2893,(R Z6869 u52 52),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4003 u8 8),(R Z7782 u52 52),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1394,(R (R Z4864 u8 8) u120 120),Z1394,Z1394⟩,⟨(R u103 Z2063 103),Z5608,(R u103 Z2063 103),(R u103 Z2063 103)⟩⟩,⟨⟨Z176,(R u64 Z3273 64),(R Z7241 u44 44),Z176⟩,⟨Z928,(R Z4175 u120 120),Z928,Z928⟩,⟨(R u29 Z1501 29),(R Z5008 u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2235,Z5846,Z2235,Z2235⟩⟩,⟨⟨(R u103 Z336 103),Z3503,(R Z7425 u80 80),(R u103 Z336 103)⟩,⟨Z1134,Z4511,Z1134,Z1134⟩,⟨Z1730,(R Z5189 u120 120),Z1730,Z1730⟩,⟨(R u45 Z2386 45),Z6246,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z516,Z3677,(R Z7552 u52 52),Z516⟩,⟨Z1241,(R Z4755 u8 8),Z1241,Z1241⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5377 u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2557 113),(R Z6511 u52 52),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z2989 126),Z6949,(R u1 Z43 1)⟩,⟨(R Z720 u80 80),(R (R Z4036 u8 8) u120 120),(R Z7835 u52 52),(R Z720 u80 80)⟩,⟨Z1416,(R Z4905 u84 84),Z1416,Z1416⟩,⟨Z2133,Z5667,Z2133,Z2133⟩⟩,⟨⟨(R u65 Z226 65),Z3337,(R Z7304 u80 80),(R u65 Z226 65)⟩,⟨(R Z983 u84 84),Z4227,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1553,(R Z5057 u84 84),Z1553,Z1553⟩,⟨Z2286,Z5990,Z2286,Z2286⟩⟩,⟨⟨Z392,Z3540,(R (R Z7455 u52 52) u80 80),Z392⟩,⟨Z1154,Z4556,Z1154,Z1154⟩,⟨(R Z1787 u39 39),Z5242,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u64 Z2445 64),(R Z6311 u80 80),(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨Z544,Z3724,(R Z7606 u52 52),Z544⟩,⟨Z1304,(R Z4777 u8 8),Z1304,Z1304⟩,⟨Z1954,Z5438,Z1954,Z1954⟩,⟨(R u113 Z2616 113),(R Z6578 u52 52),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3044,(R Z7071 u80 80),(R u1 Z90 1)⟩,⟨Z776,Z4084,Z776,Z776⟩,⟨(R u60 Z1433 60),(R Z4933 u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2173,Z5712,Z2173,Z2173⟩⟩,⟨⟨Z277,Z3385,(R Z7346 u44 44),Z277⟩,⟨(R Z1014 u52 52),(R (R Z4300 u84 84) u120 120),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u93 Z1592 93),Z5097,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2312 45),Z6066,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z455,Z3579,Z7490,Z455⟩,⟨Z1180,Z4675,Z1180,Z1180⟩,⟨(R (R Z1844 u44 44) u52 52),Z5276,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u49 Z2498 49),Z6355,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z564,Z3816,Z7680,Z564⟩,⟨Z1341,(R (R Z4798 u8 8) u84 84),Z1341,Z1341⟩,⟨(R u103 Z2004 103),(R Z5499 u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2734,Z6682,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z7188 u80 80),(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4139,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1474 29),Z4968,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2211 u44 44),Z5769,(R Z2211 u44 44),(R Z2211 u44 44)⟩⟩,⟨⟨Z298,Z3462,(R Z7403 u80 80),Z298⟩,⟨Z1108,(R Z4406 u120 120),Z1108,Z1108⟩,⟨(R (R Z1656 u80 80) u128 128),Z5139,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u45 Z2334 45),(R Z6146 u52 52),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z496,Z3635,(R Z7525 u52 52),Z496⟩,⟨Z1203,(R (R Z4735 u8 8) u84 84),Z1203,Z1203⟩,⟨Z1861,(R Z5335 u84 84),Z1861,Z1861⟩,⟨(R u113 Z2521 113),(R Z6426 u52 52),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z591 u44 44),Z3882,(R Z7734 u44 44),(R Z591 u44 44)⟩,⟨Z1360,(R Z4837 u8 8),Z1360,Z1360⟩,⟨(R u103 Z2026 103),Z5554,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2828,(R Z6822 u44 44),Z2828,Z2828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u113 Z2927 113),Z6887,(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4011 u8 8),(R Z7798 u44 44),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1402,(R (R Z4872 u8 8) u120 120),Z1402,Z1402⟩,⟨Z2074,(R Z5621 u120 120),Z2074,Z2074⟩⟩,⟨⟨Z185,(R u64 (R u60 Z3283 60) 64),Z7263,Z185⟩,⟨(R Z933 u84 84),(R Z4192 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1506 29),Z5020,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2239,(R Z5859 u120 120),Z2239,Z2239⟩⟩,⟨⟨Z343,Z3509,(R Z7432 u80 80),Z343⟩,⟨Z1139,Z4520,Z1139,Z1139⟩,⟨Z1737,(R Z5197 u84 84),Z1737,Z1737⟩,⟨(R u109 Z2409 109),(R Z6266 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z524,Z3691,Z7559,Z524⟩,⟨(R Z1251 u120 120),(R Z4761 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1935,(R (R Z5386 u84 84) u120 120),Z1935,Z1935⟩,⟨(R u49 Z2588 49),Z6535,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2999,(R Z6953 u52 52),(R u65 Z63 65)⟩,⟨Z729,Z4050,Z729,Z729⟩,⟨(R u60 Z1420 60),Z4912,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2157 u44 44),(R Z5676 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩⟩,⟨⟨Z244,Z3352,Z7310,Z244⟩,⟨Z988,(R Z4239 u120 120),Z988,Z988⟩,⟨(R u29 Z1564 29),Z5064,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2292 u124 124),(R Z6006 u52 52),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R Z401 u80 80),Z3555,(R (R Z7461 u44 44) u80 80),(R Z401 u80 80)⟩,⟨Z1164,Z4588,Z1164,Z1164⟩,⟨(R u103 Z1798 103),Z5253,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2466,(R Z6318 u80 80),Z2466,Z2466⟩⟩,⟨⟨Z548,Z3739,Z7625,Z548⟩,⟨Z1318,(R Z4783 u8 8),Z1318,Z1318⟩,⟨Z1963,Z5453,Z1963,Z1963⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6602 u44 44),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3049 u124 124),Z7087,(R u1 Z100 1)⟩,⟨Z783,Z4102,Z783,Z783⟩,⟨Z1445,(R Z4941 u84 84),Z1445,Z1445⟩,⟨Z2177,(R Z5721 u120 120),Z2177,Z2177⟩⟩,⟨⟨Z285,Z3427,Z7375,Z285⟩,⟨(R u29 Z1057 29),Z4347,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1604,Z5108,Z1604,Z1604⟩,⟨(R u109 Z2317 109),Z6086,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z471,Z3591,Z7499,Z471⟩,⟨Z1187,(R Z4693 u120 120),Z1187,Z1187⟩,⟨Z1849,(R Z5294 u120 120),Z1849,Z1849⟩,⟨(R u113 Z2508 113),Z6370,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z568,Z3841,(R Z7699 u52 52),Z568⟩,⟨Z1345,(R Z4804 u8 8),Z1345,Z1345⟩,⟨(R u103 Z2009 103),(R Z5517 u120 120),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2757,Z6748,Z2757,Z2757⟩⟩⟩,⟨⟨⟨Z141,(R u64 Z3216 64),(R Z7197 u80 80),Z141⟩,⟨(R u113 (R u65 Z875 65) 113),Z4148,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1484 93),Z4979,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2215,Z5782,Z2215,Z2215⟩⟩,⟨⟨Z317,Z3467,(R Z7408 u80 80),Z317⟩,⟨Z1117,Z4450,Z1117,Z1117⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5148,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2357 109),Z6190,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z500,Z3644,Z7534,Z500⟩,⟨Z1210,(R Z4739 u8 8),Z1210,Z1210⟩,⟨Z1865,(R Z5347 u84 84),Z1865,Z1865⟩,⟨(R u49 Z2529 49),Z6454,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z599,(R Z3976 u8 8),(R Z7741 u44 44),Z599⟩,⟨Z1374,(R (R Z4845 u8 8) u120 120),Z1374,Z1374⟩,⟨Z2030,(R Z5573 u120 120),Z2030,Z2030⟩,⟨(R u103 Z2833 103),(R Z6841 u44 44),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36171 ok36171)
