import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s16910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371765740242601426990) (lf 57349) (lf 57349)) (lf 101716168335497) (lf 6510338079) (lf 89620398833688)) (node (node (lf 79791760533807327459983364) (lf 101163660697656) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 65424633159703) (lf 17114718439) (lf 8264898028930557345808)) (node (node (lf 114908697059465) (lf 9932505108) (lf 114908697059465) (lf 114908697059465)) (lf 8486466154191170060422) (lf 3375377) (lf 783709903146827800)) (node (node (lf 972878684850651272) (lf 936839987327270950) (lf 972878684850651272) (lf 972878684850651272)) (lf 6510223433) (lf 3260741) (lf 1144006672784916520))) (node (node (node (lf 872488965) (lf 109955995140148) (lf 872488965) (lf 872488965)) (lf 11068262641749675245580) (lf 106390194929471084095537232) (lf 1144006675268616232)) (node (node (lf 7379454317793767399556) (lf 738665114269679624) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 35737953542169) (lf 16577880279) (lf 1008885487811067920)) (node (node (lf 1237015) (lf 127554355527716) (lf 1237015) (lf 1237015)) (lf 57730333745221) (lf 3490079) (lf 963853888912883736)) (node (node (lf 319523) (lf 8560172056890246201400) (lf 319523) (lf 319523)) (lf 14497235092) (lf 3178841) (lf 7896107275837910876200))) (node (node (node (lf 13221601413) (lf 1144014369366474806) (lf 13221601413) (lf 13221601413)) (lf 15973343374) (lf 7852564517) (lf 10939367476)) (node (node (lf 9664831620) (lf 882780302345797640) (lf 9664831620) (lf 9664831620)) (lf 4362592287) (lf 16510681272) (lf 9371954874934276915216)) (node (node (lf 6715326495144419672198) (lf 950320) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 119311039013061) (lf 3506477) (lf 819741997224263710)) (node (lf 88859811120682653817520134) (lf 53332287348809) (lf 3309929) (lf 5100699692))) (node (node (node (lf 11208302727) (lf 1144031961552699456) (lf 11208302727) (lf 11208302727)) (lf 29140480991253) (lf 15503777959) (lf 7379382255796850196496)) (node (node (lf 783713206245908618) (lf 9396191244) (lf 783713206245908618) (lf 783713206245908618)) (lf 680003) (lf 211114890608736) (lf 7379454317788934766616)) (node (node (lf 48932092846089) (lf 130857453863016) (lf 48932092846089) (lf 48932092846089)) (lf 12248998395249496195084) (lf 3211577) (lf 8264961087021922041886)) (node (lf 57728185999399) (lf 15101272217) (lf 3539327) (lf 1144024264971190316)))) (node (node (node (node (lf 1106053) (lf 1144009971319963694) (lf 1106053) (lf 1106053)) (lf 128105521160357) (lf 1040479) (lf 89620801224734)) (node (node (lf 79791760605869320014209028) (lf 78074452492296) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 101717107859607) (lf 1958121) (lf 900799095143497744)) (node (node (lf 936828446616682632) (lf 10066722838) (lf 936828446616682632) (lf 936828446616682632)) (lf 48933166964805) (lf 3408153) (lf 819738698689445912)) (node (node (lf 156136825323532) (lf 7231952430489609371686) (lf 156136825323532) (lf 156136825323532)) (lf 53331750395921) (lf 3260743) (lf 8264925063722461151272))) (node (node (node (lf 1409392645) (lf 139646432968756) (lf 1409392645) (lf 1409392645)) (lf 1351106279510409228) (lf 123709958062288) (lf 10939269164)) (node (node (lf 13624270987) (lf 7674593206973476683784) (lf 13624270987) (lf 13624270987)) (lf 11511056563710483300376) (lf 17114783927) (lf 8264961079325340647440)) (node (node (lf 47832446984211) (lf 101166210285606) (lf 47832446984211) (lf 47832446984211)) (lf 48933703852041) (lf 3227941) (lf 9371846792941266337816)) (node (node (lf 29140078370853) (lf 891820486949388356) (lf 29140078370853) (lf 29140078370853)) (lf 48934106587207) (lf 3473755) (lf 1144006672785178664))) (node (node (node (lf 1105927) (lf 963870381587398710) (lf 1105927) (lf 1105927)) (lf 26941189365777) (lf 7047274535) (lf 1144014371850010678)) (node (node (lf 3154255887) (lf 972852294893371400) (lf 3154255887) (lf 3154255887)) (lf 8523341879) (lf 15571026104) (lf 711652307498156056)) (node (node (lf 7896026205551489900678) (lf 127555697705016) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 119310502109321) (lf 3457327) (lf 1008893184392396830)) (node (lf 8486285992611741450374) (lf 1549287205854838808) (lf 3195253) (lf 100059853537324))) (node (node (node (lf 13355835527) (lf 8265105225299742343240) (lf 13355835527) (lf 13355835527)) (lf 64325255864357) (lf 13282128667113555558440) (lf 9371630615761105649680)) (node (node (lf 26939175854093) (lf 738667307924226060) (lf 26939175854093) (lf 26939175854093)) (lf 1728707) (lf 3350935) (lf 9371702677753190219800)) (node (node (lf 84122774184073) (lf 16509829238) (lf 84122774184073) (lf 84122774184073)) (lf 7449747531) (lf 3473723) (lf 900806791993557022)) (node (lf 57727649128485) (lf 1007709) (lf 783715955024183312) (lf 1008923970718318636)))) (node (node (node (node (lf 1138823) (lf 1144009971320061998) (lf 1138823) (lf 1138823)) (lf 1044936279962468516) (lf 17114603743) (lf 1144003926154002462)) (node (node (lf 110511187435657) (lf 90169080578056) (lf 110511187435657) (lf 110511187435657)) (lf 135252212498582) (lf 15973810384) (lf 1143993478645383184)) (node (node (lf 1543675923) (lf 10067279894) (lf 1543675923) (lf 1543675923)) (lf 57729796874311) (lf 3440925) (lf 1008889885857579032)) (node (node (lf 1288081174635470862) (lf 972868787567788070) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 1728595) (lf 3457357) (lf 1008898681950601256))) (node (node (node (lf 4630683653) (lf 123151745384500) (lf 4630683653) (lf 4630683653)) (lf 61026184060967) (lf 15101264080) (lf 139648916504620)) (node (node (lf 42334217707533) (lf 936823494652854280) (lf 42334217707533) (lf 42334217707533)) (lf 12416524441) (lf 140204310421719) (lf 1008885487811166224)) (node (node (lf 100615582834835) (lf 135251071254566) (lf 100615582834835) (lf 100615582834835)) (lf 119310502125765) (lf 3211559) (lf 8265105198911463276568)) (node (node (lf 88255274414891845003001860) (lf 936857582734803014) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 65426915254295) (lf 3408225) (lf 95661001654316))) (node (node (node (lf 4764803079) (lf 9371909859828724056118) (lf 4764803079) (lf 4764803079)) (lf 26941055115281) (lf 16577798375) (lf 1008916278633300040)) (node (node (lf 87420906365063) (lf 81373255860236) (lf 87420906365063) (lf 87420906365063)) (lf 70922862534705) (lf 115457138711704186634616894) (lf 7895918115857467949080)) (node (node (lf 31337759301653) (lf 135253084520516) (lf 31337759301653) (lf 31337759301653)) (lf 128107132035209) (lf 3211569) (lf 783713201681711134)) (node (lf 26940786663461) (lf 1777879) (lf 3219847) (lf 1144014369366392876))) (node (node (node (lf 1122313) (lf 1144037459110920268) (lf 1122313) (lf 1122313)) (lf 11363716797751741530148) (lf 1908967) (lf 711647911062257680)) (node (node (lf 26939175837705) (lf 9529851918) (lf 26939175837705) (lf 26939175837705)) (lf 13490495621) (lf 3178761) (lf 83567179038744)) (node (node (lf 101715094446217) (lf 747687706687225892) (lf 101715094446217) (lf 101715094446217)) (lf 7449665551) (lf 3375425) (lf 1144001175227039774)) (node (lf 31339370061833) (lf 1728715) (lf 89619861962768) (lf 95661807009838)))) (node (node (node (node (lf 1335435) (lf 100059853537332) (lf 1335435) (lf 1335435)) (lf 26941055131685) (lf 17114587295) (lf 819747502097350696)) (node (node (lf 7379382255801213173892) (lf 135249057988616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 31339772813337) (lf 204517015437412) (lf 8264925050528321617936)) (node (node (lf 3556974613) (lf 91270471270436) (lf 3556974613) (lf 3556974613)) (lf 57729259986953) (lf 3359007) (lf 7896026202248525037592)) (node (node (lf 122056462221454) (lf 107760730013744) (lf 122056462221454) (lf 122056462221454)) (lf 14161584277) (lf 3408207) (lf 92364077531176))) (node (node (node (lf 11074084997) (lf 1144037459110920244) (lf 11074084997) (lf 11074084997)) (lf 91277957943850287122169870) (lf 7852597349) (lf 1008901984982138926)) (node (node (lf 79174300680324) (lf 7231952413996934955016) (lf 79174300680324) (lf 79174300680324)) (lf 417835) (lf 16577798361) (lf 1008885487811264528)) (node (node (lf 118209782161559) (lf 13959299120) (lf 118209782161559) (lf 118209782161559)) (lf 114912455614601) (lf 3375405) (lf 756691603917439006)) (node (lf 1368103) (lf 9076798002144061571270) (lf 3539297) (lf 963865983540641836))) (node (node (node (lf 4764917767) (lf 117653516156992) (lf 4764917767) (lf 4764917767)) (lf 11215908654132681310224) (lf 16040911047) (lf 6420151563962208682000)) (node (node (lf 96217938911367) (lf 101164465455116) (lf 96217938911367) (lf 96217938911367)) (lf 1441222253865320496) (lf 17114775774) (lf 6420223625954293252120)) (node (node (lf 48932092846103) (lf 135253889826896) (lf 48932092846103) (lf 48932092846103)) (lf 630859) (lf 3359031) (lf 1008893184392462366)) (node (lf 31339370061863) (lf 1777865) (lf 3408255) (lf 123151745286188))) (node (node (node (lf 40133852274697) (lf 1007664) (lf 40133852274697) (lf 40133852274697)) (lf 31339772698647) (lf 15638012073) (lf 756683905188560912)) (node (node (lf 10035389090457605750796) (lf 882783600880680974) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 98531217821732469624815622) (lf 3293449) (lf 1143997876691894296)) (node (node (lf 972861642219094152) (lf 90167738499108) (lf 972861642219094152) (lf 972861642219094152)) (lf 1712209) (lf 3547567) (lf 92362466754600)) (node (lf 89464347826477860678582308) (lf 761933) (lf 89620398571544) (lf 1144009971319865390))))) (node (node (node (node (node (lf 155655) (lf 95662612414510) (lf 155655) (lf 155655)) (lf 128105521160359) (lf 778327) (lf 1008895936929988632)) (node (node (lf 79791760605864921497911300) (lf 8590942324) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 93694038668630720082395158) (lf 16040911023) (lf 79168327221264)) (node (node (lf 114908697043081) (lf 135249863294996) (lf 114908697043081) (lf 114908697043081)) (lf 1035945575395639430) (lf 3408145) (lf 7895990173451506008088)) (node (node (lf 19059081228) (lf 972868784883105830) (lf 19059081228) (lf 19059081228)) (lf 5436416017) (lf 3293509) (lf 783718697629237288))) (node (node (node (lf 1409359877) (lf 5100798004) (lf 1409359877) (lf 1409359877)) (lf 1351106279510458404) (lf 12986944728738600517712) (lf 95668450738220)) (node (node (lf 1006739467) (lf 747672308155727880) (lf 1006739467) (lf 1006739467)) (lf 31339638497305) (lf 16577880247) (lf 1143993478645448720)) (node (node (lf 30238650343447) (lf 135250937036836) (lf 30238650343447) (lf 30238650343447)) (lf 48933166948361) (lf 3522847) (lf 1008889885857677336)) (node (node (lf 1351843) (lf 8560181064089500958776) (lf 1351843) (lf 1351843)) (lf 14094467220) (lf 3211609) (lf 9371846801737359360040))) (node (node (node (lf 11074183301) (lf 900819986133090358) (lf 11074183301) (lf 11074183301)) (lf 130853629116558) (lf 6778560549) (lf 123156241842228)) (node (node (lf 1171471) (lf 891787501600555016) (lf 1171471) (lf 1171471)) (lf 8523358271) (lf 16510550200) (lf 6198817661073102192664)) (node (node (lf 7895918115861830975622) (lf 16509747248) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 128107132035269) (lf 3522861) (lf 86865713922078)) (node (lf 100617059377319) (lf 53332287348761) (lf 3342697) (lf 117653515960364))) (node (node (node (lf 13355786375) (lf 1144037459110920256) (lf 13355786375) (lf 13355786375)) (lf 64324987412517) (lf 1908841) (lf 684626313297985552)) (node (node (lf 783713206245908614) (lf 135249326424076) (lf 783713206245908614) (lf 783713206245908614)) (lf 1614019) (lf 3195139) (lf 756688305382555672)) (node (node (lf 10330428896601853558792) (lf 135255500439656) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12249052440094493458444) (lf 3277113) (lf 86866519392286)) (node (lf 57727112241161) (lf 14564270233) (lf 3211649) (lf 117653516156972)))) (node (node (node (node (lf 1138821) (lf 8265042160611307880494) (lf 1138821) (lf 1138821)) (lf 128104447385737) (lf 778271) (lf 783715955963707422)) (node (node (lf 92919001325703) (lf 639585922467348488) (lf 92919001325703) (lf 92919001325703)) (lf 101167352037526) (lf 1958097) (lf 79169937834000)) (node (node (lf 114358941237388) (lf 101165136543766) (lf 114358941237388) (lf 114358941237388)) (lf 57729259987013) (lf 3424537) (lf 83567179104280)) (node (node (lf 1302559) (lf 828753599491670054) (lf 1302559) (lf 1302559)) (lf 15101206729) (lf 3293511) (lf 9371729708147047514152))) (node (node (node (lf 2483134469) (lf 109956263641140) (lf 2483134469) (lf 2483134469)) (lf 1433647) (lf 123709958062288) (lf 109962102112300)) (node (node (lf 1155085) (lf 7969741112153366380552) (lf 1155085) (lf 1155085)) (lf 101717107875993) (lf 16577781975) (lf 9371765723749927010320)) (node (node (lf 47832447049751) (lf 114360350015526) (lf 47832447049751) (lf 47832447049751)) (lf 57729796874249) (lf 3309861) (lf 963853888912982040)) (node (node (lf 55528894341157) (lf 936856483223175236) (lf 55528894341157) (lf 55528894341157)) (lf 65426915254355) (lf 3539291) (lf 8265105207707556298792))) (node (node (node (lf 1006706695) (lf 1008906378532192310) (lf 1006706695) (lf 1006706695)) (lf 35737416622121) (lf 7449927751) (lf 10939367488)) (node (node (lf 3154370575) (lf 1071931486695702536) (lf 3154370575) (lf 3154370575)) (lf 4228243487) (lf 1040507) (lf 6715326495137909162008)) (node (node (lf 7896026205551422750854) (lf 12348981304) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 128106595131529) (lf 3506479) (lf 1144001175226777630)) (node (lf 8486322021408760414342) (lf 12691792317210438467608) (lf 3252619) (lf 100060658843692))) (node (node (node (lf 11208417415) (lf 9371909869724328706120) (lf 11208417415) (lf 11208417415)) (lf 64325255864341) (lf 13282128667113555558440) (lf 711647908914774032)) (node (node (lf 44531361898509) (lf 828739301008605196) (lf 44531361898509) (lf 44531361898509)) (lf 1613893) (lf 3482023) (lf 783709901133545496)) (node (node (lf 101715094462613) (lf 747687701318516772) (lf 101715094462613) (lf 101715094462613)) (lf 7449747527) (lf 3506491) (lf 9371846796239801221150)) (node (lf 31338833158153) (lf 1007711) (lf 89619861766160) (lf 1144031961552699436)))) (node (node (node (node (lf 1204359) (lf 8265105211006091182126) (lf 1204359) (lf 1204359)) (lf 1044936279962468488) (lf 15101321375) (lf 92369915838504)) (node (node (lf 110512261177481) (lf 91268592222216) (lf 110512261177481) (lf 110512261177481)) (lf 1515577) (lf 7986896979) (lf 783705503489703952)) (node (node (lf 10134659219) (lf 135249997512726) (lf 10134659219) (lf 10134659219)) (lf 44535120453641) (lf 3473693) (lf 1143997876691959832)) (node (node (lf 10551960982613777367054) (lf 972878680487821360) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 12470512451469747699730) (lf 3490125) (lf 1144006672784982056))) (node (node (node (lf 4630814725) (lf 139646433067060) (lf 4630814725) (lf 4630814725)) (lf 61026184060943) (lf 843877) (lf 95668450787374)) (node (node (lf 5167751181) (lf 972852292208689160) (lf 5167751181) (lf 5167751181)) (lf 101717040758936) (lf 140204310323415) (lf 1143993478645547024)) (node (node (lf 87421443301511) (lf 12348489776) (lf 87421443301511) (lf 87421443301511)) (lf 128106595147973) (lf 3309863) (lf 9371909843336049639448)) (node (node (lf 92370051022980) (lf 972886379753832518) (lf 92370051022980) (lf 92370051022980)) (lf 119311441649815) (lf 3473761) (lf 819750793317302316))) (node (node (node (lf 1543626759) (lf 9371954895824997842998) (lf 1543626759) (lf 1543626759)) (lf 35737416605713) (lf 15638257863) (lf 5829855753602429288464)) (node (node (lf 96216999387271) (lf 90169349013516) (lf 96216999387271) (lf 96216999387271)) (lf 1441187619047669808) (lf 115457138711704186097745982) (lf 8264852997332330070040)) (node (node (lf 48929945346069) (lf 13154385988) (lf 48929945346069) (lf 48929945346069)) (lf 128107668906121) (lf 3244337) (lf 7895990176750040891422)) (node (lf 31338833174565) (lf 14564384921) (lf 3416479) (lf 109955995140140))) (node (node (node (lf 13745036271623) (lf 9371954913417183887446) (lf 13745036271623) (lf 13745036271623)) (lf 11363716797751741530132) (lf 15638257865) (lf 7895918111459421437968)) (node (node (lf 44531361882121) (lf 101164599672846) (lf 44531361882121) (lf 44531361882121)) (lf 109964384813188) (lf 3211529) (lf 83567984345112)) (node (node (lf 119307280490633) (lf 828752495148138532) (lf 119307280490633) (lf 119307280490633)) (lf 12322920488879407054918) (lf 3408193) (lf 8265105202209998159902)) (node (lf 57728186064937) (lf 14899888330) (lf 1008895936393117712) (lf 95662612316206)))) (node (node (node (node (lf 1335443) (lf 100060658843700) (lf 1335443) (lf 1335443)) (lf 26941055131661) (lf 1144037465621446814) (lf 92369916002344)) (node (node (lf 7379454313395251101828) (lf 738665108900970504) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737953558569) (lf 2023543) (lf 79169132593168)) (node (node (lf 10268876947) (lf 11006246948) (lf 10268876947) (lf 10268876947)) (lf 48933703852101) (lf 3408159) (lf 8264961083723387158552)) (node (node (lf 14899470486) (lf 1044953867785797680) (lf 14899470486) (lf 14899470486)) (lf 14564237461) (lf 3457359) (lf 963862685005905960))) (node (node (node (lf 13221568645) (lf 100060658925622) (lf 13221568645) (lf 13221568645)) (lf 131403384938639) (lf 7047258181) (lf 1144009973803499566)) (node (node (lf 79174300680324) (lf 7305739390291907379208) (lf 79174300680324) (lf 79174300680324)) (lf 1414197357364789290) (lf 16577798329) (lf 1143993478645645328)) (node (node (lf 100615985488019) (lf 14496235568) (lf 100615985488019) (lf 100615985488019)) (lf 128107668906183) (lf 3391789) (lf 8264898036627138740254)) (node (lf 30239724216359) (lf 9076770979996205891734) (lf 3178857) (lf 1008901980485435436))) (node (node (node (lf 4765048839) (lf 123151745384512) (lf 4765048839) (lf 4765048839)) (lf 3691421747) (lf 16040911015) (lf 684626311687372816)) (node (node (lf 6420178585566483398790) (lf 118756651761676) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1441222253865271344) (lf 17114710238) (lf 756688303771942936)) (node (node (lf 31337759285257) (lf 130856380121176) (lf 31337759285257) (lf 31337759285257)) (lf 614411) (lf 3408183) (lf 1144001175226843166)) (node (lf 26940786663433) (lf 14564270233) (lf 3441023) (lf 139646432968748))) (node (node (node (lf 40134926016521) (lf 16509788278) (lf 40134926016521) (lf 40134926016521)) (lf 65424767508503) (lf 15638012073) (lf 7379454313390888255504)) (node (node (lf 10035389090457605734408) (lf 972855593428254734) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1035945575462789314) (lf 3326217) (lf 783709901536215064)) (node (node (lf 972878684850667668) (lf 90168543805476) (lf 972878684850667668) (lf 972878684850667668)) (lf 5436448841) (lf 3178821) (lf 92363272060968)) (node (lf 101716168335525) (lf 6510338135) (lf 783715955561054232) (lf 819750793988456494))))) (node (node (node (node (node (lf 548871) (lf 963865983540789294) (lf 548871) (lf 548871)) (lf 128104447402121) (lf 8523604055) (lf 1144003925751349272)) (node (node (lf 79791760605869319544422404) (lf 76974940848136) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 93696104730989123407855654) (lf 17114718383) (lf 819734300642869264)) (node (node (lf 79724123619464) (lf 9933160468) (lf 79724123619464) (lf 79724123619464)) (lf 1646665) (lf 3457297) (lf 8264925054926368129048)) (node (node (lf 19059671060) (lf 1044926379994775590) (lf 19059671060) (lf 19059671060)) (lf 6510223377) (lf 3342661) (lf 6715398561528040243240))) (node (node (node (lf 2483101701) (lf 117653516058676) (lf 2483101701) (lf 2483101701)) (lf 1351106279510458380) (lf 12987084341976450695256) (lf 10939170860)) (node (node (lf 9814001136676590682123) (lf 6789149491433807593480) (lf 9814001136676590682123) (lf 9814001136676590682123)) (lf 35737953443865) (lf 17114783975) (lf 819734302119346192)) (node (node (lf 47830836387863) (lf 11006902308) (lf 47830836387863) (lf 47830836387863)) (lf 57729259970569) (lf 3178789) (lf 1143997876692058136)) (node (node (lf 1368227) (lf 936849886153408568) (lf 1368227) (lf 1368227)) (lf 14497120404) (lf 3277145) (lf 963862685006004264))) (node (node (node (lf 13221666949) (lf 8265042165009354391606) (lf 13221666949) (lf 13221666949)) (lf 26941189365801) (lf 7449944167) (lf 139648916504628)) (node (node (lf 25840603766799) (lf 936823497874341896) (lf 25840603766799) (lf 25840603766799)) (lf 4228309039) (lf 135255501242552) (lf 711652306961285144)) (node (node (lf 7896026205551489900690) (lf 1048624) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 114912455598217) (lf 3359023) (lf 86866519228446)) (node (lf 96218610196615) (lf 53332287234073) (lf 3285391) (lf 123151745187884))) (node (node (node (lf 10134610055) (lf 963880277192048712) (lf 10134610055) (lf 10134610055)) (lf 64324987412501) (lf 1621353597059760200) (lf 7895891089861657165840)) (node (node (lf 1187857) (lf 9396289548) (lf 1187857) (lf 1187857)) (lf 1630403) (lf 3219847) (lf 7895963151853741735960)) (node (node (lf 10330573028832560988180) (lf 135255903092846) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 12249052438445024641036) (lf 3359035) (lf 963857187447767070)) (node (lf 31339370061861) (lf 778333) (lf 756694357259911184) (lf 123151745384492)))) (node (node (node (node (lf 1335429) (lf 963865983540887598) (lf 1335429) (lf 1335429)) (lf 128105521160329) (lf 8523603999) (lf 89620801290270)) (node (node (lf 84122371432581) (lf 666607520231620616) (lf 84122371432581) (lf 84122371432581)) (lf 135252279746726) (lf 16040927441) (lf 963849490866208784)) (node (node (lf 114358941237384) (lf 108861718052886) (lf 114358941237384) (lf 114358941237384)) (lf 40136939708425) (lf 3375389) (lf 83567984410648)) (node (node (lf 1288063580368977934) (lf 882796795020214310) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 14027399313) (lf 3375437) (lf 92363272126504))) (node (node (node (lf 4630618117) (lf 963880277192015924) (lf 4630618117) (lf 4630618117)) (lf 26941189349415) (lf 15101313240) (lf 10939367468)) (node (node (lf 3020038157) (lf 747672313524437000) (lf 3020038157) (lf 3020038157)) (lf 12416639145) (lf 16577781943) (lf 79169937997840)) (node (node (lf 84023517546404981246148614) (lf 118758396592166) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 57730333745161) (lf 3326245) (lf 1008889885857775640)) (node (node (lf 88253503491431971867082756) (lf 972885280242204740) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 65426915254343) (lf 3318163) (lf 9371909852132142661672))) (node (node (node (lf 1543577607) (lf 1144014369366573110) (lf 1543577607) (lf 1543577607)) (lf 35737416622097) (lf 7449927719) (lf 123156241842240)) (node (node (lf 87420906365067) (lf 74775381573640) (lf 87420906365067) (lf 87420906365067)) (lf 8523341871) (lf 1007731) (lf 711652308303462424)) (node (node (lf 1253401) (lf 135252279214136) (lf 1253401) (lf 1253401)) (lf 128107668971721) (lf 3522863) (lf 783713200071098398)) (node (lf 8486322024707295297670) (lf 1549291054346862616) (lf 3449251) (lf 963870381587218476))) (node (node (node (lf 13355901063) (lf 1008923970718318668) (lf 13355901063) (lf 13355901063)) (lf 64324987297813) (lf 1621353597059530792) (lf 711647909451644944)) (node (node (lf 26939175854089) (lf 90169483231246) (lf 26939175854089) (lf 26939175854089)) (lf 97926681079912863791333380) (lf 3514795) (lf 83566373732376)) (node (node (lf 101715094462601) (lf 6789149506826970382372) (lf 101715094462601) (lf 101715094462601)) (lf 5436399631) (lf 3522875) (lf 963857187447865374)) (node (lf 57728185999397) (lf 12765696389844770111562) (lf 819744752043212816) (lf 1144037459110920236)))) (node (node (node (node (lf 1335431) (lf 9371909855430677545006) (lf 1335431) (lf 1335431)) (lf 1044936279962452104) (lf 17114587351) (lf 783718705078321192)) (node (node (lf 110512261243017) (lf 9127198728) (lf 110512261243017) (lf 110512261243017)) (lf 35737953558581) (lf 16577880275) (lf 783705505100316688)) (node (node (lf 1220629) (lf 882787998927192086) (lf 1220629) (lf 1220629)) (lf 57730333745223) (lf 3490077) (lf 819738699360550936)) (node (node (lf 122606218043535) (lf 1071957873766367280) (lf 122606218043535) (lf 122606218043535)) (lf 1761491) (lf 3539277) (lf 819747495453573160))) (node (node (node (lf 9463472261) (lf 1008923970718318644) (lf 9463472261) (lf 9463472261)) (lf 91276186993368266130636814) (lf 1990887) (lf 819750800632234030)) (node (node (lf 81000834017446539126980612) (lf 1044909887320358920) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 516147) (lf 140204310192311) (lf 900799095412162576)) (node (node (lf 100615985504407) (lf 13153894448) (lf 100615985504407) (lf 100615985504407)) (lf 110514274869385) (lf 3326247) (lf 9371954879332323426328)) (node (node (lf 11275640994) (lf 972891877311971408) (lf 11275640994) (lf 11275640994)) (lf 122609976533143) (lf 3490145) (lf 95661806960684))) (node (node (node (lf 2617368583) (lf 109956263641152) (lf 2617368583) (lf 2617368583)) (lf 35737416572945) (lf 15638257831) (lf 6198790635077291409424)) (node (node (lf 96217938927759) (lf 91268860657676) (lf 96217938927759) (lf 96217938927759)) (lf 11806492703664705568816) (lf 115457101795695841518534718) (lf 9371657641756916432920)) (node (node (lf 31337759301641) (lf 135253218738246) (lf 31337759301641) (lf 31337759301641)) (lf 8560262142083443769480) (lf 3391797) (lf 9371729702649489375262)) (node (lf 22542605918217) (lf 14564384921) (lf 3359103) (lf 5100797996))) (node (node (node (lf 22541129293831) (lf 9933119508) (lf 22541129293831) (lf 22541129293831)) (lf 1499191) (lf 1908937) (lf 8264852992934283558928)) (node (node (lf 44533509398537) (lf 135249460641806) (lf 44533509398537) (lf 44533509398537)) (lf 1630279) (lf 3227913) (lf 963853888912719896)) (node (node (lf 119309428007049) (lf 972867685371478052) (lf 119309428007049) (lf 119309428007049)) (lf 12322848423588385046542) (lf 3506497) (lf 9371909846634584522782)) (node (lf 57727649128457) (lf 6510321741) (lf 1144003925214478352) (lf 963865983540690990)))) (node (node (node (node (lf 1597587) (lf 1008906378532012084) (lf 1597587) (lf 1597587)) (lf 24741897609229) (lf 1843297) (lf 900812295390167080)) (node (node (lf 7379454317793297612932) (lf 6789140484234552836104) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 35737953558553) (lf 69826975031351) (lf 79169937899536)) (node (node (lf 10268876933) (lf 101166076067876) (lf 10268876933) (lf 10268876933)) (lf 57729796874309) (lf 3440927) (lf 9371765728147973521432)) (node (node (lf 14899470478) (lf 118755846455344) (lf 14899470478) (lf 14899470478)) (lf 14497235140) (lf 3539279) (lf 1008898681950699560))) (node (node (node (lf 10000375941) (lf 963870381587300406) (lf 10000375941) (lf 10000375941)) (lf 11745411214) (lf 7047258149) (lf 100066497314868)) (node (node (lf 9664831626) (lf 7969822176946659196936) (lf 9664831626) (lf 9664831626)) (lf 4362592311) (lf 15638143161) (lf 8265105194513416765456)) (node (node (lf 100615985488007) (lf 15570108464) (lf 100615985488007) (lf 100615985488007)) (lf 119310502125705) (lf 3440941) (lf 783713199668428830)) (node (lf 88858040197222780681601030) (lf 9076798002144061472918) (lf 3211625) (lf 1144009971319816236))) (node (node (node (lf 9597689991) (lf 139646433067072) (lf 9597689991) (lf 9597689991)) (lf 31339638579237) (lf 16577781959) (lf 6715299469142098378768)) (node (node (lf 711647915559436422) (lf 127552744914956) (lf 711647915559436422) (lf 711647915559436422)) (lf 565315) (lf 140204243271902) (lf 6715371531134182948888)) (node (node (lf 48929945329673) (lf 135254426697816) (lf 48929945329673) (lf 48929945329673)) (lf 13624688778) (lf 3424567) (lf 7379517371482252951582)) (node (lf 57727649128487) (lf 1777817) (lf 3473791) (lf 109956263641132))) (node (node (node (lf 40134926082057) (lf 1048699) (lf 40134926082057) (lf 40134926082057)) (lf 30239992635415) (lf 1957999) (lf 756683907336044560)) (node (node (lf 79724190736521) (lf 90169885884436) (lf 79724190736521) (lf 79724190736521)) (lf 963880284776317062) (lf 3457291) (lf 6715398552731947221016)) (node (node (lf 7969822186296669536392) (lf 8560262117887677497380) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 6510223437) (lf 3195205) (lf 92364077367336)) (node (lf 92919941079177) (lf 794719) (lf 89620398637080) (lf 819750794793762862))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008901980485582894) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 101716168319113) (lf 6376054815) (lf 756694358199435294)) (node (node (lf 79791760605869320014209030) (lf 6051162634893771505672) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 93696104730989123407855638) (lf 139654017630382) (lf 79169132527632)) (node (node (lf 936828446616682632) (lf 972858891963138068) (lf 936828446616682632) (lf 936828446616682632)) (lf 44535120453701) (lf 3162391) (lf 9371729699350954491928)) (node (node (lf 19059671052) (lf 91268055433254) (lf 19059671052) (lf 19059671052)) (lf 44535388905489) (lf 3162439) (lf 783718698434543656))) (node (node (node (lf 4630585349) (lf 123151745286196) (lf 4630585349) (lf 4630585349)) (lf 1351104630041640972) (lf 12987084341976450695248) (lf 100066497314860)) (node (node (lf 9597722763) (lf 7231871349203642138632) (lf 9597722763) (lf 9597722763)) (lf 11511025036863824265240) (lf 17114783959) (lf 7896026197850478526480)) (node (node (lf 47832447000599) (lf 11140464678) (lf 47832447000599) (lf 47832447000599)) (lf 57730333810761) (lf 3195173) (lf 7896107267041817853976)) (node (node (lf 1351717) (lf 8560262128882793775160) (lf 1351717) (lf 1351717)) (lf 1761367) (lf 3391835) (lf 1008898681950797864))) (node (node (node (lf 13221798021) (lf 9371846809433940754486) (lf 13221798021) (lf 13221798021)) (lf 35737416622125) (lf 7047274567) (lf 100066497396790)) (node (node (lf 2080514063) (lf 8560262102494514708488) (lf 2080514063) (lf 2080514063)) (lf 4228309023) (lf 135255501242552) (lf 6420178589958019465240)) (node (node (lf 7896026202252887867526) (lf 108863999754296) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 128107668906181) (lf 3408175) (lf 963857187447603230)) (node (lf 127005338443943) (lf 12691792317210438467608) (lf 3482023) (lf 139646432870444))) (node (node (node (lf 11208351879) (lf 1144024264971223112) (lf 11208351879) (lf 11208351879)) (lf 31339638464533) (lf 1621353597059760168) (lf 8264825971336519286800)) (node (node (lf 9346855575561) (lf 6125057699778824273932) (lf 9346855575561) (lf 9346855575561)) (lf 1663171) (lf 3285391) (lf 8264898033328603856920)) (node (node (lf 10330573028832560971784) (lf 16509747316) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12249052440094493409292) (lf 3391803) (lf 1008893184392560670)) (node (lf 26940786647049) (lf 761931) (lf 89619861700624) (lf 139646433067052)))) (node (node (node (node (lf 1597573) (lf 1008901980485681198) (lf 1597573) (lf 1597573)) (lf 828755251310133384) (lf 15101321431) (lf 89620801388574)) (node (node (lf 92919001391241) (lf 675614719486377992) (lf 92919001391241) (lf 92919001391241)) (lf 135252279746710) (lf 1908945) (lf 1008885487811002384)) (node (node (lf 114358941221000) (lf 127553416003606) (lf 114358941221000) (lf 114358941221000)) (lf 48933703852103) (lf 3391773) (lf 963853888912785432)) (node (node (lf 1288081174635470870) (lf 8560262118987189125158) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 15101206673) (lf 3391821) (lf 92364077432872))) (node (node (node (lf 2483200005) (lf 117653516156980) (lf 2483200005) (lf 2483200005)) (lf 26941189316623) (lf 15101313232) (lf 123156241842220)) (node (node (lf 5167521805) (lf 828737101985349640) (lf 5167521805) (lf 5167521805)) (lf 12416639129) (lf 16577650871) (lf 963849490866372624)) (node (node (lf 87421443301523) (lf 127554489745446) (lf 87421443301523) (lf 87421443301523)) (lf 114912455614661) (lf 3162407) (lf 1143997876692156440)) (node (node (lf 88255274378863047984037892) (lf 1071964472044535876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 48934106488855) (lf 3375457) (lf 9371954888128416448552))) (node (node (node (lf 2617319431) (lf 8265105215404137693238) (lf 2617319431) (lf 2617319431)) (lf 35737416605737) (lf 6912794663) (lf 139648916504640)) (node (node (lf 96216999387275) (lf 78074720927756) (lf 96216999387275) (lf 96216999387275)) (lf 8523341855) (lf 70927023792239) (lf 711652309108768792)) (node (node (lf 13745439023113) (lf 12349079608) (lf 13745439023113) (lf 13745439023113)) (lf 119311039013001) (lf 3178801) (lf 783713200876404766)) (node (lf 1384489) (lf 15101272279) (lf 3187075) (lf 1008906378532012076))) (node (node (node (lf 13356032135) (lf 1144031961552699468) (lf 13356032135) (lf 13356032135)) (lf 11363446580124630417428) (lf 1621353596925313064) (lf 711647910256951312)) (node (node (lf 44531361898505) (lf 91268994875406) (lf 44531361898505) (lf 44531361898505)) (lf 11953940559313576148996) (lf 3547567) (lf 819738698689380376)) (node (node (lf 119307280507017) (lf 7969741127546529169444) (lf 119307280507017) (lf 119307280507017)) (lf 7449747471) (lf 3350935) (lf 1008893184392658974)) (node (lf 57727112224777) (lf 1827027) (lf 89619861864464) (lf 819750793317351470)))) (node (node (node (node (lf 1204363) (lf 9371954891426951331886) (lf 1204363) (lf 1204363)) (lf 3154485291) (lf 14967038111) (lf 92369915904040)) (node (node (lf 6198790635083801870468) (lf 127552476479496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 31339772813353) (lf 16510771410) (lf 7895990169053459496976)) (node (node (lf 3556941843) (lf 972859991474765846) (lf 3556941843) (lf 3556941843)) (lf 48933166964745) (lf 3522845) (lf 819738700165857304)) (node (node (lf 10671538318) (lf 1107986671322202160) (lf 10671538318) (lf 10671538318)) (lf 1990867) (lf 3359055) (lf 8264961092519480180776))) (node (node (node (lf 10000343173) (lf 1144031961552699444) (lf 10000343173) (lf 10000343173)) (lf 91277957943850287122169894) (lf 133056343589026) (lf 95668450885678)) (node (node (lf 79174300680324) (lf 74775381016584) (lf 79174300680324) (lf 79174300680324)) (lf 516139) (lf 9372058511608756486326) (lf 963849490866470928)) (node (node (lf 118208171548823) (lf 13288128560) (lf 118208171548823) (lf 118208171548823)) (lf 128107132035271) (lf 3424553) (lf 756691601769955358)) (node (node (lf 11074289796) (lf 114357800173648) (lf 11074289796) (lf 11074289796)) (lf 135804116066455) (lf 3514795) (lf 95662612267052))) (node (node (node (lf 2617434119) (lf 963880277192015936) (lf 2617434119) (lf 2617434119)) (lf 11215841098488869093392) (lf 16577847527) (lf 684626311150501904)) (node (node (lf 96217938911371) (lf 9395634188) (lf 96217938911371) (lf 96217938911371)) (lf 1441222253865320504) (lf 17114775790) (lf 756688303235072024)) (node (node (lf 48929945346057) (lf 13288603718) (lf 48929945346057) (lf 48929945346057)) (lf 8560262142083443753096) (lf 3424565) (lf 86866519293982)) (node (lf 57727112241189) (lf 1843417) (lf 3383707) (lf 117653516058668))) (node (node (node (lf 40133315338247) (lf 10067337238) (lf 40133315338247) (lf 40133315338247)) (lf 65424767508531) (lf 1908905) (lf 9371657637358869921808)) (node (node (lf 10035244958226898321416) (lf 9530507278) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 5839069255) (lf 3260681) (lf 1008889885857513496)) (node (node (lf 828746454143238280) (lf 1044925280483147812) (lf 828746454143238280) (lf 828746454143238280)) (lf 12322920488879407054862) (lf 3522881) (lf 9371954882630858309662)) (node (lf 57728185999369) (lf 794717) (lf 756694357796782104) (lf 1008901980485484590)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144014369366392884) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 26941055082509) (lf 70925010280529) (lf 1008898686447255592)) (node (node (lf 7379454317793767399558) (lf 7969732104954111623176) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 35737953542185) (lf 17114783987) (lf 963849490866274320)) (node (node (lf 83572884127876) (lf 114360215797796) (lf 83572884127876) (lf 83572884127876)) (lf 44535120437257) (lf 3473695) (lf 83567984508952)) (node (node (lf 303139) (lf 7305793459875714990136) (lf 303139) (lf 303139)) (lf 118761350267028) (lf 3162451) (lf 1144006672785080360))) (node (node (node (lf 11074117765) (lf 1008906378532094006) (lf 11074117765) (lf 11074117765)) (lf 15973343398) (lf 7852564549) (lf 10939269172)) (node (node (lf 9463480452) (lf 8560117987306438590472) (lf 9463480452) (lf 9463480452)) (lf 4362592303) (lf 16510681304) (lf 9371909838938003128336)) (node (node (lf 118209782210711) (lf 15972810800) (lf 118209782210711) (lf 118209782210711)) (lf 128106595147913) (lf 3457325) (lf 86864908615710)) (node (lf 88859811084653856798556166) (lf 1777753) (lf 3260777) (lf 4295393324))) (node (node (node (lf 10134560903) (lf 1008923970718318656) (lf 10134560903) (lf 10134560903)) (lf 31339638579221) (lf 16577781927) (lf 684626312492679184)) (node (node (lf 783705509597364358) (lf 130851279847436) (lf 783705509597364358) (lf 783705509597364358)) (lf 581699) (lf 70927023611969) (lf 756688304577249304)) (node (node (lf 48932092846101) (lf 14496563288) (lf 48932092846101) (lf 48932092846101)) (lf 44535388872717) (lf 3178809) (lf 819741998700740638)) (node (lf 31338833174537) (lf 15101272265) (lf 3506559) (lf 1008916274136809516))) (node (node (node (lf 79790579942186610048679940) (lf 101163324604464) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 34638307581975) (lf 8523735087) (lf 7895963147455695224848)) (node (node (lf 114908697059469) (lf 91269397528596) (lf 114908697059469) (lf 114908697059469)) (lf 1035937878814244998) (lf 3244301) (lf 783709902341521432)) (node (node (lf 972878684850667656) (lf 828753594659766310) (lf 972878684850667656) (lf 972878684850667656)) (lf 5436448785) (lf 3227973) (lf 1008898681950535720)) (node (lf 128104447402149) (lf 8523620447) (lf 89620398735384) (lf 8264961095818015064110))))))
set_option maxRecDepth 524288 in
private def p16910 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16a61a38a4c8397016c0e544dd834a13722d3c315144915e60278a3e80eb067c03a41ad833e06b20d8c19f036106f614a89d4834306840de42f985be0be20dfc1a1037d135626584d489a3132c26844d38996134a291c5790a45145e2bc85168b3f16dc2da45938b6e164a2c5c5ad0b1502962e380a48b23171c2c845058b8e14122abc5cd0aad14de2e685368ad3174c2b444fd8ba613f22c7c5d30b1d15662eb85588727173c1c943ed8b560fb22b5c5a907d915a62d383ec8727167c1c942bb8ad60aea2b3c569057513f62b382ba814b13f4052409f82ea027a4fcc05b1485279e17289e689c7102c271435d83da27e20e4c1a503910b9e173835c836f068c0db41b5834606d2180c2e5060106ce0d181b285e70b8c17943b788ba0eda03bc06b00ed27ae03789ea93ff0b8c4ff412f825e007a535c0cd003d157e190855e838311240d08a63038129a619a89f4879b0f341de4a1183ba28422d2c0630b0f11644fa452f888e14bc2d28a288a2b145415d85b70ad514be0d082df0a5e161c0e082f904ea0e9c0a34a11834208c45084a67828e005c06f4a65887211922afc0310abe0bbe4ef82ee92730ffc49c40c183c20302531ca0f08d50bbe16e843b05dd29864ed82d294b30b7c52c49ed80de27b252fc2dd05dd29760d081c0829306940a44a5b804605740424a59875e0be221fc1a1087d0526144814894af01a44f74a5588761116222846894a703c40414a25887228a227dca2509f529462e58084949305c45244a3380da28ca1dbc2e500da0edc1804a4f88a60bfe172806305fd293601d83dd0139153e2a78256949705cc524c03701392906208842e8acb175c2b282ba947f06840ed8a4083970ebc16f81df089e072c13c8a428ba30b94229833f05fd168e0d281488af705a404e41cb83960be22a7c54f0a5d0446018811105de04b42bd85078b9e141a2bec2e300820bca1e6c57d0ba2168c1e64a3388a60b9419d8a32893f08ac06f41cb947e162a044c49f086d021e0d281ca8003021c00080888b8b05ac2e24a478a1e146a2e5c5cb0af9291601383bc9487068422781c080ef115403b4a178342055413c8a17010d290611781be8adf16ec23445358832066a17dc56f0a69030613c826b01820bea51fc5ad0a6528f622b848693e728242dd443f846206fa1dec2dd087e0bba1ddc3bb07de0ef22e1c06f13e50a0614082fa8adf15bc2e18466947728a402885c11473021427cc5ad09f128de01a8a3581fa288a4fcc19f13f10bee0d082fa94670ecc18042fb8892015c0e0420d85ca0bea04fc20d06a6027a4f3c06905fd052603789e6828b05240098144946312a426b4a2f834600fc0d94a2d858210041b34a2b87160f7c218453f8b8e14fa2a1c5790a8528a6223846a87e70e641f94a278226050a512c56f0b85288e05380ba839b069422f81cc8adb178415d85790ad928861438a1f8bb615762e6855c943b0e5c24b45c98ba2172250dc2df00b60be250cc1a508b610da50bc1c1142b15dc2784a138106149e29385cb8ba213ca2a9c5cb0aa5284623481bf141f15dc2dd454f8b9e153a506c0831417161c2e784f0892b10dc24a83f285ab0afc16a42ed85ba0bb2504c5cf0b0d24f649e8a09125e07444904a0983d2077448c493d923624f40eb8926835f067c0d74a0780be0262502c2dd08760c7417649fb89fe14a24fcc267087a00bc0d8455f88760c8423540c1854e14bc2e7855e817b106426d400b817a002c060436786ce109225ac415096a1362272c2c70246063a271c2cb019606421f3c42706cf0b641b0c5b50b6e15d2050c36107ce0d9a04fc0a10012027a003c00709ca138a071c06d01c524fe24f84d907de125a49cc42709a6142e2ea85ae8607173428540e385ca0edc22e830280ef069414482030395001602880f1000a24da03ac43d035d0016078804d1212001407880e5009e012c02488f1124e24fc11d8074800b03c40798005127101d64f5846105ca038c09f8302800b03c403a8077009e0124493846113f627d449e832f088a24d4002800113f115864fe85608b4b173c2dd44e789ce16941e445c58226051a2b1c5c50ac5280e199852c940311ac4fe85bc93ff011c17949fd8ba2149a4fdc3370a5b114c4fa44e989d214b24fcc43b08d6277c17749f78b8a169217ec2e505f927d617282fe93e70b944fa451993e614624e6c4eb0a3d166e4e6859a89bb073422d845f09b927d623082fe8b2f06940e64141822605021bac3fd07ee0dd4213859713e7175c2d749f18236047400f49ef85ca0c0a4f6c2e508c20c0a4f5c1a508c2073227fc5cb09fd26e61f189b893d317442be49e788c2072a4f2c50f0b6113ae275859a8a77174c29d45838b0616b429549e388f60d5a4f0c5570b9a14424efc57d0ba216f24eac2bd13a92776275850501f1276e2b9850f8ba6143a2aac5d30aa9276617382e907e5275e0dd892693ab096c14349d3855605fa4e8c1350335273e29285778b9e14ba070c0e10022038a277c4ef0aed1536277854c939b171c2ee45498b8e15222a2c5d70a89272e089801e872b0e541d049c98ae2271e2eb8518938b177c290c5b70a4117562eb85d493870b644e0c5d50bae15c2276c4ed0a29140e056818701f2143c2e98502937f0ff421349bd87ee06124ddc4010582063a4dcc0950301) (q (ReplayFast.packedGroup 6 0x2b760118b3094bf103456e4005804200122b0c02b0ac129360188a5e8727015452642e185c20e4a060c15101812da62068b6895a70b245694a7f80c629fa5b9c3231489290e01883bc876b11641da414182d6050250bc1dd142d0d2e1a58a428b8f01bc2e34b71808e06da591c3f916452dbe1fc8a6116452db61fc8b6b85ae276c5914b69859e13425b3c1c305152b4e2028ad296cb104426c4b6384a60b4a13dc40d138e17540c7827b09a112961fc84a496c3137c1ff842496bf0fec1fb842496bb121405e4b5b880e04940c74b59884a2d5e28584d096ab106426c4b53826a0a2a56fc23f0482029c56f44a5815e061a044c4a501112d4620c80bd09b212040444b4f807e06da512c027144916d6012843d0b6929c60278a7094ff0ce45a14a4f93d229fa2d4c34b149d09b603082050b5106c613681b094c7298c0df44e9888600cc2744b4d8132026c0ba821089d30ef413684e8969700cc22181ae94732a3c0ad8a390a55029622180a4951f110c5474b4981da020a2bcc44f0af12d1e19789fe820f00f40834139827205ea5a2c169012d06860ed822f02aa09e40948a1503412d0e081803501352d060ea8082967f10340c84b3d93920b5a2a8c57305a5095e554855104ad153e118854f087d2cee0ec82790f09072e18b81ca9403055c1d7835a85db00cc22182ed05bd173601d834505e5160e18585cc85db160c17649fb94022aa2293c3350b0d06b629381ac816b27ec05a42f9874e0be2506ca0d05f12ce602d85aa955307a455442f980a20be259bc43b144a11aa59ac34105e5277e18e89de966701440f581610109149e293807e966301340a7807e965f028c07480b4965b0c14236455193fa1542595c401160d2ca611980e904ad2c9e22a81c8964b0b0416b4b238166061a590c1c30556084a565c37d07ea02cc0c38acb16352c7e0d2823c963b0fdc56b456987fe132c1fb856896370fd4577413f882e04fc0cd4b1987f60ffc4304b17826a065a0ccc417026e066258ac417026e066a589c3f716052c461fb8b03161f27942124b0d870a0ff4585c3f716062c264f2842680f7094403d80fa960f0644582c51908492c0e05681869603070c1214aff848e085c11244db890a136a57ec2cf081a134a1bbc2390a9a0dda57dc21715692be610c826e82830a2403581408a97152c11c4af584b60a5c0d4826f15ea08a257bc4a909b1152e290854a95eb155c29e4af3890a28c2578c08f056211dc10a4aef86b20d8a217c38f085d2bb616184d095c70f845714aeb882210b2574c55d0a392b9e2ea84d2930b07544c24ae583760a12571c38f08612b861ac837695bf019c00f4ac9840e2b224e6c9cd06ed15b6265849d04b615b256ec2cf09a22b6e4e28190841b11741064ad988fe134a56bc11903092b562c985de8adb15b426a4ad3893a1342207c18904da089a1e7c40f079d2b461eb842c959f03542eb43cf879e10b2566c0d5048115362a6859c959716442894ac980720272563c49b09a12b16287850895870e841ce8a0b808a0bca329c043036516de090849b051d159e0e1823c86b7013c18b844f010a282c17c42df88862a42153c6590196194a13fc27d067e04e404e427d867e16da0cfca3b04d20a9a094c04b01da01fa052c15b151e149c0004007833e0b7c27984f113fa15dc50481af13f20be410c827f04fa04a42b3800706b602924e5c06513952b0607a800094272a440788a12957f13e40004a6b80ce29aa55ec02501e2284c5544005810a00140004549847215242b34abb88922a022c3c0690b0d2ae6013816114a329441de45cf80ce173a55bc44908d52ad62b28539044906b613381ac9567079c220826d00fe2ac629381b0955f010c54e4a7f888629fa154c2d105512ab602381b2955701ac1448086876b0ed44f74aa9887a2a42539ca7300012a9e0418a7389f229ca222c43d08892a960fd8148954705840004aa1868615f254fc047089915ae1b185910ad511360ff81b2887f113421f4a9d841206ca54dc06f140528ee1348a3a952f114c54b4a3b888206c22b0c44314750a9e2b082a6953328540df4a97866e279a54ac33305e52a4e1888468940f05bc503449f80ba03f4053849e952300ac10f81ae951f00c413381b0951b015c13c8a5c95170ecc17e4a6984162a1a2c4c46114d11616019844314be099c274c58509d206c2273ca59075e139c2c44a8980be05b404b4a87807206ca500c43d14012a16031833f01352a0e01d834b01352a0621e846a94ff00cc52f4a0f8892283a538c44903c606fa00bc577093e27e400b8a70893f113c02d8577093e06fa535c23b08b6165a513c11314d6289a2e7c23b0b9d277e4ef89d494b3016452c4a7d8a7e159a53dc50f137929e622c89ee941f283c50b4a778832067253ac5bb145129ce2e0846c94e309d40a34a6f887211aa4eac02d13a929b609382f8949b08bc0df4a4380760bca51fc9f308d911be1028061013511b6237843308d90bf603182fc8b6f018c2db4a3b86be0bb2508c8ed01d6234a4efc9df1421283e5078a10944b16f44f48a5e942f01541178449037d284621d8468940b086c12f84fc93ab0d7c50245d7882606722e9c3ef0741173e22d81c88b9b10ec51445c788c20c022dbc453060104460a981108b6b0c6451d45ad83be285a2d5c4491421) (ReplayFast.packedGroup 6 0xc26184831711810bfe25c8c1505fe257c184895292af255c4d683071369255e17a830f176d0bfe228830505fe255a60ac30505e5186630c861b052a185a529c02103b6294a5a0c0251681304e02781db0105286e2278a1a929f12ec4a74bb793560c244d84b8b971626f25cdc9b3076e168c48b827913212b9e5738aec936f0e741f78428934b247c4db82691349171e2e384af0b452dd64f2842296b70e741f7842c948f2b5c5238b5a96630ac45cd42ab85562dd22dac1ef0b692b7e0128b30941f07745074193858e064a1cfc2cd073d06c601781b0876b01b41da400780b6001a297c05b0a5d005e0328016944f2edc56f456d859215b216ec065144d044616e811098030b243fd489f913e22aa4d3c3ff134e1092444c3b31111262616182bf057a20024c0c3e307aa0c024bdc011001202fa45cc97b030d22c645881d51301229e453898903b622e2453c1f1114d268e1ff840107f61dd24d0c2c116b5264e26584fc911301b418040e781ce300444480f1119d22ee45c830b117522f64d0830d134507de45e899b116607dc4c94bf787fe0f9a573cbf70bbd269e57385ae915307440f388a892730f8c1aa48c7858624e245ec8bd03e207cc46348bd917a07d44d34c1193920b62607c24f16dd303630982530c352d661ff8b58915725d44c181d51165227e60688ab03a2227a606c1e703b625ba605cc0b0cd5083e0d1820e98172c8c3384c09980e17a412385e6980f094c1268622980b1d8c5918742841f06941074c038a1e2c8a600c0ed01d222125ffc0630072026a582c401160a063a5fec1d312352fee124880497f3271c2724bf78b3e109a5fac40105822fce2138519032102ee053803501750a1615e8284960f10041608b0697e3093412986ea97df291c2564193880e04ac0c94bc397162c8a5c2c2c305821dda11bc245042e08da5c0c25b17c9048e0918b8094730bcc1d249d9804e28e2091c123170912565e187970f220a543ce40e791ae225407388f08523276424a4143803600540a1829097db096c574c2c715d12b960d487ae943f0ac4264413d8592127409e8a1f15c927760d4879c84bb09744ee818897d711f45f4c2c902792f9e22e8494870f0e1c07d4377842e09241bb4be5842e13f221ac435090d2d9e1568b6697c714ec27e826304452e7e5cf840a97c30a542534bb5803200545da4bdf856211dc1094b8f8232047c48040db8032005406d423585722e3c11a428785320a1a4bbc5130a0a25da5eec3e915ad2f1608c8bc515ad09c612d827096670b0c5994bdb853209ba09ec40502792f66150897b15ad2f5e0d181a504212f5615e82c310a503e6289850501f12f4e156828c97a3146c287818294fb0f740bd49e193c2060a4eec26704be29f411040f993ba03e228ac25b0a2a2c8a23dc47b04252f3e1ee84c884bb143428985650a7e0ae412e82208433086415d4985962e04d44c28b52979b0b3c2054bcb857a0b5a256c2c709592f261ee84c2978f143c0c24bc58a22155c1374ae98256101c1438ae9031d2f0e5e1881d053e20fa5e1c2970536209a5e0ca47164509ee164827b0a192efe20682cf031d2ef6167827a967f0b3c59f4bbb87c60d5a3b9c2bd05a50d9617583648247049c0918772977309443ce4b339666134a5dbc1a5047d2b6e57e82cf081a2b6a5dac0dd163d2ebe0e3824297470f8c5d1413d893a135209dc13d0276007a44bc89300d608f2449c241047a116c0434891912e224c0eb8890831b271c2a2818d046a04845c7c1b90515147628e830302c916de20682cf138e17542db4377859a032423f840906fe0d641bb4b7b96f6201c12682490fb108965c78224872b0f441ca4ac587c6276e23a84c8930f2e3c1104985975e0a3a4bbc37f12ed25ee4ed82d692ef032407c48b5958a059a44dc89b12ee261445a489b9136078c0f7896a914722dc4c381d512f5226e44d81d71145229e0ec88a697670f541dd4bb1806a02625d7c45f00ce07225cac407059e2b4c0958b94975b2eb40f581df12312eb644981d31121262e2ac850c92e3262c45681eb12e12eae24d84d4975301840434ba789522d525d2c40d09c9137620c84dc88af115c25b4b9b87c62e6a5d1c47506a92e8620580c70a3d01ee1c3807a973f291c2524b9d815a235a5bccb7908be08fa5c4ca6109492b665c482d2873f102456c404180820e7a5cdc47b09912cce59985e0973311dc2484b978582102a5cac9c5031d16de5b485b7031d2e4e28782530ae60b62097c133025d2e3602e809a93bb030c53b451f93ba147a5c1c5590a8a06ec14d8b8c81b303645c14b9195fe2e3e29f8512971b2b9415c823493a310644e84b8b93b60b625bac47916e9137626e806714ed2e262b88b87938e138a0cdcb550952066a5c2c73102561b4a5c1c0d7003d2e0638d884f024a1d822a5c4e30596152a5bfc25504a61dfa5bcc23f16f209025bec2c1057a1d825bdc24d04a61eea5bcc067010d2dde4ed82da94cf11d424844a793920b4a0cdc41916aa066c0ce84a700ca299a205c0c7081606425bac1c3012a084a577c37f15dd2cce27782d6895b04ac203818e8947128c25684369427079c5094ab3805e2aca49cc4cb1271068602781a096630c5c5994abd83d22af2549c4471525283e18e8a0e8b5b013c2d641b1888206c258dc37d1635))) (q (q (ReplayFast.packedGroup 6 0x3740d281e1041e01c431280f716a6039400680151256026207bc0f701ca2ed207bc60d0c660ebc10b82cb049203dc0c6850081bb074c039892b041e074c07281a5001a005400c809916a603740e981a50bee083c072800d002a02645a98b1f0346039406d861d0c170324063860a8c3b23cc13488ec841f074c10780728bef0784072800d003202dc47043af8c1a031431941d3855a01ca0d5c625023217e2039c0e503c201cc0d5861304ea249a0d5c61311e206aa039c0730c360784494825311ad01ce03982510383246447741ab834a068c46988d503a62362039c0e504ea0ebc0d281e1125223540d188d301ca003400a82750c2e06ac15780970bee221403c80730c3a070423a88dc92530394478c00d003202da1d7c251075d078605681e0876f121411f41e183c2184c15681a511e224a40d1891d03c2184c13a828d051624cc29289fd0aee16f44fc8947076e0c1423c8abb129124ce01581af0882252a478c1e1052602b430988f1034a2f5c244823e91e302b414981a511e218245a985f90c520a8431248f1815a188c06280e50316036c31480e5181223c2495c47917ad07860f080e504ea24ac12883af11dd24ae072827511de249e49583af834a249c0d1891b034a24f40e7800d002a075444a8a89013e026c04b8a851506242449d830502e224dc49a8057075e240422181109257095431448ef834a068c48e892903a224ca0f0c1cf01ca0694006801503460a4c5d6809716a6073c072800d002a068c0d28bad013602ac00c81e1039e03940068015034606945d6809b0032074c0f6892f06a224ac07580dd11dd24660d281a317fa249a0f0c91903c224841a8891f01ba2842143c25b050d271614a8bec8ce309044e2823c81730df433840118022002405c418f967a063a2e9c5d314162d6a545c2bf048e2f0a540cb870a1929ee06a819685ab091c16a4519979a14644c744b387861092258c4b3096210da539c3c316bd08960568225162529b60568b93030d254e26f895294c7137c5314a67938e26ea28ec2c10a3a063a531c2c316b1283618f80f28627009407a8313141929760ed843e945b029c01e800e944f0c8c5514a2584a62ddc5814a2389522d9250cc055087d012e0258b4893eb116421b40ef92b223d40778898927f24fc26b8481086d174e56883d70ba527c607f8a2293970c4c560400f801e272a09dc00f027504be007812e81b3003c06c49d9801e2d424e7c00f144d02260078088938b003c50c44a3801e128a4dfc00f13e10b7600782dc886f003c21b401f801e007a4dac101171926ce021844c936303d453949af804a013404249ad807a288a4d5c4ef13530a545e545cb80c2081452540f38ac2172c07949a5809e2d024d0cbe50ae5267e100888a933b111c540499982062ec24c8c0e904ad263e1c289be84af07a410f8256931b06a41144107820e047a16dc29f049e0b6a4b9c39f138a138a4b8c2930b6d25b61fb838507cd257e06a8b1686c30fdc5b083611185255e53d85b092a70a8416b4917960e28b411989a6922b105c466490d83d62762483c38d14cd142e1ff850a91632f0459f48a9923e22a4458489d92da25cc0ed889c91f7023c5ef48c789be231a253c4a7134123e612881a911d1236e0618ada919b03540ce48bf8a3e064245ec0af11b50bde17b837287470d8416b439d86fa109a174c38d01220432171c3f70a05007608c8164801f003c00e839d05c60ba408f83a2917722ec45e88be845b08b42b2454b842e032c2a548bb91760c64192899e873b0f741ce450b8712109a187c3ff061d10862858420919707a40e8898e91930ac404c439d85c60ba41ce48c586d62592461c2c305ad2306192843b144922de0308a48914f013445348ad8aee28245368a5c914f00940aa81eb01092286209842c85db0d7c17643ad875a24341d88954875b0ebc1d68912911f0db447a488d87ba0e922d6c44f062603d42d6446983c6112407a8468911705d404e46db80be2d12184c1e3009e0c222e3c1db01e2013c54c8c1289cf0564273454f80a2008c0ad808489f701542a7446988d213ec60942e585ca2f9a079c02101e6020a2bdc44914dd12ee25583b8867b0cf454544b9889e07441c989cf16950b9e00882e6895f0bec50b430f89be2bb2184c44914c50c0644881ef03c62462083c037020d0bfe063838517e909e602f80370af5090e23b84510486003c004800d04f2128c04342798972253c1218279008a00ec25d80470012114417f848f06120c1418782f5076e0c040be84af0db61b744d28b9b0652233413488a0861f0c3c2e389b3062626d22e3c317065226c2187c8c9118a0c3c4614309861223240af888c861305840ad890685ff25c40ef81d3114109e6121800908a20c1425c827913ea255c4d889a9063626ca13cc243097209e401b83a484f311441828243001212e4184888b13ea22b2121c30509720bfc60a88c1091a253c4a984bb111622b454b888f0b8e0edc12188b7135e26344cc8915114e08cc13c8785095e083245bc323004e26444ce81a1122d22b64d483231365223e47d832311f1222e246894f11862a5c46588b7111608cc1db888f041a170c25788ad04862cea460c95f1182232418d88c492bf257c19483231355257e4d6831f1369254e18282f306130c24464830d1359) (ReplayFast.packedGroup 6 0x2534133889912ce2acc32d805102ee28cc4aa419f84da226422a8087097a09d44b3894d0176067a04dc90300ea24c40b6894303a208bc44c82050076026a117c3bf00e2079c07a832902ba19ec3308203030105b60b681d186660e4c4aa416d82da226410285a90b9e23144aa416d86f201c42be810e81cf039c4a640bb82c2056c4ae839b120501d60038942802305a44814007800e2554008889900ea25442d4896303a223d42938965046202ec07280fd04ae238a05dc07512a2004444c800712aa074447a852712ca02ec4ac85a912c600ec19a8063034e06e45a6816d064e25720e8c0111132001c4aa807512a216a44b18335045e040e4c881be8177004444c800712aa01d44a885a912c6112421e81d1017612bc47a40bb80222264003895500ea25442d4803b066a018c0d381b9136a0404464821080eb004444c810311ea02ec4ac810100e902ee08188f5002222640e880bb05da248205dc00712aa004444c8063060a0c74296896280eb040c47a803300222264003895503a22a5c2d2896312ca02ec03a852513fa15dc2de828114aa244c190833d12b902ee10f80bb11c5040e0088899000e2554031810312b2283c2e889628207004444c843f11c6040c005443f80aa110c0088899000e25540e8821f05be03a40518525016a15dc1af843f12b2113e2d289648023001c4aa801112a211a44b184fb063e256454b844f11e913ee2348963002225440038955089e23d454b89591232037a227c0ed089d11a600889510886009402783250b5611a4229c9650867122c4ac4011804a013c003895503a200444b1843d089210cc21f8a1712ca23d42c38305065e11a44ac44338a6215dc4fe856f15520c140dfc57d11c50046012804f000e25540e883330022114c47a822f009613cc27889fd0aee06fc219857d1522238a229c00712aa2a5c2c3895912322592008c00712aa0ccc229804f03a2004447a8a970b0e25644b280f5065210fc4ae85330736222427c890315ba244a008c4fb12ba0ca4008895889f7001c4aa833308a600944448913034212e625e894c889f08bc22789630912123c4b28959063e2432227c1d108920c9453885770add039e25e895c8023001c4aa8a9711ea07442d48aa101ce238c10f84fb002100ae4fe8a3b12cd001e003802b12b1001e003839386d6037e24489648057123c0034011891a2592003c05b12c610f401580111132009423484b1000e2562008c9630056113c25c895911ba0042015c963089e07440d381b9060a0c64188830b062a22644ac895112ba00ac008803b169a2aa402e852511ea15dc1c9401192c6069c0dc88e3000e0c1418c831511322574015803500222d32003c8e3087a113c02d81d110f6249444c80250ade15dc2bc8a7111ea08ac07f80a701be019448988ad000e02122b7c43d0add249621e81d114ea127e2bb849f142e23d225cc44f03a20db447a84b912c610f454988dd0b76127c47144b986da23d425c8921946e238a25cc1d105da0d2c4a8402b889e0744081810111c623d410f802b072612e4298895113fa0d2c03a89628f430eec1d687a082db018c0d381b90b520cd44b1809b013210f42d5821102da015c489491981ea24364d28a1511a924160e781fd128624c451b8a1911e923ce52785bc81e703cc48688e3145a240a478c15d02ae240c5168912897f12fc2388a1d086d23be1ac83ec8007009c0018a4f09e60212476c02706462942470c323157123760f489fa910b221458e48db811224fa0a9c5710ae6271c28789bb02a606122b6c2c50ad90b8e1c282e28c33063430c48d9809e294a306c4a90c1923560278a5c8db700dc36d45cb86a6172a45bc201116d169619c85a4800f07440034235856a08d22b6c24b17051366202856c80f702c403d44b18056284a052c1eb0149105620a84b109b10e8e1d18424828706940a148a5970e16ba326c3b70c9d182631486110c2622bc12585e70c4614041db86090c6206be0d2823f047a11f446d40b5805602d40d7463b8c7e003400d8b8f0bfd0a0602b843f12ca0a044b0463987f222e231ac1a5034622740e881e7114918b61608be10959136e24d89c481b7143c2d8898e816f074c072800d0032036c05b863509b6235c1db862d04a62b2c325462d8c5a18a431883f90712129426f83ff16110ede0d283b68c6b03940068019016e1934317860b84a62e7206dc0e511e2036c0e980730c16030c53b863907fa032431b86350c76301c15e84df12d918e6064863891a70a545b7460b81ca005400c84db01be233a06dc4db01ca23c406d860b119d0b8e12480c905c518f616188d2831b063431f829b0c79234e26f8bf6915f303412a82510c51224616182bf0c750a3632382c50c6d050e0a182af0519221628785b114e518761e08b5e89b702b4057862c8823104426d461181ee003400d81a30032047c4928945120a06ac10f80bf11c918360d28bd28bef091c169410986f20422280c1a50a01154627682188a3b06940d18245037606a44b54515842e1452280c0d50479101e4b781dd12f9075645781d512fd0c061808891125e075449040f7856203da1d7c49d15d10a5e15e82bf0c69083e24e828683c30b041618610824b101c092851c83a70f5c51585d2831b0a5c14f864681ef11dc5eb40dd89fa1542039c07303a6)) (q (ReplayFast.packedGroup 6 0x240008963073625740228a9512aa259c012894d05e60d0c4ac8305040601dc48983bb075a011c0f38942808f055c4d787a509ee27dc1be83c6804b11040128adf04d207ac5584001801200a418280491262011c4aa844712ce01bc1a0895d0002248c0f785b50b4e05840ab85bb129a244c504806b05120be42e24001801200a4037834112ba0124498804712aa111c182800100ce01ac4a684e7122501be0248931008e00a4231807100120e6c1aa4049809213e42e081e300520c142bd8966809300ec0148305128623645a788e2808f01bc0244001928607d4024895500a2111c0d28029060a0024033894d0002238c01080f1012a020a000c955088e00a418280011226011c273895c800307d40048a2d11ea03b4000839b12b900064aa844700520c140b08001012b13e42e08a6f12cd019e0fd86528093250c014832f12b20124198895d08c20c140fa89b1034a0024022816102ae2534489811302820a242cb80d904810126024805d83ea250a024c029065e2564198895d060a0024024894d128626c40ab891302820a241da8a6b03390126014832f12b20cc44ae830502c226c44a1404787360022014c009073600a201dc075124500a6014829308c61312014c0290012259c21c894d0076248c0d186530736081c0fd895d12862264498832d009e2adc2d585bb0b7e17044b2857713ee13e450b88d911ea238c2c38a2d11e20eb41e4403b929a002403a8931073600ec10088991286011c00480491226013455e81be8093044c0a0816b00d60a240a384170732170c1dc4047807600bc1008899063201a201dc075126200ec44c800900920e6c014800912ba011c489814902822aac03582890b8a105c1cc84ba809305342da82af0b462552023c32d02ae1b8201dc009116e00be03a8930805300240e78029129a194c49181ef03ae226445b89308053073c004804503da06cc49140098012250a011c88f12b1005e2e18930801301244b1800911ea00a44918023005e255400b83a7008e257401d834512b2019c02e8931010b173c462405d862a077402e4067862a073c0fe893100bb28fc50d4047802e0e9c0178955001223d4011805d0052248c023804912c6240c1a483d300b6259c04e843900ce07f44ac893106222a4c4f98a1a80cf26d4080820703fa281c4a689310182244a02dc1cf03e6037a00bc023002e00a4491834913fd005e0248023007600bc4aa800911ea00a44918047002e081c0d9401792c6257418a8447129a07cc273846d122616ec0d9809303fa025400b8930807700a44ff8922805f008c01480851245008e0148923001223d402489031132008c017806712aa00ec18289fe807724c444c8963013600ec02d845912c9026e44c8931009e258c0fa809a80cf22640178931009e01244b181f51206008c18c80670137256407a8aa680cf01244b183190092258c00488f50052248c4818023005e24c402d848b12c9016e22480470462171c4f888e280770cbc4f3402f8052248c00488f50092258c481802f12ca173c0fd894d02b6122c0fa8959065626c2017c04912c607d40148923005e13e42e08b2d13fd00be024896303ea00a44918047120600bc4ac8b4713fe2cd44aa830512ba014452d402f83ea0cac07a836b15ba00044aa891302b62a944a64029801223d40248963120607a4014802f017616f2017c89912c607a401d802f12a900ee003893112c607a4230803b0136118403381a5047627bc20a848680770c144f3402f86322672014c0071262258c0f4802913fa16f4017803b12a900be033858880532aa44904009801200a444c8335068a016a014c009060a00a4491804912c607a4481802f009613cc05dc9fd0362259a04dc44512c900ee21e844708cd00260148923000e24c402489631206040c119896508b608ac0f4857d11c603a4554852b09f20bcc004803b0392165c44c821515ba0a2448940698b862552014c90300d200a401188e3113202144aa836d12b20d142be4087808e07f40d9406980d22264042895506da17344ac4085866a27fa034c0470092258c48180ed010a056c0a7894d122601a44988a170a6613e460a8c1280d30a240fd8aa500d6021c4aa845b00d102160fa89ff060a02144aa832f13622562042c37106da114a024c903009223d44a1808512aa16a444c8023153624c40038923008e280c036891303422a744a64085809223d4042807f12b10216024888e80ff1234034c37112c9016e4aa836d12b10126481805b00ca01740348067122622644aa89311286008c02481db140225744b384b90046076c13585ad00fe256202dc9030136248c54f89311406255402d8967128602140e7820b041222644a68023017609ac03f895902da272a03fc0bb1542238c078807f02db13dc2b182a912d1021604d8923010a25744a18347153e24c402383dd097a25a404e894d1132076405d82d10dbd037e445894c810b280c4aa89430136248c5348899153e24c40ed890302ba008c0278317010a13c42bb88d501bd026e48180751262250c04d895915422a5c1a188e312aa05b44ae81771132081401d89b482ef03c40ae80511566259a0b6c21f005e09b444c81e701e201440cf8203129a02ec0d6409b920601d44988943005e05b404d895d04da22640f380f5033e080c4a680bb1206) (ReplayFast.packedGroup 6 0x253445b83a48013005c002c00312c600140ee8942800b000c4b1800112a210ec4a1800512aa2ce44b284330006258c224800112a210ec54985bb13be127c471400580ea248c4a180390006258c224800112a2003c47a8009000a26d447189df12b1003e00089510006258c21d8a0f00aa25642d5844e8013018c03a8923128600e40018963089200044a8843b0b0e25942d58a5500ae16f42dd891313d215dc48288e313be25640808a4d00220262002c00312c600044a88bff14fe03f44ac8943141e23d2001c003126200ec0028a69113100160018931001e00044a8800312620024002890302ba013c4768966800b00144a6800312622abc01d400f83b6250a004c0e7000b00044a8800f000a14c44f48008801f00044a88027000624c41868323063e25544ae895914662a5c4898943034223d2004ca4512cd001600189310912259446a8942800700044a88003039e08140ff82031132248c4a1894d004e00141868323063e25544ae895914662a5c48988f502aa04a401584f2800b00144aa848f07262562002c003040625344a1800909e613d44fe8553091225a44b282d1091e000c4a181ff1246073c000895105be238c0028903040a0094011823304b1002600289030002254400182051132009c101894d128607fc49181cf034a012c45388f512262a5c516895905da238a002c00112a2000c1028899004e080c4a6894303fe248c0e7815b000a14ac27c812911ea00244aa8a9712b2009418f80a480130c342a7400583d62a3a001c48f001e001444c800112a2000c4818959063e0094010894d014a248c4a181f10052173c2268965001200fc1b5810f12aa195419d81808053256400280250042253444c894303e2000c0008951063e003c086867b0caa0f8c0c0402592b2226407a89428043001444c8077122601340008951063e003c001890300620204279801393d2290c4b3400f800a2264001890302b6053c4a680771225001600089510006240c0188a6912460014007848f128623d4471895901d600044a8835f0146110c10f8b2f021602d427f81e50afe25342b0809f06362572007c0610b9e2594007836b00490016000895114d2248c2218061164e11545d482750006240c01a8013000a173c07e89cf150a11bc04b8955060a0d4c098895d12260164010401386a22d0a002c8f5006a01844ac8013000a00962e88954800b244c029800112a229a4491844308aa2ea413a80610006240c17a8307004225741a9899f000900861d68110800b29a44918003120625340028966802700d4000895114d2248c22a8ba900c2000c4818077129a09fc4aa8307000225444a181e50b0900160008951060e13a40f289428007069400183a7091e001444c85cb006e09f44ae83ad022605a436d82dd020d001600980211226123c4ac8025000a2532012c00112a201340f58a0d11c612244b2836f004700f447a80a7017d008600183a708aa01ac01089ef12a900864d9892300ee2534017800112a2123c4ac831f004e01c40d2805101e603bc0418a4f09e5004e4d989228007000c009802111320d4445b40218002254403b8913004216044fb84bd12ba0c8c0ab83c8804300044a884bd12ba2dcc4b3401392b2000c0098899116e0cfc4aa8085111d004e0018aaf12462564002c00112a20c7c0198077122612f44b4895d083e259c0ab83cc800700044a8894d000a2264001801300422564077831f005e043433d4021802623d4001807f00d1004e0018009001f123c4ac40098b9e25941b580688007001444c894d034a00044a883050012255419d83370b4625744ac89b304ea00bc0b08923001e250c17680f511c6289c51684f11226141c02680030259003e0008951113205844ac80ef144e13dc4fb8969083e0f2a004c00511320144182894d0002254401780090b9e26cc4a189651246112c22183130962256447180ff135900260118005113225341a6895d00a200044a8894303e223844b34005834a018401b8b27000a09e408986db06a20cfc00f80cf12b2223c4aa400588aa0a3c5d4400180022264002834b12c50016014800512aa003c49180090b16170421e8305088e1192004c013001e248c000889900520d144ac834912ba0c140028955088e002452c836d122623d436d80fd0041004e007892300022264014834512b20d244ae8305000a25542238009002616ec5048a5906da244c47a8075126206945168021928623744714013839e003c491843d00520c140028a2912a9003e4b38029060a00144aa8447000222641a4895d001e244c52c858b0b822992007c0011132003c0438930801f000444c80290012044c0b489670872017c182800512aa14bc0e78652800b000444c85a9066a00a44b140018002258c0098913000a25540368a02800b00240008963004a248c557894d008a004c489844d1262077c089839b12ba05840d18317008e23d40328a2d001e238c0548021000a0d6c27883a70aee27e413a814b032a0fca023c025124600044b18009008a1134498839b12ba0c5c557894d03be05844a1857901da2afc2994013801200044b1839b12ba00944918aaf129a0584038812102fe004c4aa83bb075a072c49881ff0dca00be0f88942802700240008963073600944918aaf00e204840bf80451406004c08f4025805e)))) (q (q (q (ReplayFast.packedGroup 6 0x126c1df84c280bb1abc346805d00c61a5c20886bd15961ada031c2c1048e3044271406181c223da02ec05d0d7d002600481b280bb1abc34686b7059e2db459180b300ba0a4c28685b70d4d017e1fa839c809f271c2ea804e80bb0fe4167863904f6061a02dc3e115d5016650e801480af12a457b83ef092e28c4240801480ab0f4401984ab09420052027c04f09a5014e15e83a2804b00940cb405189be0b5a027c36f167d01361eb842a80970ec45b4404987ae10c2023c42907de26dc50583a0808b0a845308ad68087126c019403f9196101a01ec2c30996085c06e4037806e00ee4f284a480732b5c4c58286806f0fd4285403587f2140a006c3e11141001600680048067003425f4031801a236a017c00d13e900ae0068290805300341724027801a04ba012c00d01b1008e00689d8803f0034044401b801a128a00cc00d137d005600684368027003400f40118e2a1bbc12386fc801f11fc2a5400d8026004400a800f0046073c006809d001a0f7451c4011816e00442f7800f001a006c00c8091023d00660088629001e008c0e781a5002a068c52482790c7e06a4145818d1239004600881d3004a00a2008c00f001a00640b881750022024451c40118022008a00cc019001d0096011824f005d006600a8023039e003404e801388ea009a007c01303a6006400785ff0046003400d81a30c7e06a408f811911f9003e00981d30032008c0d281a3049e226c23a800f004a180c328807d1129003e011800f054a0a7c2fe40258046068c0d2889b114612f4012841f091e22a2012c023034a068c4554019804606940d186290c5e00bc2fc889b054a11d4007862b097a01f41e288b28027008c0d281a30026228c0e980190c5218bc26f8631076e009431189d70c4d006601181a50346004c45180b7003217bc2f984df0bea0edc01285e90bda14742f540198046068c0d280131136123c00c810e802702dc015801915c6004c017c0230c521824317824b09be188c1db86308027008c0d281a3049e18fc00981a9110e076c473402b804617bc12785e6805307040114027834a008c0d1893c8047008c308802b004e00a40e9800d0036047c01781ab0062046430184df0c0a0edc30080170bf500c632184df0c8a0edc32080170c6500be0d281a3120221d447e88ff0032234410f862f0c4a137c4de86310a1a00941db86270c46096c1164019801a006405f402b8052003400d81a3003217fc314863b023e18fc08c88fd043e02fc468402981ee008a013c023004e00a401582bd05860edc324402b8052191c164864c80530a5c146402780e6183401382c303c2224428085f4804f17bc32782cf059a183c2808636804700a40138945016e179430d80290056008c016c413085d00ae014802710f2068c48d80b70bca140430a8613042e186c15f8a77083202f4061842f08fa185c30f83f70a9208e41308bc70a8d00a630d8607005600a4310802d0c12091c0d78614805b2514015c1d3004600a60128613076e18541238607058200a44e385710c320b4a014c3b709c61852013c6130c3622bc12385e50a021852012c4b509522e9c0a140238c3e137c3104021853e303a00bc0b317222c8a009c6290166192a008c0b705260abc2f682bd0bce303c2f8400f834a068c44e863503a9002655680430749001e1968308800b035c09d8b66800711dc1098039042100064a1800f0006258c0008951000a0c2c4aa8305001210ec17d800312c600044a88005064a226418e895906162554003892312861694190895d00220ecc4898281126207f454340118006258c0008951000a0c9444c830b12aa0c1417e400780222534002830500022544001896306162554004832112ba0c9444c800702de05cc489890306ba14942bb8a8d002d001e0028305000225440018963063a25641858955064a2264031899911c6250c001896300022544002832511320c744ac830b12aa16944b283050876001a008c00312c600044a88005064a226418e8959061625542d2896500c60c844ae8305087605d44cc894311c62b2449180079522001c10f85291262154c2308b2913ce23d2002c005113200044a88011000623044b140118022000c2368962800b0044002800312c600844ac834f067225744aa80130b4e259a009c0050042256419c89550006258c00989311286004400089510b76008c24f802d11c500864a180131262001c49180390006258c2248011000225444ef8a0f11c628d447a40138006258c0028021088e255419c8959002200044a8846d0b7a27a44ea88e30026248c01983bd12cd008600089510022000c4b18021166d008e000895100060bbc4b1402180022544016803311c6248c009c1fd145d00464a1800f839e000c4b181f503d222645438922800b000c4b18005113201740008951000a22640018963118200044a8800312c610ec514846b12aa002600189630892005a002c011000a24c403080211496240c007800912aa000c4b1800112a2160c00985bc8043003c0048955000a24c40fe89230006258c000802112a10046007800312c600244aa8005126200044a8801103fa248c010c8f30b0500464ae800f0006258c0048955088e00044a887a104f2157c481400f8006258c007892303d2250a007c005126201840018963000200e44a181f300b6) (ReplayFast.packedGroup 6 0x11203bc05500ea01f408583c302be16c42878ad7106603cc531849b052601dc0a5410b90de0b0c5ec882e80fb0fdc08583c300ea217441181490a1a1564077883b0a220c0c08c81610f320a8c0b3807d02d22152085c055014b01d442c409385420b4a03ac03106fa024c03a84df00aa02941e183f507f6108c2d8850f07ea044a052c4df0149036e15f85f6803b0a8400e40938062024c02a8b1907860fd408580da82c311dc050c2ad02c1024e02a87d71646143c2d885130b2202cc58c837d001a0fd421183bf078a215c1c6847502d2132415980a101260bac4f1416987b2053a0b0c01b0981057e1fd84b282bb2d740cd4075806201d202fc401114a017a08fc7d10182200203ac07500aa02941fa83fb078610942d8850f022501d608f805500ea05741fa83c316c216e427788c307ea0f0c5b085b10a1e298c24d8293054a2c8c03b877882bb01d4161815d077e0f1441684750f8613241498b6c82bb0fd45b085b10a1e2c8c3e1407587fe01d42ba859f00bd001612781a904460ae41374003855a070c00180050acd056e591868682b30df405d415781aa225c53d411f80aa0fd458c811f02821f5a0aac3bf0065047e08f8a7282a71754563803282a30efc0a7c01b0065052e15282a10f1d051e150814681f315c44e38b9681ef0fdc20082c101ee10941d180f91609052656b8822828f0a7440d40e981d202da0a1c3fd0283017c60185b0812f025c02f413b96461b12098c251131904be2418bae825b1a1c26f869081ff0e3424180fe8027033c069801282530ab40e1809308f5047e2d8850f01b503de08f80f7164a14340ac8a66823f26f407b815f1649044e56b8b230f8d044616281bb046d043e56a8b1a82170df45ba4107859a132c5c0410387fa279402f4101927624b4118895a81ff11cc24840fd815e02cc34840fb87fa017a07cc15112ad02de1c280b6810b137c04240518586014207bc3f702a502d61be80b481eb0ac44dc40ef859203ba079c4df06c103c6160818e81df049c10740ed87ee108a075c2bf05860b043aa40e989be01361c2804c81cf0df41c0885481bf0df438f40dd96461f6a033c3f500cd036e5918ad70f7d036656586f881830afc06040d796461baa060c24705b102ee210839e816f0df435640b587fa2b8201fc03f12ea260c0eb899a815327ac0e683ba814f117422883548147036c0c34099857a2f62042c3ff15cd020e2008bf281030b0c2d785b9177a13bc02840758586254a038c3ff16ae263a036c2c3059a300202dc05b0e3a0a54389405b853a0a8440f404d86fa1aea006c00f010a0034026805b04a601d43f18b9f0e8d016e3b280c7016d01360068085001e016c041804d00ea02d4036876d081a102c06389c7117e15c41c182d310ca0a4c038406d894a144c2c883f901062bba026c8590eca01b4430400d801e0034041804d04a61f8c03dc4a500df0fe404c404d810621643eb803587f20264591400d80b6104c042800f01020034026800f09160e2c1bc803510de029c39540358106028c25283f9006a144c061850501f601bc16180bb00f201ec05486e506ee2c0438140bb8e4e0114416406f80de1cca051c7eb0dea1f0c16180a2810321643eb83f906fe020428140b790b21f5c3b288b110c10216007805b0106002c208808500b602f42458a40816b21bc3ba87eb01620dfc5d0406f90de01bc43540a98e1e1c6446986f4814f0b0c417811905420b4c2b9850f0106060a051c3f9008902761c8856a80b7016c007886d07f202bc25280998a261644577405b8132003c04e84df0016020c02d80850146007e242801e810b003c0708085119d016e04c809d09be016c5ae886f014b2b2c3f5405b801e0e1404c809d09be016c052886f0fd620540648034814b003c02d838501060fdc07c8186814721bc03a8b9f0ee9027e4bb84a4813b216456587d681370fdc17f40998132003a00fc01f09ad0266005808311c9025e4d585b8812b11dc50f408988be12da02dc05b0111022e0e2808b17bd02263dc824d0fad021e08e817a80cb0b0c0324085818e03243a94083815e02b43f140818186175a036c37f018e01b203fc00b11ad01de23b84c080eb0b0c160877480e30f7c4ed406f80f20e1a036c51f167d019615f881480b7094c5fd400f8d1a0194007869f00de1abc032800f14461a9c14a82bd048e01b2007c6bf00ca1a3435782c30d3e003c34b805b0ce6103403886b70d4e2c8c14a850d181e271c33f84e508ee0f5c50f866480e31a7c34680730cfe0a7c60786b680b7019402d869f05861a34265800d00e21994168824f0cfe01cc353825b0d6e0fe45918551178901ce23b81c3055a084400181b6801f1abc34f82c3048e01c4007867280e301940068665054201b65b786b680d7091c007406580ca00c435f40658d7a016c26f86ae80bb0ffc1be835909c6032c23f89cc80b701741f286af00d6019402d866500da0afc037c4110d2d01b65ec869e80d7017420486be80cb01741fe86bc80bb019435e86af00ba1afc34684110d2e2a2c35b405d80ba19cc03286bd00d60034332406b8d5e0b0c34f8bd907f21ada034c2c3073e091c4e1406786fa11fc463406580ba19cc34686af00ca1afc35b8a8b16ba1a5a032c6af0d1a0fdc16186b716da2c8c149850d0a1e17542d88aed084a)) (q (ReplayFast.packedGroup 6 0x20e41618b6f106100160cb8057000a024c06d816c800b15cc2aa853b0a1e05cc08c8004808b1bdc3e287bb0efe092c0ba8044832f093c1238788825f0b4c2b981b51282246c08c8263025d065615282a10f21063e02a885e831301ac1fc8188831b0b3c095849d14422fa20bfc08f13a505de3ec806b156905d61fc87e482e72c8c3d34171843615920b7c2bd05a615cc08c825b025d05b61618816828f1c6c38281490e2104be2aa850f030a060c137827307d208745f140d7903a12b441a407b823201ea062cbd50eee214c41c8817012605242b883eb17f100d65f4859b006901ce00880c501ae01cc3e2812f02be055c3ac412f825e1254097829302d504be591850d138e007c41c8b3f01862efc5ea8c0f025e1e42039c0d7018a007c00880730f9e1fb40a3874914f62c5409087e9093a06f42ae85db02ce2fa20a3c7cf003e051c3f64073818a035c0088073003e2f540af802102ae1cea0afc47705622f3a039c011018a035c03984cb07f202cc0c3850d138e2efc59f80c302be0a4c24a816b88ee2f3a0afc3f90166061c28689c7003e2f54010812f0f2e01ec2568115072a1eaa097c08f15e211dc158812f16e2057c1ea84c882bf0ac423b808b012a0f8c4c088bb02bd01ce0c5801f00e60154439416788fa2b320afc845025621a209ec08f08ee2c82062c0110062031406b87f7019301543ff82950f76205c409849d07ba00cc51e83590192093c4838789101608340478af108ee0ac45b888ba81930f743dd80b307f21ffc09e878903522bd411481150a820e942c98364818b03243e2801101ae085c12382bf018904f604782b117be23ac4cb897b0399032606b8011006203243e78295027a092c3bf808f15e211dc1588bdf16e227ac45d8ac50fbd04f63f687cf052a096c02a83dd0fd200cc51e847f027a1dfc1588994828f0a5403780e180aa1fa2064c0d7057e00440188247042e0fe405980e109960974064814704b62ad20a3c0b307f21e5c0d482210a7215042b284ed031209940da897881930ac4064410b88fe1362070c0b3042e091c15f801110a6096c14a80e109c2178c2e48ab50166085c266810b0f5e06ec0d482210a7a14dc2ab81f904e210e424c410b856221fa070c217048e0afc16a85710ae6159429d888104420ac457240d7818e0042064caf1169e23aa063c2af00362f22062cb6f0296069c578849480ff093c5e1407b87f202cc0c385110aae13b414a825b04de08645b740738eee214c3f68bef164501ae05987d8808f032406386c6806b100c1ac837b05ed00b62098ad0802b15b42b882bf04960a6c1694011828e0044016871f0de60054331825300fd00b601686f1002a197c0588034805b0054016865700ee01ea016c01500ee28ac01682530cc20fe459185130b220d641bd8362805b00b400ac0150e3e2b3c367838f0e1a0f3c39583d7008e00cc26d8716802b00543788acf0d9a0e3c1e78b230e4214344e384ad008e1c5200ac015159e1b141c783cf0dda1bd41eb80470066136c377401580d60b0c567838f079e005436486d11646008428686c30baa01cc5cc8beb0d950056161838f1646143428b89c70baa00540628c0f00420a6c0238708818b1b9425686dd008f0f5c0b48046813f2c8c28682c312e22db200acb3f01860fe420684cb071e2e64097847d002a135424d8497072223ba037c25b075d01ae2088b230a1a271c56786d505821c4c1e78733095a1c7403980210dd1004600880c500d61bac32c80b100de035a035c06b013e1bc439283770cbd027e00b809e80d701ac062c7010e3e1bcc123866300ff002c5ce406b80d61bc437f865f0162092403f406b80d61bac32c8bf1016201fa035c15d00d5027e03b8657049a027a035c06b0d8a195c06280e1001601dc467406b848e00b6005807711ad00460a3802d028e00c4008871f0de61c04367806b0e5d004600886cd0d8a1b5436386c901d6085c123816a80230f3c00886ff0dd6035c37d8703058214344e384ad0dfa058401086d880230044389870b00d61bb2008c10b079e059c0b0815f048e004437c86f5093a27120afc01702be18b4377416782ce091c0b641678596059c36b829f15b1059e165821702ce044c14f84cb0dd105b612586d682d7132c089410b82161bc20b3c21716de052c0d486de82bf1c8437a80170e05052e05989871645051e0a5871b028e1c8c39686f702be1c4414a82bd02ce199c1298b6e82cf2d7439a8b230a1a175402a8acd17d61cc20afc14b0dee057c39a872d0da62c8c28689c7177e0154091415f803e051a0a5c1470e461cb40a586f70e22000c373824f15e61cd4161829f16dd052e38886f70e461b4c0a3872d05822bcc39a8b230a1a271c59f80c302be303c0a5415f853e052e2b386e6828f051c3824149857e0a5412d89a101b5051e391872d028e1c6c37b82bf048e234c38841478e46015c39a84cb057e1bdc3888125842e091c089c3f9016609745b7403d848e0a5412d803c82172a04591407d87f2061a03bc0af0166195a03ac0310039014e03b807500aa01f41e183fb110a206c41183f7028e014a03ec84907ee20bc04c885880ef015c00ec3f700fa01d402a807709be21bc41983c305422c7408c85110a1e049418185730ee20074093884d0fce036c40880030f5206a41278bc5056a) (ReplayFast.packedGroup 6 0x134424d83dd006502ae58a8804807b0fdc16483ff052a2c5401e88b916da04ec055880d084e03540718108825f005448a812f105d025e0358097162a1faa04bc06b012e0154430409780d6025c15e829516da01544374097802a245441b406b87f601ac1158015012e2b4c2ec85dd0bc213ac277813307ee26a43ea814508fe0df4046c3fb011904ce04b8ad30bb2132c035822b002a096c1628be4812f01ac115801507f604cc3f380970fb504ce035822b002a096c162821707ee04dc42e80b3163616342ca85650a2e150c207888280d70434082806b15a61784277813313521ed2099c10d020a01ac56985e109de17642c789a9100602cc58d406b84ea01ac00a410d87ba0fec0a0810d00322004095c2af025500664668a7b01aa257c00c410d84ea041440887bd07ea20244c4829516d5041613a806b919a29ec06a801981c60fbc09983dd021a041400c806b1126123450f4141906605043e340bf848e02fa0a2c7db02b21f52003c545000d04ee16184cb0b5e16c42dc85d50a1e13bc187818711860b6413b817082732b4c4e089a8826f21f40a4412f82821f0a095c13502fe2612092c5b10b72143c27780c1180903d607a8688824712b44e480c0810303f43f3403588020fdc0408427058200d2088c5190fb5042e1fe8b1081e302bc056874481db04ac07840e394f604cc4af80d5011e224a06ec0dd10b903860ad86ac81b71ccc26f872081af1c5c59186ee8193014c02a80c9015102d602a80d70169034609d86ce805f00bc07640cd86aa0d5c2d18aad113d011e02382a681931c5c5ca872e817b2c3c59140b580ea1caa054c0530e55025623a83e3012224e426380e302f9013e0298720804f1fc401384df0191009e3f880150e9a0b043d880270fe62db403f829302d61e0a01ac401009d00be4f28b12802b00bc00a87f0805f008c00a87bf002a02f44148095104602a4412847f005e208401a80c7103100be0488475071a241c49c8435005d02a604a80150332030c23f80b50a9a04dc1ea813f033220640688111015223ec3c64095812a005434d4095802a025205ec015003a1c2a04ac2e30f7d02361ac856907520dca00ac015011a008c3fc408d802a1fcc1fa808d012a1fd41be8085093a031c3f7409589be00543f983f5011a04dc0cc80c306fa0d64042837509360bd45d9408d802a009e03a86fa802b025406d80e113a2137429a8a77019a009c04680c313a20afc1fb80bd16aa11f424d83fd002a0df405a85990b3a13ac28784ef0b6626f45918423022a0efc0c0829305a6092c1588778802b206c47d80150f1d038607084df1066005c3e340e1812a036c1fb810b01c2091c12587c7057e019c23f882f0f1e269c46383c1011e23ec23b8379105627b449c410b87fa0fdc15f82d907ce15c41be85d5073e20ca070c095026e04fc0cc80d1057e0f5405480e1049623ec3c980670f1d03861fe83f717160f9c08a837d070205e4048882a81b7008c00e871300ce1c3206bcb230de9033e37980670df1025604a8693012a1a0c06780310d45033e26f8068812b02543d880c5019300c43fc40c587ee137c1618a6c812b031426f8031012903161268944817f0fdc1b3409585c61f1a03dc2c1094d01ce1c68bba80df038428d404187a604e2003c0c30469001600280070fb2053403987e4800f001c0028827029a01cc4184007800a05341ee80550062031c020806f00f6001c10b809500e6217c085883e812b21b4085884a80f702540ab406f800a0f74019849b00620104063805500de1d9c42d885f107e096c03d8807012a12540c6847d16f101ee12d82cf0996085c08384d902ee146c119819280df00140a680730ede21b44e2884a808300140a6886300e621c200cc97b017e0064020406b819e0902022c47906ae2dc410a4007900e03244074005800a001c3ec86f70f8a1f3c15e805500621fa43f687e5093a049c0224007800a001c413881d00aa00c441a883910622c8c00b850d0fee271c2ea80d717d2059c3ac4007800a001c391883f02320154018885f10c6216c077898b031101161fc8038800f001c0028011054201540188bd5008a096c08c816f048e01ac06a823d0ce206e450e849b050a156c2878bdd01c101ae5ea8817099601ea022cbd5109e214c425840509962c8c035850d01aa2b342ea867108fa2eac50e4007800a001c391883f0ece0a64022801f10c601bc0c740458ece20fc391829900aa00c442f806f0089001e0028b7d018a08ac00882a101b601540918145122224244858877056611dc48784390232096c07085090ab605940b18007050503862aa8af909f9036e0028b7d0ec2212c1fc8a4700aa213a062c0c516fa0154091814510ee01ea062c1470e0a091c43c407b80d601ec0a4880e80d71ffc092884a808b218c40b82470189001600287d9104e05843ce81a90e460a8c42d8b2300d60fe42898bc50a7e0ae41134005800a2bcc02287ed0fca036c3a486f70f8a0b0c1fc8a4701c101160028af302c20114388879110720a941618c0f1061011600882a1000a011406dc0d50127006c50e8670808b05840028af300222e14097824f0e7601543d587a707f2291a002c005104e1f640b0879d0352201c12282170296216a002c16100ae00143dd87ed059a0112002c161002206540cb8057000a))) (q (q (ReplayFast.packedGroup 6 0x2a2c37a40298032005402980290e3e01ae3788b230156010a014c01500320fdc029806b004e00a437640158032014c00a86cd0032014c36480d10d8a143c2b989a905b61b2c0b086c2802b006402a8053002a01b4385870d0e1e1bb4591850d0a1e2d742ea85b10e260c3c5af849b02a901b65ae801900a601b406a801900a6008c039837d0e5e04e404987168047014c1fe83f7084e16c42dc850f09de26a404980d6802b00640298015004601aa036c71f02861bc2035c01900a601b4035807d00ea037a03ec0530ae217541be839f0e5d01ae02983fd07ee109c2d885b90a1e13bc05a80750e3e01ac06e407580a60304067406d80a60ff437f86eb0e0e01b404b407386fa018a036c37d0e0101ae23f80bb00d60e7a00ac0150d9101ae2ec85dd09d60232034c06d10120b14420406790aa0f0442c406581d62c54032404f80aa013a031c0550151017601387f6803b053400e4053829a014a028c14d00e9012e56586ba808b2dc4329888c806f06cc3298036808710041fa80bc807b11d4039403b95e202441c6803c80530b040608917009615c200cc031003200ec07183fd07ee00a4061814d01ba132c1678b3f14be020c595851b138e148429180e70a1e16bc2ef8305017e2bf40c28369022e0fb41d5849305c216841e4404187ba02741d0403d88ea0f8c0fb82af019900ee01480c307ee00ec01e84010582026c0c8851b138e143c2b889bd030e2c9416c80411646030410d869d0d2a007c12f89930d75010601e84010052030c1608191138e15c459282930a36143c4de81150b5e026c01d868313520a7c34286790082010c07a403d803200ec01e40438c3a003201dc3f70052030c01d840105822fd40c8851b138e143c2b889bd164a04541498043008a0de404a837d0f6e032c3ee40458a1e2c8c06080271352031c3fe40438802030c1608191138e15c4290851b07ee2c1c1df8bf5008a014420082c10322271c2b88b25053e26a41fb8b07077e007c042804314bd01461be87c0808b0b0416c8b2505260fdc2878187137a2c8c127821b008a26a412f82bb0996007c063884c808b0de43c78381011e0114415403b805200ec02880190e8a00c400c805c80a300c400c80290076019c545806880770064069805100c61d1407d85b909de26a401d8af30e81018e00f801900a20fdc1fe81090702018c2b9850f164604343b44063870226a416d837d0ed21d7c094873880a3041c4f2810e807700643a5873f135201443a0829f027a1cda01ac389007500a60148035016e0ff41fb84270b62143c0708b03094a1f5201ac0350052006401e809b00d603ec3458063003e1a52035c5af0b6216e44e3850f09de26ec4de8b25024204541498a7c807b0fdc05183fd01722c246054035803200a401a80b707fa0fdc01e84270b62143c05380e0806b006401480ed0136100403e809b001623940358035018e1a94059868480fb1a0c34e837d00f903b61fb80ed014703c405140ed87fa0fdc336866b01720422053c3f7161a044204bc3f7084e16c42dc850f09de26f404b8186807b1d0c586866e805300c401480190256037401e80a712e6050c401403d8e861d3c01e876281bb0374081885c81c71d0c0a18762814f25cc3da4029806200a2034c1430e7900f609280fa8053006420e803d01220e341ed803300aa2e8c053841b13de0b9c01440678ea21d14034877080bb1cf4033874a807b04ac00c83dd0066015424d80c707fa28f41fb803d00ba038c213837901f6031c1ee80330922090c4a782951085038e2d785b90baa13bc18789a9023d01761fb8027019603f402e882a807b0fdc071803d01da298c09c83c10eb904ae1748104821f03ec3ab410d871a02445d1805514f2241a084c4270b6216e4277850f030e26f459180970ee1041e39f8b230ead04161ee8671072e2b0a07ec0630f8d00f64d1803d0ee903b63a980690e8d00f63a587550ed60f0401e40e38e7e009c034875a81970b2c0658381010502fe07d882281571434025c9c70baa012c5df40858fa205843c04035935200d42b8407f852a03b201bc2f1074900660188019006e013602a800c806f00dc026838500320df4345404d961a013401b837d00321a7435681390d4a0fec1c080690d6a1a54155867d053e0b6c0798b330ae215cc1b485d50ad20eac187404d806e0064026403781560fec00c80bf07ee00641ee80e3010a01fc01b81390c7a1f2c12a824d0efa000c3db408587ee021434340e387ee1efc042c043010902fe1fb86910fce00ee01d842681570fec58583f7003201f421385b10b72143c27780e1164626f40c380970d7501f658583f70d3a02cc584807c812f132c161863d140a014203fc0370fa901ae07e86ba804b009408d817a803300c400c403d857e02fa00cc3dd007a025c00c806b00aa20f2035c03d003202ac03f806a81570f7404b8b150f9901ae1ee809700aa214200cc3dd012e00f403580ab0f961f2400c80670f6502ae01e806b07f60f7404b807f003220ec05987fb059a00cc24d810f09a101fe1ee80970586006403487fd016601fc4728785169e2bc204bc95f025501ae01e83dd021a08ac095884d10822a2c3e8403d80d6025c01e80ab162a1f5a055c3ff025e0b241ee89a902a615c201ec06b012e0ffc09782c9007a041405581070bb2) (ReplayFast.packedGroup 6 0x96c0b7811900dd010603b818b010a01f4150808701f22d8c01540118592004426585510305008e02d8023009e019460782c105860afc039806316ba0172011c05b0046004e129801316de0b0416182bf008601045ae804a8047011407280b10046007400588e880b7031c044402f815a02cc03f402b83a600aa016c3d70ba500ae015805b00aa00c40298075005e0fe41678a46805700ac016800500c201e4252805280f305340ae802f077e01e40a7805e80f314342ac80ef00aa01d2016c41300560efc216402b805a0f5c1ec802b02320144150800500c2014c03c88b5094900b6016808b000a0182045c0e500a6002c45e40118232278412d811917b5002600480108113002424a408780122df2042c0090d51020e004869881030024358407f80121ae203ec009103901de004883e80eb00243f4407380121d62038c0090ecd01b6004867480d700243e24069801220c2033c0090d410196004882680c7002441c406180121a3a02fc0090f9d016e004874880a700243f2405180121f62027c0090f21012e0048788808f00243bf404380121cea020c0090f5d00fe00487a6807b0024340403b8012199a01bc00910c500d6004887080670024360402f80121fb2015c0090fbd00a600486b10d520a54350400580120012013c24715f500960048b7e804700243ec89dd104d006600c801f80122dea00ec0090fb22ee4358401980121ac434782470d3100561ee80248013002400a80270046006400f8029003a1c2c06286ec8053008c00c801f003a196a012c2af00490066004801500560064014802f009a008c00483c30272197406286ee805f00ac00c802907ee008c026800907861c5432f82c9093a01c2015c1510051009e00f801d003e002401180270cd100a601480090029009609a8087004900a6011802907fe00241fb84250b62143c58e818700ee00ac58886f280570fdc1ff8009084a16c42878185030e2c742dc84ef0b3e132c32b865f058603cc16c825f04360aea014c02b00460fdc00f80090052016c0178a250df202643e8402f87ee007c004866901321aaa015c02307ee007c0048029005e003409f8033013600aa019c01f001219a407b8676805f007c00483fb110a19a458886f880571b543a582a1144900a600f80090d66042c3ed401980a20062013cb0d0df10066004801907ee002400f801500aa1cbc33480330069007e0048053003e0024011801502b9008e0048018803f002400a801f00120064004804700c1002601384df006200240118acb1065009e018800910462b2c011c0090f8e137c3df40098062008c004801d005100260048023006200ac00e800b0c16009a015c02300620074565871e804700c40048023025a00ac01b84df005e1f9a01bc7d5005f12942898591163500ae004812d0056137c040402b815e1f52011c031006e008c0048055018e00341fe802b09be02b4589802f0a2614fc01d8b3102622b2c3cc403b9596019a015c03b04a62c4c01782250a1e0f0415b857316c600ac1498ac5108d00ee565885c806f002407440238062002401184df15961ab2019c3fb07fe1cca015c2950ee500a637884df0df1009e004865f09be19a2011c04b0d21002602a80270062002426f8023106d009e02a80310052007400484df0046036c43787eb00261eb447d82b115e211dc09e808b011e071c5b8885113de00f414a88bb10d5004e127802103520adc0a540098046009c02a815f004600a442c87d7016600c443084cb07ee2c641be835907ba0024020802b023a046c1c680130209009e02a802680530154014402b804620943eb879b0352247c20f83810076215a014c023006200a426f886f106e205400e80db00ca1fac123821710f2044a014c0230062216400e80db004600c44028861059a132c06388250fae201410b883d04b602cc2b2858d1635009e05287208047009c26f803100a2008c06c872e8047009c26f8031074e0f74063803300460e34245848f15862f3c1cb8293056202240da823f131200a41e087e10f46303c4334029807e04043c54023804e00c406383dd09be0e9c014847501222cc41aa80370b460c0401187a90f02005c3c540298062031c1ee8033074e2b0c1f783f1072e00ac22b84710921009e01380510e3e2b2c378402780620e9c1ee80c7004e0e3423a8091166224e400485a3004601a4180879f0f321dec3c687870f2a132c28a402787ba00cc0638031074e2b0c1f783f1072e00ac044845708e223ec00480270782019c56587d2804f08fc01f81010f0d008e048838d174603fc52b82e8802b00640138053002a008c37f40158032014c013871f00be0052013c0270047007c01140278032005402a8053004e1c0c02f8062804f0064011801500a6015c01480270dda048c38440298032005401180570802014c014807f0e2d00a600a840100fe008c029801900ae1bf454586ee8047006402980230e4a0064029801508020154399871300fe1c7437c801900aa014c399872f002a010c1e081690e51008e011801900a6005438f806b009d008e02980190046005406486f3128a093c0b086e2804700a400a801900aa014c011870f172a1c2404f86ec80470054167801907ea0df404180c3004500a600a801900a600a4397805f0e0d00a600c805500a600a4381872100c6)) (q (ReplayFast.packedGroup 4 0x18c01a8013006d00360078023000a006c02c80030016007c22d800c801f122c024400d80062f4c00e88d6800f0f5c0a74003800e00ec0068061000e004401980810586019c001803d004201fa001c00f0006005c041401182ba003a003c007001e2e9c0084007801e001c00a8010800f01fc030800f016600cc04182cd09960184040801915fe009c0118539162e0abc09a8006801f003c0638022802f020403f801700c1003e03f8025007601b41fc8055001e291c033402580da0b2c16382cf01060214579803280470034004801102be03940118089003a0094005801f005206d447c402980a2017c02982bd1711008e0238023007d0096034802300d5007e072802e80230014006803b000a02140028081000a019c002807f057a01840088021056200f2008c00500c20af403f802102d600f2006c029000a00440368005010a0014033814d02ba00cc04082bd00aa0034093849d000a00e41fc807e802300440028030802300a400f80250082096c021807100a22d740568119002200da021c25300550106032825300d5009603b825300bd0076012801c8063002c46b802f815e00bc0294029800a010401880290056010c01b8065174a04640568bd080870a74129807b009900ae015806a80530b1c040803300c2019c01484cb174a) (ReplayFast.packedGroup 1 0x6000401680228007000451580228003001c002800b0006007c00d8057001a031c02c800908e2000446f88e50056130405084cf0526)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16910 : (runProg 6 (evenMask 217) (s16910,get4 s16910 0) p16910).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h39 h42 h62 h80 h88 h103 h106 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u106 Z2361 106) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u122 := (R u126 (R u124 (R u106 Z2984 106) 124) 126)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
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
  have u54 := (R u118 Z2734 118)
  have u117 := (R u126 (R u120 (R u118 Z2762 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2771 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2774 118) 120) 126)
  have good : Claims4 f s16910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5531,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1023,(R u45 Z2386 45),(R Z4086 u102 102)⟩,⟨⟨Z163,(R Z6531 u128 128),Z163,Z163⟩,Z1380,(R u120 Z2818 120),Z4794⟩,⟨⟨Z386,(R (R (R Z7190 u16 16) u80 80) u88 88),Z386,Z386⟩,Z1815,Z3392,(R Z4970 u102 102)⟩,⟨⟨(R Z617 u80 80),(R Z7570 u88 88),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u39 Z2035 39),Z3637,(R Z5326 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5598 u90 90) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1116 u30 30),Z2456,Z4310⟩,⟨⟨Z193,(R Z6805 u128 128),Z193,Z193⟩,Z1425,(R u124 Z3028 124),(R Z4833 u90 90)⟩,⟨⟨Z512,(R (R Z7405 u16 16) u80 80),Z512,Z512⟩,Z1832,Z3465,(R Z5006 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7691,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3725,Z5376⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5662 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1198 u85 85) u88 88) u95 95),(R u49 Z2531 49),(R (R Z4434 u90 90) u102 102)⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R Z6847 u128 128),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,(R u29 Z1556 29),(R (R u124 (R Z3100 u122 122) 124) u128 128),Z4897⟩,⟨⟨Z559,(R (R (R (R Z7431 u16 16) u80 80) u88 88) u122 122),Z559,Z559⟩,Z1855,Z3533,(R Z5210 u86 86)⟩,⟨Z960,Z2247,Z3799,(R (R (R Z5434 u86 86) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5742 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1315,(R u113 Z2617 113),Z4741⟩,⟨⟨(R Z350 u103 103),(R (R (R Z6943 u16 16) u80 80) u122 122),(R Z350 u103 103),(R Z350 u103 103)⟩,(R u49 (R u1 Z1679 1) 49),(R (R (R Z3285 u56 56) u60 60) u62 62),Z4942⟩,⟨⟨Z585,(R (R Z7475 u16 16) u80 80),Z585,Z585⟩,(R Z1947 u54 54),Z3582,Z5253⟩,⟨Z998,(R u124 Z2287 124),Z3886,(R Z5472 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5541 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1030,(R u45 (R u39 Z2396 39) 45),(R Z4194 u86 86)⟩,⟨⟨Z167,(R (R Z6733 u16 16) u80 80),Z167,Z167⟩,Z1394,(R u120 (R u118 Z2867 118) 120),(R Z4803 u86 86)⟩,⟨⟨(R Z402 u88 88),(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z402 u88 88),(R Z402 u88 88)⟩,Z1820,Z3433,(R Z4979 u90 90)⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),Z7578,(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,Z2045,Z3647,Z5335⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5607 u90 90) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1121 u30 30) u54 54),(R (R Z2482 u110 110) u128 128),(R (R Z4326 u86 86) u96 96)⟩,⟨⟨(R u65 Z233 65),Z6810,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1439 u60 60),(R u124 Z3032 124),Z4844⟩,⟨⟨Z528,(R (R Z7412 u16 16) u80 80),Z528,Z528⟩,Z1836,Z3491,Z5020⟩,⟨⟨Z894,(R Z7740 u128 128),Z894,Z894⟩,Z2191,Z3738,(R Z5389 u102 102)⟩⟩,⟨⟨⟨Z88,(R Z5674 u102 102),Z88,Z88⟩,Z1204,(R u49 Z2579 49),Z4510⟩,⟨⟨(R u39 Z310 39),(R Z6868 u128 128),(R u39 Z310 39),(R u39 Z310 39)⟩,(R u29 Z1566 29),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R Z4924 u90 90)⟩,⟨⟨Z563,(R (R Z7438 u16 16) u80 80),Z563,Z563⟩,Z1859,Z3540,(R Z5217 u86 86)⟩,⟨Z985,(R (R Z2266 u42 42) u60 60),Z3843,(R (R Z5443 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5774,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1322,(R Z2651 u56 56),Z4750⟩,⟨⟨Z356,(R Z6947 u88 88),Z356,Z356⟩,(R u113 (R u65 Z1705 65) 113),Z3328,Z4951⟩,⟨⟨Z593,(R (R (R Z7488 u16 16) u80 80) u128 128),Z593,Z593⟩,(R u39 Z1980 39),Z3594,(R Z5268 u102 102)⟩,⟨Z1002,(R u45 Z2300 45),Z3994,(R Z5494 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5558 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1037 u88 88),(R u109 Z2411 109),Z4250⟩,⟨⟨Z185,(R (R Z6779 u16 16) u80 80),Z185,Z185⟩,(R (R Z1412 u89 89) u95 95),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z4812 u86 86)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z7304 u16 16) u80 80) u122 122),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1824,Z3454,(R Z4986 u90 90)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z7617 u128 128),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,Z2083,Z3675,(R Z5347 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5620 u90 90) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1155,(R (R (R Z2487 u80 80) u110 110) u128 128),(R Z4366 u86 86)⟩,⟨⟨Z263,(R Z6821 u88 88),Z263,Z263⟩,(R u124 Z1459 124),Z3037,(R Z4854 u96 96)⟩,⟨⟨Z541,(R (R Z7421 u16 16) u80 80),Z541,Z541⟩,Z1846,Z3500,Z5042⟩,⟨⟨Z907,(R Z7775 u128 128),Z907,Z907⟩,Z2199,Z3759,(R (R Z5418 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5697,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1213,(R u113 Z2603 113),Z4570⟩,⟨⟨Z331,(R (R Z6902 u16 16) u80 80),Z331,Z331⟩,Z1624,Z3234,Z4931⟩,⟨⟨Z568,(R (R Z7451 u16 16) u80 80),Z568,Z568⟩,Z1863,Z3546,(R Z5226 u102 102)⟩,⟨Z990,(R u124 (R u106 Z2271 106) 124),Z3868,(R Z5453 u86 86)⟩⟩,⟨⟨⟨Z141,(R Z5810 u102 102),Z141,Z141⟩,(R Z1329 u30 30),(R u124 (R u120 Z2659 120) 124),(R Z4775 u102 102)⟩,⟨⟨Z365,(R (R (R Z7070 u16 16) u80 80) u88 88),Z365,Z365⟩,(R u106 Z1753 106),Z3351,(R (R Z4955 u86 86) u96 96)⟩,⟨⟨Z605,(R Z7500 u128 128),Z605,Z605⟩,(R u39 Z1996 39),Z3614,(R Z5284 u102 102)⟩,⟨Z1006,(R u109 Z2322 109),(R Z4014 u102 102),(R (R Z5510 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5587 u90 90) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1096,(R u109 Z2424 109),Z4266⟩,⟨⟨Z189,(R (R Z6791 u16 16) u80 80),Z189,Z189⟩,Z1416,(R (R (R Z2967 u42 42) u60 60) u62 62),Z4821⟩,⟨⟨(R u14 Z471 14),(R (R Z7398 u16 16) u80 80),(R u14 Z471 14),(R u14 Z471 14)⟩,Z1828,Z3460,Z4996⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z7651 u88 88) u128 128),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,(R u106 Z2171 106),Z3682,(R (R Z5364 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5646 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1172,(R u49 Z2524 49),Z4402⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z6829,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,(R u29 Z1477 29),(R u124 Z3086 124),(R Z4871 u102 102)⟩,⟨⟨Z548,(R (R (R Z7426 u16 16) u80 80) u88 88),Z548,Z548⟩,Z1851,Z3527,(R Z5199 u102 102)⟩,⟨Z936,Z2236,Z3764,(R Z5425 u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5719 u96 96) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1226 u56 56),(R u113 Z2613 113),Z4737⟩,⟨⟨Z343,(R (R Z6935 u16 16) u80 80),Z343,Z343⟩,(R (R Z1630 u16 16) u30 30),(R (R (R Z3260 u95 95) u125 125) u128 128),Z4938⟩,⟨⟨Z575,(R (R Z7466 u16 16) u80 80),Z575,Z575⟩,(R u45 (R u39 Z1873 39) 45),Z3572,(R Z5242 u90 90)⟩,⟨Z994,(R u124 (R u106 Z2282 106) 124),Z3882,(R (R Z5459 u86 86) u96 96)⟩⟩,⟨⟨⟨Z159,(R (R (R Z6303 u16 16) u80 80) u88 88),Z159,Z159⟩,Z1368,(R u120 Z2673 120),(R Z4784 u86 86)⟩,⟨⟨(R Z377 u16 16),(R Z7136 u128 128),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1789,Z3357,(R Z4965 u86 86)⟩,⟨⟨(R Z613 u80 80),(R (R Z7509 u88 88) u122 122),(R Z613 u80 80),(R Z613 u80 80)⟩,Z2030,Z3620,(R (R Z5314 u86 86) u90 90)⟩,⟨Z1011,(R u45 (R u14 Z2338 14) 45),(R Z4062 u86 86),(R Z5520 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5533 u96 96) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1024,(R u45 (R u39 Z2393 39) 45),Z4102⟩,⟨⟨Z164,(R (R Z6707 u122 122) u128 128),Z164,Z164⟩,Z1381,(R u120 Z2820 120),(R (R Z4800 u86 86) u90 90)⟩,⟨⟨Z392,(R (R Z7200 u16 16) u80 80),Z392,Z392⟩,(R Z1817 u103 103),Z3393,Z4973⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R Z7571 u88 88),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,(R u39 Z2037 39),Z3639,(R Z5327 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5599 u90 90) u96 96) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1117 u30 30) u54 54),(R Z2457 u16 16),(R Z4314 u86 86)⟩,⟨⟨(R u1 Z195 1),(R Z6806 u88 88),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1427,(R u124 Z3029 124),(R Z4837 u90 90)⟩,⟨⟨Z518,(R (R Z7409 u16 16) u80 80),Z518,Z518⟩,Z1833,Z3467,(R Z5007 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7699,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3726,Z5381⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5663 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1199 u88 88) u95 95),(R u49 Z2532 49),(R Z4450 u90 90)⟩,⟨⟨Z300,(R Z6855 u128 128),Z300,Z300⟩,(R u29 Z1557 29),(R (R u124 (R Z3101 u122 122) 124) u128 128),Z4921⟩,⟨⟨Z560,(R (R (R Z7432 u16 16) u80 80) u88 88),Z560,Z560⟩,Z1856,Z3534,(R (R Z5211 u86 86) u96 96)⟩,⟨Z967,Z2249,Z3800,(R (R Z5437 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5746 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1316,Z2628,(R Z4742 u102 102)⟩,⟨⟨(R Z351 u103 103),(R (R Z6944 u16 16) u80 80),(R Z351 u103 103),(R Z351 u103 103)⟩,(R u113 (R u65 Z1695 65) 113),Z3319,(R Z4943 u102 102)⟩,⟨⟨(R Z586 u16 16),(R (R Z7477 u16 16) u80 80),(R Z586 u16 16),(R Z586 u16 16)⟩,(R Z1948 u54 54),Z3585,(R (R Z5259 u96 96) u102 102)⟩,⟨Z999,(R u124 Z2288 124),Z3888,(R (R Z5475 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5546,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1031,(R u45 (R u39 Z2397 39) 45),Z4198⟩,⟨⟨Z175,(R Z6747 u128 128),Z175,Z175⟩,(R (R Z1407 u89 89) u95 95),(R u120 (R u118 Z2869 118) 120),(R (R Z4804 u86 86) u102 102)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z7296 u16 16) u80 80),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,Z1821,Z3434,(R (R Z4980 u90 90) u96 96)⟩,⟨⟨Z724,(R Z7587 u128 128),Z724,Z724⟩,(R u120 Z2073 120),Z3649,Z5339⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5608 u90 90) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1148,(R (R Z2483 u80 80) u110 110),(R Z4330 u86 86)⟩,⟨⟨Z247,Z6811,Z247,Z247⟩,Z1447,(R u124 Z3033 124),Z4848⟩,⟨⟨Z531,(R (R Z7415 u16 16) u80 80),Z531,Z531⟩,Z1837,Z3495,(R Z5023 u102 102)⟩,⟨⟨Z901,(R Z7747 u128 128),Z901,Z901⟩,Z2192,Z3741,Z5403⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5675 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1206,(R u49 Z2587 49),(R (R Z4518 u96 96) u102 102)⟩,⟨⟨(R u39 Z320 39),(R Z6880 u128 128),(R u39 Z320 39),(R u39 Z320 39)⟩,(R u29 Z1567 29),(R u45 (R u29 Z3121 29) 45),Z4925⟩,⟨⟨Z564,(R (R (R Z7441 u16 16) u80 80) u122 122),Z564,Z564⟩,Z1860,Z3542,(R Z5221 u86 86)⟩,⟨Z986,(R Z2267 u60 60),Z3854,(R (R Z5445 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5778,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1323,(R Z2652 u60 60),(R Z4769 u86 86)⟩,⟨⟨Z357,(R Z6971 u88 88),Z357,Z357⟩,Z1712,Z3335,(R Z4952 u86 86)⟩,⟨⟨Z594,(R Z7489 u88 88),Z594,Z594⟩,(R u39 Z1983 39),Z3595,Z5276⟩,⟨Z1003,(R u45 Z2304 45),(R Z3998 u90 90),(R Z5498 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5572,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1040 u88 88),(R u109 Z2412 109),(R Z4254 u86 86)⟩,⟨⟨Z186,(R (R Z6780 u16 16) u80 80),Z186,Z186⟩,Z1413,(R u49 Z2907 49),(R Z4813 u90 90)⟩,⟨⟨(R u65 Z434 65),(R (R Z7305 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1825,Z3455,(R Z4990 u90 90)⟩,⟨⟨(R Z750 u13 13),(R Z7636 u88 88),(R Z750 u13 13),(R Z750 u13 13)⟩,(R Z2107 u42 42),Z3677,(R Z5351 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5624 u90 90) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1158,(R u49 Z2490 49),(R Z4370 u90 90)⟩,⟨⟨(R u14 Z267 14),(R Z6822 u88 88),(R u14 Z267 14),(R u14 Z267 14)⟩,(R (R Z1460 u90 90) u96 96),Z3042,(R Z4858 u96 96)⟩,⟨⟨Z543,(R (R (R Z7423 u16 16) u80 80) u88 88),Z543,Z543⟩,Z1847,Z3505,Z5046⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z7781 u128 128),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,Z2224,Z3761,(R Z5419 u86 86)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5701,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1215,(R u113 Z2604 113),Z4734⟩,⟨⟨Z332,(R (R Z6932 u16 16) u80 80),Z332,Z332⟩,(R (R Z1627 u16 16) u30 30),Z3235,Z4932⟩,⟨⟨Z569,(R (R (R Z7452 u16 16) u80 80) u128 128),Z569,Z569⟩,Z1864,Z3547,Z5229⟩,⟨Z991,(R u106 Z2272 106),Z3875,(R (R Z5454 u86 86) u96 96)⟩⟩,⟨⟨⟨Z146,Z5856,Z146,Z146⟩,(R Z1330 u30 30),(R u120 Z2660 120),Z4778⟩,⟨⟨Z366,(R (R Z7071 u16 16) u80 80),Z366,Z366⟩,(R (R Z1761 u102 102) u114 114),Z3352,(R (R Z4957 u86 86) u102 102)⟩,⟨⟨Z606,(R Z7501 u88 88),Z606,Z606⟩,(R u39 Z1998 39),Z3615,Z5298⟩,⟨Z1007,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z4030,(R (R Z5512 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5589 u90 90) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1098,(R Z2433 u103 103),(R Z4270 u96 96)⟩,⟨⟨Z190,(R Z6794 u88 88),Z190,Z190⟩,Z1418,Z2999,(R (R Z4827 u90 90) u96 96)⟩,⟨⟨(R u106 Z489 106),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1829,Z3462,Z4997⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u95 95),(R Z7667 u88 88),(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,(R u106 Z2177 106),Z3684,(R Z5367 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5654 u96 96) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1193,(R u49 Z2525 49),Z4418⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z6830,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,(R (R u29 (R Z1483 u13 13) 29) u30 30),(R u124 Z3087 124),(R Z4875 u102 102)⟩,⟨⟨Z550,(R (R (R Z7427 u16 16) u80 80) u88 88),Z550,Z550⟩,Z1852,Z3528,Z5203⟩,⟨Z941,Z2239,Z3793,(R Z5426 u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5720 u96 96) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u29 Z1255 29),(R u113 Z2614 113),(R Z4738 u90 90)⟩,⟨⟨Z347,(R (R Z6939 u16 16) u80 80),Z347,Z347⟩,(R (R Z1632 u16 16) u30 30),(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z4939 u90 90)⟩,⟨⟨Z579,(R (R Z7470 u16 16) u80 80),Z579,Z579⟩,(R u45 (R u39 Z1886 39) 45),Z3574,(R Z5246 u90 90)⟩,⟨Z995,(R u106 Z2283 106),Z3883,(R (R Z5463 u86 86) u96 96)⟩⟩,⟨⟨⟨Z160,(R (R Z6343 u16 16) u80 80),Z160,Z160⟩,Z1370,(R u124 Z2674 124),Z4789⟩,⟨⟨(R Z379 u16 16),(R Z7157 u128 128),(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1812 u103 103),Z3359,(R Z4966 u90 90)⟩,⟨⟨(R Z614 u80 80),(R (R Z7511 u88 88) u128 128),(R Z614 u80 80),(R Z614 u80 80)⟩,(R u39 Z2031 39),Z3632,(R (R Z5316 u86 86) u96 96)⟩,⟨Z1017,(R u45 Z2383 45),Z4066,(R Z5521 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5536 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1025,(R u45 Z2394 45),Z4118⟩,⟨⟨Z165,(R (R Z6716 u16 16) u80 80),Z165,Z165⟩,Z1382,(R u120 Z2822 120),(R Z4801 u86 86)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z7201 u16 16) u80 80) u128 128),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,Z1818,Z3395,Z4974⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z7572 u88 88),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,(R u39 Z2039 39),Z3641,Z5328⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5602 u90 90) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1119 u30 30) u54 54),(R Z2458 u16 16),(R (R Z4318 u86 86) u90 90)⟩,⟨⟨(R Z218 u13 13),Z6807,(R Z218 u13 13),(R Z218 u13 13)⟩,Z1430,(R u124 Z3030 124),(R Z4840 u102 102)⟩,⟨⟨Z519,(R (R (R Z7410 u16 16) u80 80) u128 128),Z519,Z519⟩,Z1834,Z3488,(R Z5011 u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7711 u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3729,(R Z5384 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5667,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1202,(R u49 Z2576 49),(R Z4466 u90 90)⟩,⟨⟨Z308,(R Z6862 u128 128),Z308,Z308⟩,(R u29 Z1564 29),(R u124 (R Z3102 u122 122) 124),(R Z4922 u86 86)⟩,⟨⟨Z561,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),Z561,Z561⟩,Z1857,Z3536,(R (R Z5213 u86 86) u102 102)⟩,⟨Z968,Z2260,Z3823,(R (R Z5438 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5755 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1317,(R (R Z2649 u56 56) u60 60),Z4745⟩,⟨⟨Z353,(R (R (R Z6945 u16 16) u80 80) u128 128),Z353,Z353⟩,(R u113 (R u65 Z1701 65) 113),Z3320,Z4946⟩,⟨⟨(R Z588 u16 16),(R (R Z7484 u16 16) u80 80),(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1949 u54 54),Z3589,(R Z5262 u96 96)⟩,⟨Z1000,(R u45 Z2297 45),Z3986,(R (R Z5476 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5553 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1035,(R u45 Z2398 45),(R Z4202 u90 90)⟩,⟨⟨Z178,(R Z6763 u128 128),Z178,Z178⟩,(R (R Z1408 u89 89) u95 95),(R u120 Z2872 120),(R Z4807 u86 86)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z7298 u16 16) u80 80),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,Z1822,Z3451,(R (R Z4982 u90 90) u102 102)⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z7596 u128 128),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,(R u120 Z2075 120),Z3671,(R (R Z5341 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5611 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1149,(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R Z4334 u86 86) u102 102)⟩,⟨⟨(R u14 Z261 14),(R Z6817 u128 128),(R u14 Z261 14),(R u14 Z261 14)⟩,(R u124 Z1448 124),(R u124 Z3034 124),(R (R Z4850 u96 96) u102 102)⟩,⟨⟨Z536,(R (R Z7416 u16 16) u80 80),Z536,Z536⟩,Z1838,Z3496,(R Z5024 u102 102)⟩,⟨⟨Z904,(R Z7753 u128 128),Z904,Z904⟩,Z2197,Z3756,Z5407⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5679 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1209,(R u49 Z2588 49),(R Z4534 u96 96)⟩,⟨⟨Z328,(R (R Z6882 u122 122) u128 128),Z328,Z328⟩,(R u29 Z1568 29),(R u45 (R u29 Z3124 29) 45),(R Z4926 u96 96)⟩,⟨⟨Z565,(R (R Z7442 u16 16) u80 80),Z565,Z565⟩,Z1861,Z3543,(R Z5222 u90 90)⟩,⟨Z988,(R (R Z2268 u42 42) u60 60),Z3861,(R Z5448 u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5802 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1327,(R (R Z2653 u56 56) u60 60),(R Z4771 u90 90)⟩,⟨⟨Z359,(R (R Z7068 u16 16) u80 80),Z359,Z359⟩,Z1735,Z3337,(R (R Z4953 u86 86) u90 90)⟩,⟨⟨Z599,Z7490,Z599,Z599⟩,(R u39 Z1984 39),Z3596,(R Z5279 u102 102)⟩,⟨Z1004,(R u45 (R Z2312 u13 13) 45),Z4002,(R Z5502 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5576,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1041 u88 88),(R u109 Z2420 109),Z4258⟩,⟨⟨Z187,(R (R (R Z6781 u16 16) u80 80) u88 88),Z187,Z187⟩,Z1414,(R u113 Z2933 113),(R Z4817 u102 102)⟩,⟨⟨Z459,(R Z7361 u128 128),Z459,Z459⟩,Z1826,Z3456,(R Z4991 u96 96)⟩,⟨⟨Z768,(R Z7639 u88 88),Z768,Z768⟩,(R u109 (R u106 Z2110 106) 109),Z3679,(R Z5352 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5638 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1169,(R u113 Z2512 113),Z4374⟩,⟨⟨Z270,(R Z6823 u88 88),Z270,Z270⟩,(R u29 Z1473 29),Z3044,(R Z4859 u102 102)⟩,⟨⟨Z544,(R (R (R Z7424 u16 16) u80 80) u88 88),Z544,Z544⟩,Z1848,Z3506,Z5050⟩,⟨⟨(R (R (R Z931 u86 86) u90 90) u114 114),(R Z7802 u128 128),(R (R (R Z931 u86 86) u90 90) u114 114),(R (R (R Z931 u86 86) u90 90) u114 114)⟩,Z2233,Z3762,(R (R Z5420 u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5708 u96 96) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1218,(R u113 Z2605 113),Z4735⟩,⟨⟨Z334,(R (R Z6933 u16 16) u80 80),Z334,Z334⟩,(R Z1628 u30 30),Z3237,Z4936⟩,⟨⟨Z573,(R (R Z7459 u16 16) u80 80),Z573,Z573⟩,Z1869,Z3564,Z5234⟩,⟨Z992,(R u124 Z2278 124),Z3880,(R (R (R Z5455 u86 86) u96 96) u102 102)⟩⟩,⟨⟨⟨Z147,(R (R Z6175 u16 16) u80 80),Z147,Z147⟩,Z1360,(R u124 (R u120 Z2671 120) 124),Z4779⟩,⟨⟨Z372,(R (R Z7080 u16 16) u80 80),Z372,Z372⟩,Z1765,Z3353,(R Z4960 u86 86)⟩,⟨⟨Z611,(R Z7505 u88 88),Z611,Z611⟩,(R u39 Z1999 39),Z3618,Z5302⟩,⟨Z1008,(R u45 Z2331 45),Z4046,(R Z5515 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5593 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1101,Z2435,Z4274⟩,⟨⟨Z191,Z6795,Z191,Z191⟩,Z1419,Z3018,(R (R Z4829 u90 90) u102 102)⟩,⟨⟨(R u106 Z500 106),(R (R Z7400 u16 16) u80 80),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1830,Z3463,Z5001⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u95 95),(R (R Z7672 u88 88) u128 128),(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),Z3688,(R Z5368 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5657 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1195 u85 85) u88 88) u95 95),(R u49 Z2526 49),(R Z4422 u90 90)⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z6832,(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,(R u29 Z1554 29),(R u124 Z3098 124),Z4889⟩,⟨⟨Z555,(R (R (R Z7428 u16 16) u80 80) u88 88),Z555,Z555⟩,Z1853,Z3530,(R Z5208 u86 86)⟩,⟨Z957,Z2240,Z3794,(R Z5430 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5724 u96 96) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1309,(R u113 Z2615 113),Z4739⟩,⟨⟨(R Z348 u103 103),(R (R Z6940 u16 16) u80 80),(R Z348 u103 103),(R Z348 u103 103)⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z3263 u95 95) u125 125),Z4940⟩,⟨⟨Z580,(R (R Z7472 u16 16) u80 80),Z580,Z580⟩,(R (R (R Z1920 u102 102) u103 103) u117 117),Z3575,Z5248⟩,⟨Z996,(R u124 (R u106 Z2284 106) 124),Z3884,(R (R Z5464 u86 86) u102 102)⟩⟩,⟨⟨⟨Z161,(R (R (R Z6347 u16 16) u80 80) u128 128),Z161,Z161⟩,Z1374,Z2787,(R Z4790 u102 102)⟩,⟨⟨Z380,(R (R Z7188 u16 16) u80 80),Z380,Z380⟩,(R Z1813 u103 103),Z3366,Z4967⟩,⟨⟨Z615,Z7546,Z615,Z615⟩,(R u39 Z2032 39),Z3633,(R (R Z5318 u86 86) u102 102)⟩,⟨Z1018,(R u45 (R u39 Z2384 39) 45),(R Z4070 u90 90),(R Z5523 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5537 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1029,(R u45 Z2395 45),Z4190⟩,⟨⟨Z166,Z6717,Z166,Z166⟩,Z1383,(R (R Z2839 u103 103) u117 117),(R (R Z4802 u86 86) u96 96)⟩,⟨⟨(R Z401 u80 80),(R Z7277 u128 128),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1819,Z3422,Z4978⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R Z7577 u88 88) u128 128),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,Z2043,Z3642,(R Z5329 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5603 u90 90) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1120 u30 30) u54 54),(R Z2459 u16 16),(R Z4322 u86 86)⟩,⟨⟨(R u65 Z221 65),Z6808,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1437 u60 60),(R u124 Z3031 124),Z4843⟩,⟨⟨Z522,(R (R (R Z7411 u16 16) u80 80) u88 88),Z522,Z522⟩,Z1835,Z3489,Z5015⟩,⟨⟨Z883,Z7712,Z883,Z883⟩,Z2189,Z3735,(R Z5385 u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5671,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1203,(R u49 Z2578 49),(R Z4470 u96 96)⟩,⟨⟨(R u39 Z309 39),Z6863,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u29 Z1565 29),(R (R u124 Z3103 124) u128 128),Z4923⟩,⟨⟨Z562,(R (R Z7435 u16 16) u80 80),Z562,Z562⟩,Z1858,Z3538,(R Z5216 u86 86)⟩,⟨Z969,(R Z2264 u42 42),Z3830,(R (R Z5442 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5760 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1321,(R (R Z2650 u56 56) u60 60),Z4746⟩,⟨⟨Z354,Z6946,Z354,Z354⟩,(R u113 (R u65 Z1704 65) 113),Z3324,Z4947⟩,⟨⟨(R Z591 u16 16),(R (R (R Z7486 u16 16) u80 80) u122 122),(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1950 u54 54),Z3591,(R Z5263 u96 96)⟩,⟨Z1001,(R u45 Z2299 45),(R Z3990 u86 86),(R (R Z5480 u86 86) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5554 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1036 u88 88),(R u109 Z2409 109),(R Z4210 u96 96)⟩,⟨⟨Z184,(R Z6778 u128 128),Z184,Z184⟩,(R (R Z1409 u89 89) u95 95),(R u120 (R u118 Z2878 118) 120),(R Z4808 u86 86)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z7301 u16 16) u80 80),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,Z1823,Z3452,(R Z4985 u90 90)⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z7612,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R u120 Z2076 120),Z3672,(R (R Z5343 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5619 u90 90) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1154,(R (R (R Z2485 u80 80) u110 110) u128 128),(R Z4350 u86 86)⟩,⟨⟨(R u14 Z262 14),(R Z6818 u88 88),(R u14 Z262 14),(R u14 Z262 14)⟩,(R u124 Z1449 124),(R u124 Z3035 124),(R Z4853 u96 96)⟩,⟨⟨Z539,(R (R Z7417 u16 16) u80 80),Z539,Z539⟩,Z1845,Z3498,(R Z5028 u102 102)⟩,⟨⟨Z906,(R Z7765 u128 128),Z906,Z906⟩,Z2198,Z3758,Z5411⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5693,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1212,(R u49 Z2591 49),(R Z4550 u96 96)⟩,⟨⟨Z329,(R (R Z6886 u16 16) u80 80),Z329,Z329⟩,(R u29 Z1569 29),Z3216,(R Z4928 u102 102)⟩,⟨⟨Z567,(R (R (R Z7443 u16 16) u80 80) u128 128),Z567,Z567⟩,Z1862,Z3545,(R Z5224 u96 96)⟩,⟨Z989,(R u106 Z2269 106),Z3866,(R Z5449 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5806 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1328 u30 30),(R (R Z2654 u56 56) u60 60),(R Z4773 u96 96)⟩,⟨⟨Z360,(R (R Z7069 u16 16) u80 80),Z360,Z360⟩,(R Z1736 u42 42),Z3339,(R Z4954 u86 86)⟩,⟨⟨Z600,Z7494,Z600,Z600⟩,(R u39 Z1987 39),Z3613,(R Z5280 u102 102)⟩,⟨Z1005,(R u109 Z2318 109),(R Z4006 u96 96),(R Z5509 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5580,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u29 Z1044 29),(R u109 Z2421 109),(R Z4262 u90 90)⟩,⟨⟨Z188,(R (R Z6787 u16 16) u80 80),Z188,Z188⟩,Z1415,(R (R (R Z2942 u89 89) u122 122) u125 125),Z4820⟩,⟨⟨(R u14 Z465 14),(R Z7382 u128 128),(R u14 Z465 14),(R u14 Z465 14)⟩,Z1827,Z3458,(R Z4993 u102 102)⟩,⟨⟨(R (R (R Z771 u77 77) u80 80) u95 95),(R Z7641 u88 88),(R (R (R Z771 u77 77) u80 80) u95 95),(R (R (R Z771 u77 77) u80 80) u95 95)⟩,(R u109 (R u106 Z2115 106) 109),Z3680,Z5358⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5642 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1170,(R (R (R u113 Z2521 113) u114 114) u117 117),(R Z4378 u96 96)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z6828 u88 88) u128 128),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,(R u29 Z1474 29),Z3051,(R Z4870 u102 102)⟩,⟨⟨Z545,(R (R (R Z7425 u16 16) u80 80) u88 88),Z545,Z545⟩,Z1850,Z3510,(R Z5193 u86 86)⟩,⟨⟨(R (R (R Z934 u86 86) u90 90) u114 114),(R (R Z7816 u122 122) u128 128),(R (R (R Z934 u86 86) u90 90) u114 114),(R (R (R Z934 u86 86) u90 90) u114 114)⟩,Z2235,Z3763,(R (R Z5422 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5711 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1224 u56 56),(R u113 Z2612 113),(R Z4736 u86 86)⟩,⟨⟨Z340,(R (R (R Z6934 u16 16) u80 80) u88 88),Z340,Z340⟩,(R (R Z1629 u16 16) u30 30),(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z4937 u86 86)⟩,⟨⟨Z574,(R (R (R Z7460 u16 16) u80 80) u128 128),Z574,Z574⟩,Z1870,Z3566,(R (R Z5238 u90 90) u102 102)⟩,⟨Z993,(R u124 (R u106 Z2280 106) 124),Z3881,(R (R Z5458 u86 86) u96 96)⟩⟩,⟨⟨⟨Z148,(R (R Z6235 u16 16) u80 80),Z148,Z148⟩,Z1364,(R u124 (R u120 Z2672 120) 124),Z4783⟩,⟨⟨(R Z374 u16 16),(R (R (R Z7081 u16 16) u80 80) u128 128),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u39 Z1770 39),Z3355,(R Z4961 u86 86)⟩,⟨⟨(R Z612 u80 80),(R Z7506 u88 88),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u39 Z2001 39),Z3619,Z5306⟩,⟨Z1009,(R u45 (R u14 Z2333 14) 45),Z4058,(R Z5516 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5597 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1107,Z2452,Z4294⟩,⟨⟨Z192,Z6799,Z192,Z192⟩,Z1424,(R u124 Z3026 124),(R Z4832 u90 90)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z7403 u16 16) u80 80),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,Z1831,Z3464,(R (R Z5003 u96 96) u102 102)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7688,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R u106 Z2184 106) u110 110),Z3697,(R Z5372 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5658 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1196 u85 85) u88 88) u95 95),(R u49 Z2530 49),(R (R Z4426 u90 90) u96 96)⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z6833,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,(R u29 Z1555 29),(R (R u124 (R Z3099 u122 122) 124) u128 128),Z4893⟩,⟨⟨Z557,(R (R (R Z7430 u16 16) u80 80) u88 88),Z557,Z557⟩,Z1854,Z3531,(R (R Z5209 u86 86) u90 90)⟩,⟨Z959,Z2242,Z3797,(R (R (R Z5432 u86 86) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5738 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1310,(R u113 Z2616 113),(R Z4740 u96 96)⟩,⟨⟨(R Z349 u103 103),(R (R Z6942 u16 16) u80 80),(R Z349 u103 103),(R Z349 u103 103)⟩,(R u49 (R u1 Z1675 1) 49),Z3274,(R Z4941 u96 96)⟩,⟨⟨Z581,(R (R (R Z7473 u16 16) u80 80) u128 128),Z581,Z581⟩,Z1937,Z3581,(R Z5249 u102 102)⟩,⟨Z997,(R u124 Z2285 124),Z3885,(R Z5468 u86 86)⟩⟩,⟨⟨⟨Z162,(R Z6451 u88 88),Z162,Z162⟩,Z1377,(R u39 Z2807 39),Z4793⟩,⟨⟨Z383,(R (R Z7189 u16 16) u80 80),Z383,Z383⟩,(R Z1814 u103 103),Z3375,(R Z4968 u96 96)⟩,⟨⟨(R Z616 u80 80),(R Z7567 u88 88),(R Z616 u80 80),(R Z616 u80 80)⟩,(R u39 Z2034 39),Z3635,(R Z5322 u86 86)⟩,⟨Z1019,(R u45 Z2385 45),(R Z4078 u96 96),Z5527⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16910 ok16910)
