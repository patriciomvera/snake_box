import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s36649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358904033) (lf 7969885227341442498568) (lf 57349)) (node (lf 2751766537) (lf 1144003926019784732) (lf 2751766537) (lf 2751766537)) (node (lf 48933166948361) (lf 139650862661696) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 137997836386312) (lf 7315693605) (lf 7315693605))) (node (node (lf 1122313) (lf 3162411) (lf 140747554979862) (lf 1122313)) (node (lf 532527) (lf 918841538044854318) (lf 532527) (lf 532527)) (node (lf 1958031) (lf 7895990176750040891422) (lf 1958031) (lf 1958031)) (node (lf 1941613) (lf 1044920335231418382) (lf 1941613) (lf 1941613))) (node (node (lf 14161436819) (lf 3473761) (lf 8707755023276515573828) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1135019264605519939) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 9371900844932887904296) (lf 135804116164807) (lf 135804116164807)) (node (lf 16175194345) (lf 828753601303609382) (lf 16175194345) (lf 16175194345))) (node (node (lf 86441664369572064459407374) (lf 11543085091) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325175) (lf 138549069316126) (lf 17114325175) (lf 17114325175)) (node (lf 16980353181) (lf 9298239972726016966702) (lf 16980353181) (lf 16980353181)) (node (lf 16577896681) (lf 1044953871208480856) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1335431) (lf 3227907) (lf 7969633027961332547596) (lf 1335431)) (node (lf 1044936279962468488) (lf 1144001175226966046) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638012101) (lf 131955623329876) (lf 15638012101) (lf 15638012101)) (node (lf 7986864231) (lf 1130533257969762312) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476770955) (lf 3350935) (lf 140748628738084) (lf 11476770955)) (node (lf 3691405331) (lf 954870335466537012) (lf 3691405331) (lf 3691405331)) (node (lf 5839167571) (lf 6420241649148895789096) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091621) (lf 1130512368053829652) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 810733704834072708) (lf 3195245) (lf 8707836089169320017990) (lf 810733704834072708)) (node (lf 12416622761) (lf 1080981565829988419) (lf 12416622761) (lf 12416622761)) (node (lf 1549291054346977364) (lf 7822230229749414133804) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2007157) (lf 1130511270958104632) (lf 2007157) (lf 2007157))) (node (node (lf 15033958556) (lf 12886237248) (lf 15033958556) (lf 15033958556)) (node (lf 614467) (lf 98967589650476) (lf 614467) (lf 614467)) (node (lf 17114587295) (lf 8265105214304626065460) (lf 17114587295) (lf 17114587295)) (node (lf 17248886969) (lf 1130537662458789992) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 891790796242845710) (lf 2483200005)) (node (lf 3020201997) (lf 1080956280485314600) (lf 3020201997) (lf 3020201997)) (node (lf 1925323) (lf 8855193845887406506012) (lf 1925323) (lf 1925323)) (node (lf 9076870068535266164902) (lf 747682759690207244) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 3260743) (lf 140751984590884) (lf 112711552835717)) (node (lf 134702591025331) (lf 963870381587324982) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762089264516544363790356) (lf 8264925063722461151272) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826572574827) (lf 1130504671606538262) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 118209782145171) (lf 3162487) (lf 9076897092324469669996) (lf 118209782145171)) (node (lf 2056371) (lf 1144046255204073539) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 8855355984270085161004) (lf 1810635) (lf 1810635)) (node (lf 16980549845) (lf 891820488761327684) (lf 16980549845) (lf 16980549845))) (node (node (lf 56628540203047) (lf 15033172003) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 116559910174766) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 9298239982621621616704) (lf 876645) (lf 876645)) (node (lf 2072701) (lf 7969624018563054534664) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 9002686729286012026900) (lf 2617368583)) (node (lf 61026049810471) (lf 954857684640227372) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906480325) (lf 7822338307344378200092) (lf 15906480325) (lf 15906480325)) (node (lf 15638241449) (lf 140747891376140) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671480967) (lf 3359063) (lf 9076861025044543668262) (lf 10671480967)) (node (lf 93694038668630720082395158) (lf 1144019866924638272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 9297978760649094119464) (lf 1761367) (lf 1761367)) (node (lf 16040943791) (lf 107762541953060) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 123155772080156) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 8855301942174068244526) (lf 8389402717) (lf 8389402717)) (node (lf 13798700558169410289718) (lf 140750642700356) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 8486322024707362447522) (lf 878288799225069596) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736550504384708614) (lf 105565330604086) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892547) (lf 9298239993616737894484) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902529086) (lf 7969741112153366380552) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 155655) (lf 17249050849) (lf 1153030365385375752) (lf 155655)) (node (lf 57727112224777) (lf 783713201077731358) (lf 57727112224777) (lf 57727112224777)) (node (lf 12101532535098123534344) (lf 123158724870216) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906709733) (lf 1130504670667014152) (lf 15906709733) (lf 15906709733))) (node (node (lf 110512261111941) (lf 3391797) (lf 7969876227838769135638) (lf 110512261111941)) (node (lf 368681) (lf 1080959575597277230) (lf 368681) (lf 368681)) (node (lf 16040648847) (lf 8264961087021922041886) (lf 16040648847) (lf 16040648847)) (node (lf 68727060930661) (lf 1130534357884059662) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46731190509587) (lf 3162467) (lf 8560262135479863541828) (lf 46731190509587)) (node (lf 35737953558569) (lf 963886874261880899) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 9298167911833444024360) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248952557) (lf 1130512369261789222) (lf 17248952557) (lf 17248952557))) (node (node (lf 12819095695) (lf 11677319203) (lf 12819095695) (lf 12819095695)) (node (lf 9371810785588483047582) (lf 98967321215016) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8523620447) (lf 7896026217641687826484) (lf 8523620447) (lf 8523620447)) (node (lf 17249001689) (lf 1071975468972752984) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1597579) (lf 3350935) (lf 1153003977374351372) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 783718705078321192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 131955757547606) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 1130537656016338952) (lf 7986798631) (lf 7986798631))) (node (node (lf 1946263563) (lf 3506497) (lf 1062950674377408548) (lf 1946263563)) (node (lf 16308936883) (lf 1008905279020490804) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 7822194198753371848744) (lf 16309215443) (lf 16309215443)) (node (lf 132507057627309) (lf 1130531059751780372) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7822230220957683957892) (lf 3162479) (lf 1153049061244076102) (lf 7822230220957683957892)) (node (lf 1007677) (lf 1144031961552699459) (lf 1007677) (lf 1007677)) (node (lf 14564384981) (lf 9371756731943835041836) (lf 14564384981) (lf 14564384981)) (node (lf 68727329169461) (lf 1044936279022436408) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 417827) (lf 13422362691) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 112161729380396) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 9372026952319524274228) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1153056760913526968) (lf 1130534364192292972) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 10000343173) (lf 3457297) (lf 8560036925811680657422) (lf 10000343173)) (node (lf 130303739125901) (lf 1144006675268616232) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928551661581) (lf 7895981168451274506268) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807456308923179341512744) (lf 882790748511567884) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 918828891447050372) (lf 3162443) (lf 140753461166116) (lf 918828891447050372)) (node (lf 134152768102578) (lf 1080971125167358006) (lf 134152768102578) (lf 134152768102578)) (node (lf 117112149942421) (lf 6715425583125804515368) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438291503) (lf 1044920335768289302) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118209782145159) (lf 3309943) (lf 118209782145159) (lf 118209782145159)) (node (lf 1126004372394033306) (lf 1144052856904466556) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1827019) (lf 8855446056262632734764) (lf 1827019) (lf 1827019)) (node (lf 16443416757) (lf 1130522266879852612) (lf 16443416757) (lf 16443416757))) (node (node (lf 88859811120685952352403462) (lf 16107044899) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 138550143057966) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 8265105225299742343240) (lf 942183) (lf 942183)) (node (lf 14020088513050675347516) (lf 8559928836122088685576) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 9002758786880050085908) (lf 4765048839)) (node (lf 131403384938639) (lf 1008913530458210348) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480269) (lf 9298113862040845713436) (lf 15906480269) (lf 15906480269)) (node (lf 132506789159081) (lf 698140415144149006) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1006739465) (lf 3211609) (lf 7969876246530466807864) (lf 1006739465)) (node (lf 101717107859607) (lf 1080973874818842696) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 8265006128515753967656) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114718383) (lf 118757658394660) (lf 17114718383) (lf 17114718383))) (node (node (lf 85837127663780156267462668) (lf 3539327) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228309039) (lf 92369580261406) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 8855337970971087274030) (lf 6241820701) (lf 6241820701)) (node (lf 17114783975) (lf 1044943975603830854) (lf 17114783975) (lf 17114783975))) (node (node (lf 1384489) (lf 878297595318222876) (lf 1384489) (lf 1384489)) (node (lf 14430036103) (lf 117659958689846) (lf 14430036103) (lf 14430036103)) (node (lf 1925283) (lf 9298239994716249522262) (lf 1925283) (lf 1925283)) (node (lf 141304358953199) (lf 7231952413996934955016) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304224555201) (lf 9002983960264349253640) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 954870333990141982) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 116561923440716) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 1130512367248523272) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812293645844612) (lf 3424567) (lf 1153040261929697302) (lf 900812293645844612)) (node (lf 925741) (lf 1135014320159031342) (lf 925741) (lf 925741)) (node (lf 1974477) (lf 9371900839435329765406) (lf 1974477) (lf 1974477)) (node (lf 68726792429613) (lf 698140415546802196) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 46732801122309) (lf 3309923) (lf 9076770969544670511172) (lf 46732801122309)) (node (lf 1405158271937314856) (lf 1080980466318344259) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 9076770979996205891734) (lf 7084333445201925619756) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986913395) (lf 1130531060959739942) (lf 7986913395) (lf 7986913395))) (node (node (lf 15100797085) (lf 12080021539) (lf 15100797085) (lf 15100797085)) (node (lf 1441187619047702584) (lf 112161460944936) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8523603999) (lf 7822320306140008218676) (lf 8523603999) (lf 8523603999)) (node (lf 16577667257) (lf 140751984590875) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1089541) (lf 3514795) (lf 8560181039900245147660) (lf 1089541)) (node (lf 11745452171) (lf 819747502097350696) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 138553498501216) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 140747891343368) (lf 15638257863) (lf 15638257863))) (node (node (lf 5167751181) (lf 3195205) (lf 972885277557686308) (lf 5167751181)) (node (lf 1482805) (lf 1144013269854871604) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 9297933724652820332584) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104127393965) (lf 1107970730417373204) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47830836371463) (lf 3309935) (lf 1153055658313941062) (lf 47830836371463)) (node (lf 417835) (lf 1080987068958376032) (lf 417835) (lf 417835)) (node (lf 1008925627905638600) (lf 7379562415175108132908) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 13724904574675183108148) (lf 1130534360702631992) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29140078370853) (lf 13691805772) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734143692805) (lf 131952938975276) (lf 46734143692805) (lf 46734143692805)) (node (lf 1843423) (lf 8855446061760190873654) (lf 1843423) (lf 1843423)) (node (lf 1153055660596461752) (lf 140754334613612) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 13221666949) (lf 3277079) (lf 1153029266276384782) (lf 13221666949)) (node (lf 129753983303820) (lf 810742501865848876) (lf 129753983303820) (lf 129753983303820)) (node (lf 12249124504285601153036) (lf 9297942725255005323292) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175145191) (lf 1130522263121756172) (lf 16175145191) (lf 16175145191))) (node (node (lf 2080497675) (lf 3391821) (lf 9002839861568947552294) (lf 2080497675)) (node (lf 1499191) (lf 963875879145463872) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 8264952085320225423400) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192090799) (lf 1130537656955863062) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870385950048390) (lf 3375485) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389140541) (lf 95667980976156) (lf 8389140541) (lf 8389140541)) (node (lf 2056403) (lf 8855247898978539700270) (lf 2056403) (lf 2056403)) (node (lf 9298262528114529304756) (lf 1062957274601717828) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 100616656707719) (lf 16912769148) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172895966150788) (lf 109963242962996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 8855446071655795523656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719085) (lf 1153003977105915912) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 1153022669609173012) (lf 13355786375)) (node (lf 1071961176664260750) (lf 1135014320024813612) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1663175) (lf 9372080982320913285148) (lf 1663175) (lf 1663175)) (node (lf 7315742795) (lf 1130494775464869902) (lf 7315742795) (lf 7315742795))) (node (node (lf 149534520999944) (lf 3391835) (lf 1153040264211398712) (lf 149534520999944)) (node (lf 135801968418967) (lf 954875284275494988) (lf 135801968418967) (lf 135801968418967)) (node (lf 103366625961301253300994070) (lf 7896107275837910876200) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584211053) (lf 129752774836260) (lf 7584211053) (lf 7584211053))) (node (node (lf 121506572181645) (lf 10469531676) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523341871) (lf 100066161770526) (lf 8523341871) (lf 8523341871)) (node (lf 15101305045) (lf 9371864819434403758126) (lf 15101305045) (lf 15101305045)) (node (lf 16577781943) (lf 1071965573368102982) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727112241189) (lf 918820090991370268) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 139650191573046) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1130480481410842632) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445881521099197104318) (lf 8707691939896383438856) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335429) (lf 141303419248833) (lf 9076861008551869251592) (lf 1335429)) (node (lf 101166412513416) (lf 1080950779504255006) (lf 101166412513416) (lf 101166412513416)) (node (lf 128107668906183) (lf 138552156323916) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944167) (lf 1130522262853320712) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3359035) (lf 972868784883023908) (lf 1006739467)) (node (lf 925761) (lf 900818892459933748) (lf 925761) (lf 925761)) (node (lf 16174915785) (lf 9371909846634584522782) (lf 16174915785) (lf 16174915785)) (node (lf 132507057873069) (lf 1130494775867523092) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339626117) (lf 3260777) (lf 1153051260133146692) (lf 99516339626117)) (node (lf 12953526455) (lf 1144030862041055299) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 9371729710346070769708) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880275) (lf 1130537658029604902) (lf 16577880275) (lf 16577880275))) (node (node (lf 15033680028) (lf 12214255651) (lf 15033680028) (lf 15033680028)) (node (lf 140750441922744) (lf 131952670539816) (lf 140750441922744) (lf 140750441922744)) (node (lf 17114587351) (lf 9371846808334429126708) (lf 17114587351) (lf 17114587351)) (node (lf 16443580633) (lf 1062977065811017832) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 4630585349) (lf 3211529) (lf 1153051256375050252) (lf 4630585349)) (node (lf 3020251173) (lf 918841537642201128) (lf 3020251173) (lf 3020251173)) (node (lf 12175328511995280900106) (lf 139654889193596) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040911015) (lf 698139315498287116) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093899) (lf 3342661) (lf 1044943972181000228) (lf 112710479093899)) (node (lf 64325255864341) (lf 918834390481076278) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 7084333443002902364200) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298240007368015970476) (lf 137998775910422) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10256777044238822162438) (lf 3178869) (lf 1153052360986968152) (lf 10256777044238822162438)) (node (lf 1564827) (lf 1144037463741677664) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 8855301941074556616748) (lf 778315) (lf 778315)) (node (lf 16443662517) (lf 1130538758749208632) (lf 16443662517) (lf 16443662517))) (node (node (lf 88255274414894044026257412) (lf 14228676692) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 100067235512366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843417) (lf 8855337980866691924032) (lf 1843417) (lf 1843417)) (node (lf 2072827) (lf 1130538762775740532) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1543577607) (lf 3440925) (lf 1153055654555844622) (lf 1543577607)) (node (lf 7449468971) (lf 864785697394393132) (lf 7449468971) (lf 7449468971)) (node (lf 130305886871749) (lf 9297969746852769595420) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108608430249) (lf 1130533258238197772) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 96217938911371) (lf 3539277) (lf 7969885243834116915238) (lf 96217938911371)) (node (lf 65424767508503) (lf 1080969474624847936) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406036) (lf 7379517376979811090472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114734831) (lf 91269867290660) (lf 17114734831) (lf 17114734831))) (node (node (lf 253979) (lf 3473789) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 109961632350236) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956932425629850) (lf 9371765740242601426990) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975162423) (lf 1130537660042870852) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 127005875364007) (lf 17046986878) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504451858498) (lf 123157382692916) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876163) (lf 9298113888429124780108) (lf 1876163) (lf 1876163)) (node (lf 1153060609606910172) (lf 1062924286098178056) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 1153055654958497812) (lf 11208417415)) (node (lf 4362461229) (lf 819750794189783086) (lf 4362461229) (lf 4362461229)) (node (lf 1958087) (lf 8855193846986918133790) (lf 1958087) (lf 1958087)) (node (lf 15906726059) (lf 891797947900542990) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 3318163) (lf 9076897063737167347768) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1008918473160097859) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881943) (lf 9371846801737359360040) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192107241) (lf 138005084799012) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 52228882882575) (lf 13087522846) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953575583) (lf 116558836432926) (lf 12953575583) (lf 12953575583)) (node (lf 16980353237) (lf 8855401021365870575662) (lf 16980353237) (lf 16980353237)) (node (lf 140204310323415) (lf 140750776483867) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 31338833174537) (lf 1080949679992627228) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745223) (lf 117660629778496) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258181) (lf 1130484879457419272) (lf 7047258181) (lf 7047258181)) (node (lf 141304359002305) (lf 7969876220142187741192) (lf 141304359002305) (lf 141304359002305)))))) (node (node (node (node (node (lf 155653) (lf 141304358904001) (lf 8560181037701221892104) (lf 155653)) (node (lf 7046766629) (lf 1144000075715338268) (lf 7046766629) (lf 7046766629)) (node (lf 57729259970569) (lf 112163608428616) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 747682759421771784) (lf 7852564549) (lf 7852564549))) (node (node (lf 4899282953) (lf 3326251) (lf 6789149499130388987926) (lf 4899282953)) (node (lf 7583834159) (lf 954870335063883822) (lf 7583834159) (lf 7583834159)) (node (lf 16040681671) (lf 7379508364282998194206) (lf 16040681671) (lf 16040681671)) (node (lf 68727060930667) (lf 1130531059349127182) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 9002902928456405270596) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1135019269370642508) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 8265105207707556298792) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248952559) (lf 1130504672680280102) (lf 17248952559) (lf 17248952559))) (node (node (lf 10671546511) (lf 11544059948) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 139648580960286) (lf 12819226783) (lf 12819226783)) (node (lf 9298167940976408625308) (lf 9372026949020989390894) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16577896665) (lf 1130531064315183192) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 1597575) (lf 3260675) (lf 1152999579327774732) (lf 1597575)) (node (lf 127555698237576) (lf 1144021518340046878) (lf 127555698237576) (lf 127555698237576)) (node (lf 13490495625) (lf 138552693194836) (lf 13490495625) (lf 13490495625)) (node (lf 7449927751) (lf 1071941932593037320) (lf 7449927751) (lf 7449927751))) (node (node (lf 11476787339) (lf 3375425) (lf 882806686598234148) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 963869282075697204) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430150867) (lf 6641602578033813061672) (lf 14430150867) (lf 14430150867)) (node (lf 132507057823917) (lf 972862741596012564) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954848892909928580) (lf 3244397) (lf 9002983994349209714758) (lf 954848892909928580)) (node (lf 12953526441) (lf 1080981571400237142) (lf 12953526441) (lf 12953526441)) (node (lf 1549287205854937160) (lf 8264952087519248678956) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 68727329415253) (lf 1130512370469748792) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 303139) (lf 12885450816) (lf 303139) (lf 303139)) (node (lf 680003) (lf 100067101294636) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 8855446060660679245876) (lf 1843297) (lf 1843297)) (node (lf 17248755897) (lf 1130538761970434152) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 1044913185855143950) (lf 4630683653)) (node (lf 7315234853) (lf 1080971124227833896) (lf 7315234853) (lf 7315234853)) (node (lf 1663115) (lf 6420241642551826022428) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 1130494775330652172) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 3293511) (lf 140753058463780) (lf 112711552966797)) (node (lf 134702322573461) (lf 1008906383028650038) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 8855220874082240544808) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826572574823) (lf 882790749182656534) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 100615985488007) (lf 3211639) (lf 1153055660864077932) (lf 100615985488007)) (node (lf 1400987) (lf 1144046259834699888) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 8855392013067104190508) (lf 2056413) (lf 2056413)) (node (lf 16980549813) (lf 1130512371275055172) (lf 16980549813) (lf 16980549813))) (node (node (lf 88859811120685952419553314) (lf 15033720928) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111747289221) (lf 117659421818926) (lf 117111747289221) (lf 117111747289221)) (node (lf 942181) (lf 7896161336625625464904) (lf 942181) (lf 942181)) (node (lf 68727329366109) (lf 1152998479547695112) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4764852231) (lf 3408159) (lf 9076473705580984451092) (lf 4764852231)) (node (lf 61026049777679) (lf 954870334929666092) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758931085) (lf 7896125283639350624284) (lf 13758931085) (lf 13758931085)) (node (lf 128108474212521) (lf 140746884603916) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11745222791) (lf 3408215) (lf 1153051258119880742) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 1144021520621748288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254343) (lf 9371765736944066543656) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114718439) (lf 138001863180324) (lf 17114718439) (lf 17114718439))) (node (node (lf 1286173) (lf 3408255) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 131951865233436) (lf 4362592303) (lf 4362592303)) (node (lf 6510321693) (lf 9298023799943902789678) (lf 6510321693) (lf 6510321693)) (node (lf 17114783987) (lf 140754334285892) (lf 17114783987) (lf 17114783987))) (node (node (lf 8486285992611741450374) (lf 878294296783290396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430052551) (lf 109963377180726) (lf 14430052551) (lf 14430052551)) (node (lf 1892515) (lf 9372081013107238862932) (lf 1892515) (lf 1892515)) (node (lf 14093884496544902398014) (lf 8560036922513145774088) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 548871) (lf 17249050817) (lf 8560262102494514708488) (lf 548871)) (node (lf 3825541129) (lf 878301993499017246) (lf 3825541129) (lf 3825541129)) (node (lf 13490512069) (lf 131954818023496) (lf 13490512069) (lf 13490512069)) (node (lf 16443580645) (lf 882790748243132424) (lf 16443580645) (lf 16443580645))) (node (node (lf 92368171745412) (lf 3424565) (lf 1153029266813255702) (lf 92368171745412)) (node (lf 7583670313) (lf 1080971124630487086) (lf 7583670313) (lf 7583670313)) (node (lf 1071978770662473870) (lf 9297978755151535980574) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68727060930637) (lf 1130538755930636302) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46732801122323) (lf 3195235) (lf 8707836088069808390212) (lf 46732801122323)) (node (lf 35737953542185) (lf 963886881576763476) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571270) (lf 9298239969427482083368) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248952553) (lf 972868789379727398) (lf 17248952553) (lf 17248952553))) (node (node (lf 14966579343) (lf 11678277678) (lf 14966579343) (lf 14966579343)) (node (lf 1581121) (lf 100066832859176) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 8264961099116549947444) (lf 6510338079) (lf 6510338079)) (node (lf 17249001657) (lf 1130534362850115672) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1335443) (lf 3416479) (lf 140746883891212) (lf 1335443)) (node (lf 11745468587) (lf 783718698635870248) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 138552827412566) (lf 15638143177) (lf 15638143177)) (node (lf 6912794663) (lf 1107970729612066824) (lf 6912794663) (lf 6912794663))) (node (node (lf 1946263557) (lf 3522881) (lf 1107986671322202148) (lf 1946263557)) (node (lf 12282388627) (lf 1008913530995081268) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 7895981175048344272936) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590605) (lf 1062934734143586324) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087519248516) (lf 3211631) (lf 9076861042636729712710) (lf 954862087519248516)) (node (lf 516147) (lf 1144031966183538774) (lf 516147) (lf 516147)) (node (lf 15101272279) (lf 7379517379178834346028) (lf 15101272279) (lf 15101272279)) (node (lf 13724936101522781798484) (lf 1130531062167699512) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1368227) (lf 13423370312) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 116559775957036) (lf 1728707) (lf 1728707)) (node (lf 193520556818524) (lf 9372080995515052818484) (lf 193520556818524) (lf 193520556818524)) (node (lf 1153056760913395896) (lf 1099008061853302892) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 13221568645) (lf 3195157) (lf 1153012773601722382) (lf 13221568645)) (node (lf 11611226252) (lf 1144021519011135528) (lf 11611226252) (lf 11611226252)) (node (lf 12249124504285601153092) (lf 9371720694350722990108) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13282128667113555558440) (lf 891797947766325260) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 918828892453707914) (lf 3244363) (lf 140753863868452) (lf 918828892453707914)) (node (lf 1098979476296319124) (lf 1135014320695902262) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 134704738771141) (lf 7084360464600666636328) (lf 134704738771141) (lf 134704738771141)) (node (lf 13503521126143666995246) (lf 1130531059885998102) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 819742003734659206) (lf 3449251) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575925) (lf 86871887822876) (lf 4362575925) (lf 4362575925)) (node (lf 2056415) (lf 7084360467899201519662) (lf 2056415) (lf 2056415)) (node (lf 139104664461525) (lf 1044942872669356059) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 100617059377319) (lf 16107462768) (lf 100617059377319) (lf 100617059377319)) (node (lf 7822338331541218279556) (lf 139649654702126) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843843) (lf 8855401035659521736776) (lf 843843) (lf 843843)) (node (lf 14020088513050675216444) (lf 1152999579059339272) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 9076545763175022510100) (lf 9597689991)) (node (lf 855780147877691534) (lf 1080958479508570156) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629957) (lf 9371900838335818137628) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638012073) (lf 85221680906254) (lf 15638012073) (lf 15638012073))) (node (node (lf 122893) (lf 3277145) (lf 1153029269094957112) (lf 122893)) (node (lf 135802102669479) (lf 1135017070347386952) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317907527) (lf 8855301938875533361192) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372026984762366017710) (lf 138003205521444) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10537312397) (lf 116561319460899) (lf 10537312397) (lf 10537312397)) (node (lf 4228309023) (lf 94568603549726) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 7822338317239982850094) (lf 8389369933) (lf 8389369933)) (node (lf 17114783959) (lf 1130531063107223622) (lf 17114783959) (lf 17114783959))) (node (node (lf 2751782949) (lf 878300893853155356) (lf 2751782949) (lf 2751782949)) (node (lf 15503777927) (lf 123157516910646) (lf 15503777927) (lf 15503777927)) (node (lf 1990851) (lf 138003205521435) (lf 1990851) (lf 1990851)) (node (lf 9445881521099734106334) (lf 7305739390291907379208) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1106053) (lf 17248952545) (lf 9076770936559321677832) (lf 1106053)) (node (lf 128105521160359) (lf 963857187447791646) (lf 128105521160359) (lf 128105521160359)) (node (lf 14564270279) (lf 117661435084876) (lf 14564270279) (lf 14564270279)) (node (lf 16443547845) (lf 972852292208517128) (lf 16443547845) (lf 16443547845))) (node (node (lf 109962438189190) (lf 3178809) (lf 9076861016248450646038) (lf 109962438189190)) (node (lf 532521) (lf 1144009973803499566) (lf 532521) (lf 532521)) (node (lf 1843401) (lf 8265105202209998159902) (lf 1843401) (lf 1843401)) (node (lf 68726792233005) (lf 1130485979774369812) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10182981059645083369476) (lf 3342691) (lf 1153040265016705092) (lf 10182981059645083369476)) (node (lf 106115288719541) (lf 1080980471888609364) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061472918) (lf 7527055302971760164908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896691) (lf 1062940781927301158) (lf 16577896691) (lf 16577896691))) (node (node (lf 15101075615) (lf 12080930868) (lf 15101075615) (lf 15101075615)) (node (lf 12953575609) (lf 116559507521576) (lf 12953575609) (lf 12953575609)) (node (lf 15101321431) (lf 7896107282434980642868) (lf 15101321431) (lf 15101321431)) (node (lf 17248985321) (lf 140751985139800) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 872488965) (lf 3547567) (lf 1153030365653811212) (lf 872488965)) (node (lf 15772016811) (lf 864783498371137576) (lf 15772016811) (lf 15772016811)) (node (lf 8560262138234951729288) (lf 139653010145376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 140746616168456) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3227973) (lf 1044942872669356068) (lf 42334217805837)) (node (lf 64324987412501) (lf 1144021519816441908) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133264076869) (lf 9371720700947792756776) (lf 51133264076869) (lf 51133264076869)) (node (lf 9298240007368016167116) (lf 1130538756333289492) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 47832447049751) (lf 3342703) (lf 1153049062452035672) (lf 47832447049751)) (node (lf 94905178124558540946620442) (lf 1135030262339436640) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778333) (lf 7527136367765052981292) (lf 778333) (lf 778333)) (node (lf 13724936101521842143284) (lf 1098979474550980664) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 88255274414894044227608610) (lf 14227767331) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 55531042086981) (lf 138550008840236) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248821471) (lf 9371954895824997842998) (lf 17248821471) (lf 17248821471)) (node (lf 2056315) (lf 1130537662861443182) (lf 2056315) (lf 2056315)))) (node (node (node (lf 882786900221427845) (lf 3293463) (lf 1153030365788028942) (lf 882786900221427845)) (node (lf 15839109260) (lf 810742495423397932) (lf 15839109260) (lf 15839109260)) (node (lf 100344827939107644646129676) (lf 9371729701549977747484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404873) (lf 1044920335097200652) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2080497671) (lf 3440973) (lf 9076626837863919976486) (lf 2080497671)) (node (lf 31339772796951) (lf 1008911880586788928) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470204565) (lf 8855247895680004816936) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203907735783) (lf 1130538756467507222) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 963870386419851398) (lf 3391869) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094074925) (lf 98966515908636) (lf 4094074925) (lf 4094074925)) (node (lf 1728667) (lf 7379517380278345973806) (lf 1728667) (lf 1728667)) (node (lf 2023543) (lf 1130533261996294212) (lf 2023543) (lf 2023543))) (node (node (lf 127005875314855) (lf 16912449603) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 112162266251316) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 9298239987019668127816) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131228) (lf 828737101985251336) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 1153029266679037972) (lf 10134610055)) (node (lf 1071961176664227982) (lf 1144008871808360492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1958091) (lf 6641584558137745408030) (lf 1958091) (lf 1958091)) (node (lf 7449960523) (lf 1130504671069667342) (lf 7449960523) (lf 7449960523))) (node (node (lf 1543675923) (lf 3473755) (lf 9076861034940148318264) (lf 1543675923)) (node (lf 105015642742935) (lf 963882476215304259) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 8265042157312772997160) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584211049) (lf 138004547862564) (lf 7584211049) (lf 7584211049))) (node (node (lf 990878240020267148) (lf 13087506460) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341855) (lf 105563719991326) (lf 8523341855) (lf 8523341855)) (node (lf 16980386013) (lf 8855392014166615818286) (lf 16980386013) (lf 16980386013)) (node (lf 16577650871) (lf 1130534361642156102) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825541159) (lf 918841536836894748) (lf 3825541159) (lf 3825541159)) (node (lf 48933166964805) (lf 109964048269376) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876069) (lf 698136016694919176) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 9002839845076273135624) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597573) (lf 9482770506746634698944) (lf 1153051256106614792) (lf 1597573)) (node (lf 127555698237606) (lf 1080971123556745246) (lf 127555698237606) (lf 127555698237606)) (node (lf 119310502125705) (lf 139651667968076) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986815079) (lf 1044920334828765192) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885804043) (lf 3391803) (lf 1044926379994693668) (lf 2885804043)) (node (lf 11216124835161132335144) (lf 918841538447507508) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 16175079629) (lf 8855446048566051340318) (lf 16175079629) (lf 16175079629)) (node (lf 139104127639757) (lf 828747553519894548) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108525670533) (lf 3309929) (lf 1153052359644790852) (lf 117108525670533)) (node (lf 12416639145) (lf 1144030866671910996) (lf 12416639145) (lf 12416639145)) (node (lf 48934106603593) (lf 6715425585324827770924) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880243) (lf 1130538757541249062) (lf 16577880243) (lf 16577880243))) (node (node (lf 123158188507292) (lf 12215148598) (lf 123158188507292) (lf 123158188507292)) (node (lf 1597507) (lf 138549740404776) (lf 1597507) (lf 1597507)) (node (lf 14967038111) (lf 8265060178308352278580) (lf 14967038111) (lf 14967038111)) (node (lf 16443580601) (lf 1130533264412213352) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 1153055654421626892) (lf 1409392645)) (node (lf 7315234859) (lf 954870334661230632) (lf 7315234859) (lf 7315234859)) (node (lf 1679563) (lf 6420178592157042720796) (lf 1679563) (lf 1679563)) (node (lf 16577781959) (lf 698140415009931276) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835723) (lf 3162439) (lf 1098987168514752548) (lf 112711552835723)) (node (lf 64324987297813) (lf 918841538581725238) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327672045637) (lf 7379481348182792060968) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298226494919463764140) (lf 747682760361295894) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10256777044239291965446) (lf 3195253) (lf 1153055659521900632) (lf 10256777044239291965446)) (node (lf 2056383) (lf 1135039058432458864) (lf 2056383) (lf 2056383)) (node (lf 104576584825608356753915930) (lf 7527172396562072010796) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664576213) (lf 140749837656120) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1368103) (lf 14362632278) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 105564793733166) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17248821465) (lf 8855355995265201438784) (lf 17248821465) (lf 17248821465)) (node (lf 2089211) (lf 140753864188020) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617319431) (lf 3473693) (lf 675621310382129172) (lf 2617319431)) (node (lf 3154436111) (lf 900827139401121836) (lf 3154436111) (lf 3154436111)) (node (lf 112713566560397) (lf 8264961085922410414108) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145189) (lf 1071941932861472780) (lf 16175145189) (lf 16175145189))) (node (node (lf 10671480971) (lf 3375445) (lf 1153030367398641702) (lf 10671480971)) (node (lf 65424633258007) (lf 1080969471201927232) (lf 65424633258007) (lf 65424633258007)) (node (lf 9002984002601856041108) (lf 7896026211044618059816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140203907735727) (lf 137999849668644) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1286299) (lf 3506557) (lf 1286299) (lf 1286299)) (node (lf 8389107757) (lf 112160655638556) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 7379562416274619760686) (lf 1810525) (lf 1810525)) (node (lf 69826975031351) (lf 1107993270875504708) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 127005338427527) (lf 17046683715) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027664485213765386246) (lf 131953475846196) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1876131) (lf 9371900864724097204300) (lf 1876131) (lf 1876131)) (node (lf 1139548161054703836) (lf 1098953083654012936) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355901063) (lf 3260711) (lf 747680004066017302) (lf 13355901063)) (node (lf 385069) (lf 864786790463569966) (lf 385069) (lf 385069)) (node (lf 1630351) (lf 9371702681051725103134) (lf 1630351) (lf 1630351)) (node (lf 16040943819) (lf 1130512367651176462) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013707411) (lf 3375457) (lf 1153055657374416952) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1008918479804039244) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415303) (lf 8265060171711282511912) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303419363565) (lf 138005219033124) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10551960965571011592206) (lf 11275624488) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 117658348077086) (lf 17114341567) (lf 17114341567)) (node (lf 14832803997) (lf 9298122879135705120814) (lf 14832803997) (lf 14832803997)) (node (lf 140204310192311) (lf 140750777180230) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 57728185999399) (lf 1080971123422527516) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964745) (lf 123158187999296) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258149) (lf 698140414741495816) (lf 7047258149) (lf 7047258149)) (node (lf 17249067249) (lf 8560172030501967134728) (lf 17249067249) (lf 17249067249)))))) (node (node (node (node (node (lf 548869) (lf 141304358772929) (lf 8707754990291166740488) (lf 548869)) (node (lf 31338833158153) (lf 1144021518205829148) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745161) (lf 116561655005256) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564517) (lf 1130494775062216712) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152082650513412) (lf 3244337) (lf 1153012774138593302) (lf 9740205152082650513412)) (node (lf 925743) (lf 963865983540813870) (lf 925743) (lf 925743)) (node (lf 13624729743) (lf 8855247890182446678046) (lf 13624729743) (lf 13624729743)) (node (lf 68726792478797) (lf 1062934733740933134) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1220629) (lf 3514795) (lf 9076689904751377694788) (lf 1220629)) (node (lf 35737953558581) (lf 1144026466477916236) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 8855401018067335692328) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303419347177) (lf 882796796832153638) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12819095703) (lf 11543273516) (lf 12819095703) (lf 12819095703)) (node (lf 17114325167) (lf 94569274638376) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 9372080992216517935150) (lf 1826911) (lf 1826911)) (node (lf 16577896633) (lf 1062968269717995608) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1204363) (lf 3285391) (lf 7231790286609372577804) (lf 1204363)) (node (lf 1400875) (lf 774711505823563816) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 139652204838996) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 1130534357481406472) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 972878680487821348) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 963877534721294388) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 7084324435803647606824) (lf 16309199059) (lf 16309199059)) (node (lf 139104396091597) (lf 1130522263658627092) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 954862087519248530) (lf 3309933) (lf 9076770970644182138950) (lf 954862087519248530)) (node (lf 516157) (lf 1135024762163740739) (lf 516157) (lf 516157)) (node (lf 123709622509781) (lf 8855247897879028072492) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727329415221) (lf 972878684984377400) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 319523) (lf 13087801408) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 105564659515436) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 9298167918430513791028) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 15638143161) (lf 140754334580840) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 140747018108942) (lf 4630814725)) (node (lf 7315234829) (lf 1134999476013858856) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 7379472334386467536924) (lf 1679437) (lf 1679437)) (node (lf 62129453998121) (lf 828747552983023628) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 774704907278172292) (lf 3342663) (lf 1108015258624950308) (lf 774704907278172292)) (node (lf 134702591025301) (lf 1008913531129298998) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 9297942731852075089960) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826572574767) (lf 1130511268676403222) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532423) (lf 3252619) (lf 1153056760375722092) (lf 118208171532423)) (node (lf 2056363) (lf 1144052854756982908) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 9371900847131911159852) (lf 1810587) (lf 1810587)) (node (lf 16443547861) (lf 972885277557686299) (lf 16443547861) (lf 16443547861))) (node (node (lf 88859811084653856798556166) (lf 15033172035) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311429) (lf 123156980039726) (lf 125907840311429) (lf 125907840311429)) (node (lf 827459) (lf 8855392028460266979400) (lf 827459) (lf 827459)) (node (lf 68727329366077) (lf 6124958618387998687240) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2617434119) (lf 3440927) (lf 747678904554389524) (lf 2617434119)) (node (lf 96218744414351) (lf 963864884029186092) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906611405) (lf 9298077833243826683932) (lf 15906611405) (lf 15906611405)) (node (lf 16175145161) (lf 140754333827084) (lf 16175145161) (lf 16175145161))) (node (node (lf 11745353871) (lf 3424599) (lf 1153055656166457382) (lf 11745353871)) (node (lf 93696104730989123407855638) (lf 918844288233209928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 7379562412976084877352) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773452463) (lf 108862053597220) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10478164998020038606868) (lf 3441023) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592287) (lf 138548935098396) (lf 4362592287) (lf 4362592287)) (node (lf 6241820749) (lf 7822320302841473335342) (lf 6241820749) (lf 6241820749)) (node (lf 16577880279) (lf 972886381565771846) (lf 16577880279) (lf 16577880279))) (node (node (lf 8486322021408760414342) (lf 774708756574732316) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023060679) (lf 112162400469046) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 8855446079352376918102) (lf 1990891) (lf 1990891)) (node (lf 14093884496544365527102) (lf 9002758780282980319240) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 155659) (lf 141304224686305) (lf 8707836055084459556872) (lf 155659)) (node (lf 7046897705) (lf 900827138461597726) (lf 7046897705) (lf 7046897705)) (node (lf 119310502125765) (lf 138551887888456) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 1130511267736879112) (lf 15638241477) (lf 15638241477))) (node (node (lf 109960357789828) (lf 3359031) (lf 7969885235038023893014) (lf 109960357789828)) (node (lf 532525) (lf 1135002774548742190) (lf 532525) (lf 532525)) (node (lf 1679561) (lf 7896125284738862252062) (lf 1679561) (lf 1679561)) (node (lf 68727060930605) (lf 140747891392526) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 29139004465157) (lf 3228003) (lf 8781623064364780814404) (lf 29139004465157)) (node (lf 1405154423445291048) (lf 1008922871206674499) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 8191327264458147414166) (lf 9372026945722454507560) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153054011731837160) (lf 1130522264866586662) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 8191210140077751713934) (lf 11677491246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592313) (lf 105564391079976) (lf 4362592313) (lf 4362592313)) (node (lf 8523604055) (lf 8855256909476329340980) (lf 8523604055) (lf 8523604055)) (node (lf 16577798361) (lf 1130537661385048152) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1153012773467504652) (lf 1597587)) (node (lf 11611234443) (lf 878297596123529256) (lf 11611234443) (lf 11611234443)) (node (lf 14564270217) (lf 139652339056726) (lf 14564270217) (lf 14564270217)) (node (lf 16040927463) (lf 1130538755527983112) (lf 16040927463) (lf 16040927463))) (node (node (lf 3020136461) (lf 3547567) (lf 140749836845092) (lf 3020136461)) (node (lf 16308953267) (lf 1080971125033140276) (lf 16308953267) (lf 16308953267)) (node (lf 8929188018558074372242) (lf 8264916056523206393896) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127590573) (lf 1130533258775068692) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1237015) (lf 3244399) (lf 1153051260267364422) (lf 1237015)) (node (lf 516123) (lf 1080987066810892384) (lf 516123) (lf 516123)) (node (lf 14564384969) (lf 7896026213243641315372) (lf 14564384969) (lf 14564384969)) (node (lf 13724936101522781798452) (lf 1062950677531951160) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1400995) (lf 13691543628) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 117659287601196) (lf 1613893) (lf 1613893)) (node (lf 193520556818520) (lf 7896107283534492270646) (lf 193520556818520) (lf 193520556818520)) (node (lf 1108019664322756792) (lf 1130537662727225452) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 10000375941) (lf 3277077) (lf 1153022669206519822) (lf 10000375941)) (node (lf 15839109290) (lf 783720904101576748) (lf 15839109290) (lf 15839109290)) (node (lf 12249052438445024641036) (lf 7895990175650529263644) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13282160193960348811304) (lf 1130512367516958732) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 918828892453707908) (lf 3293515) (lf 7231952430489609371686) (lf 918828892453707908)) (node (lf 134152566751380) (lf 1144014371850010678) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311307415701) (lf 7379508369780556333096) (lf 119311307415701) (lf 119311307415701)) (node (lf 13503584176538450182190) (lf 1062934734277804054) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 963857191810515078) (lf 3187075) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575917) (lf 92369446043676) (lf 4362575917) (lf 4362575917)) (node (lf 1826971) (lf 7379508373079091216430) (lf 1826971) (lf 1826971)) (node (lf 139104664461493) (lf 1044942876092203076) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96218610196615) (lf 16107044931) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412634141899923931268) (lf 100067638165556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 9298122893429356281928) (lf 942187) (lf 942187)) (node (lf 14020088513050138345532) (lf 7969660047360073564168) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 1153012774004375572) (lf 10134560903)) (node (lf 1071961176664260774) (lf 1080958476085649452) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886822541) (lf 9371954881531346681884) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855486620552901755048) (lf 137998239039502) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 122889) (lf 3293529) (lf 7969885253729721565240) (lf 122889)) (node (lf 135802102669463) (lf 1144024269602144328) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 9298023796645367906344) (lf 65426780905495) (lf 65426780905495)) (node (lf 1974385) (lf 127553751547940) (lf 1974385) (lf 1974385))) (node (node (lf 14832345237) (lf 117660831105059) (lf 14832345237) (lf 14832345237)) (node (lf 8523341879) (lf 95668115193886) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 8855355985369596788782) (lf 6241755165) (lf 6241755165)) (node (lf 17114783927) (lf 1062958374113345606) (lf 17114783927) (lf 17114783927))) (node (node (lf 31338833174565) (lf 878301993364799516) (lf 31338833174565) (lf 31338833174565)) (node (lf 127008023044231) (lf 131953610063926) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990819) (lf 17181925403) (lf 1990819) (lf 1990819)) (node (lf 9445881521099734106302) (lf 7969822176946659196936) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1138821) (lf 17248952513) (lf 1153040260990173192) (lf 1138821)) (node (lf 128104447402121) (lf 963877533244899358) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638012103) (lf 123158993305676) (lf 15638012103) (lf 15638012103)) (node (lf 1099008067021611204) (lf 972862740790706184) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 109962438189188) (lf 3211577) (lf 1153055655092715542) (lf 109962438189188)) (node (lf 7583834153) (lf 1144021519413788718) (lf 7583834153) (lf 7583834153)) (node (lf 1974473) (lf 8855401012569777553438) (lf 1974473) (lf 1974473)) (node (lf 110016382146554406048989228) (lf 137998641692692) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626131) (lf 3178857) (lf 1153049061109858372) (lf 99516339626131)) (node (lf 12416639157) (lf 1135023662652096579) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 7895990184446622285868) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662547) (lf 1130533259983028262) (lf 16443662547) (lf 16443662547))) (node (node (lf 15101075613) (lf 12080144436) (lf 15101075613) (lf 15101075613)) (node (lf 17248559295) (lf 117659019165736) (lf 17248559295) (lf 17248559295)) (node (lf 17114603743) (lf 8855337974269622157364) (lf 17114603743) (lf 17114603743)) (node (lf 17248985305) (lf 140751984877656) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1153040261258608652) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 878307491728326696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663051) (lf 138554572243056) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 140754333794312) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017453136196747268) (lf 3260741) (lf 140750642249764) (lf 81000834017453136196747268)) (node (lf 31339638464533) (lf 864791194952532022) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 6641611585233067819048) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298240007368016167084) (lf 140754333892628) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10256632915856606773254) (lf 3457393) (lf 9076861052532334362712) (lf 10256632915856606773254)) (node (lf 1564851) (lf 1135030264486920288) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 7822284272944942678060) (lf 761931) (lf 761931)) (node (lf 16980549875) (lf 1130537659237564472) (lf 16980549875) (lf 16980549875))) (node (node (lf 88255274378863047984037892) (lf 14228414548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412128261) (lf 139649520484396) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843421) (lf 9298239977124063477814) (lf 1843421) (lf 1843421)) (node (lf 1024123) (lf 1130538762373087342) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1105927) (lf 3375389) (lf 1153040261392826382) (lf 1105927)) (node (lf 1433647) (lf 878300894926897196) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601103884) (lf 8264952078723155656732) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15638257865) (lf 1130531059214909452) (lf 15638257865) (lf 15638257865))) (node (node (lf 3154370575) (lf 3457357) (lf 1153022670817132582) (lf 3154370575)) (node (lf 31339772698647) (lf 1008911876090257472) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 9297969753449839362088) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194343) (lf 140747555692566) (lf 16175194343) (lf 16175194343))) (node (node (lf 7896026205551422750854) (lf 3416479) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094074909) (lf 100066027552796) (lf 4094074909) (lf 4094074909)) (node (lf 2056395) (lf 7896026214343152943150) (lf 2056395) (lf 2056395)) (node (lf 69826975260759) (lf 1071964473856475204) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 127004935774343) (lf 16913031292) (lf 127004935774343) (lf 127004935774343)) (node (lf 56630687899719) (lf 116560312827956) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925349) (lf 9372081006510169096264) (lf 1925349) (lf 1925349)) (node (lf 1153060609606975724) (lf 972852292208590856) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 9076861015148939018260) (lf 11208351879)) (node (lf 8781505959233624260750) (lf 1144021519279570988) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663119) (lf 7379454321087469649950) (lf 1663119) (lf 1663119)) (node (lf 16040960235) (lf 882790748645785614) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 3490139) (lf 1153051259327840312) (lf 3422740499)) (node (lf 135801968320663) (lf 963882483530252364) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748119) (lf 8855337967672552390696) (lf 119311441748119) (lf 119311441748119)) (node (lf 7584194665) (lf 130852286480420) (lf 7584194665) (lf 7584194665))) (node (node (lf 1302559) (lf 10940039198) (lf 1302559) (lf 1302559)) (node (lf 12953575607) (lf 109961766567966) (lf 12953575607) (lf 12953575607)) (node (lf 15101304989) (lf 9298113871936450363438) (lf 15101304989) (lf 15101304989)) (node (lf 140204310421719) (lf 1130537660177088582) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 2751782921) (lf 963877533110681628) (lf 2751782921) (lf 2751782921)) (node (lf 57729259987013) (lf 112163071557696) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315726437) (lf 1130481580922486792) (lf 7315726437) (lf 7315726437)) (node (lf 17249067261) (lf 1153022668803866632) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 1153052355618258952) (lf 1138823)) (node (lf 127554691580040) (lf 1134993975838007326) (lf 127554691580040) (lf 127554691580040)) (node (lf 128106595147913) (lf 117661971955796) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274567) (lf 1130531058946473992) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033287691) (lf 3506491) (lf 1098969576328445988) (lf 5033287691)) (node (lf 1466419) (lf 954862087988478004) (lf 1466419) (lf 1466419)) (node (lf 131956429390024) (lf 9371954882630858309662) (lf 131956429390024) (lf 131956429390024)) (node (lf 139104127639725) (lf 1130504671472320532) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136348821) (lf 3342697) (lf 1153055658179723332) (lf 117110136348821)) (node (lf 106115288703145) (lf 1008923970718318659) (lf 106115288703145) (lf 106115288703145)) (node (lf 53332287348809) (lf 7084360466799689891884) (lf 53332287348809) (lf 53332287348809)) (node (lf 16309182643) (lf 140754334040102) (lf 16309182643) (lf 16309182643))) (node (node (lf 123158188507292) (lf 12214362166) (lf 123158188507292) (lf 123158188507292)) (node (lf 565315) (lf 139649252048936) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 8855392017465150701620) (lf 2089183) (lf 2089183)) (node (lf 16443449529) (lf 1071984265065775208) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 6789077437138304417806) (lf 2483134469)) (node (lf 59926403964965) (lf 963877533915988008) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 6346436651858344083484) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 85221546688524) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 3211591) (lf 140750776483876) (lf 95118293049477)) (node (lf 93091568025198314593337364) (lf 954863182198366262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 7822203205952626606120) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298240007367613317292) (lf 1130494776001740822) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615985488019) (lf 3277173) (lf 9076861061328427384936) (lf 100615985488019)) (node (lf 1466539) (lf 1135039055815114819) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 7822320301741961707564) (lf 1827037) (lf 1827037)) (node (lf 139104664576181) (lf 140754334187576) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 30239724216359) (lf 14362001475) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111747322053) (lf 109962840309806) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105569) (lf 8855392024062220468288) (lf 2105569) (lf 2105569)) (node (lf 2056435) (lf 140754334679156) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 6124994653782087483412) (lf 4764803079)) (node (lf 7449468967) (lf 918828892922937388) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871693) (lf 9371765730346996776988) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789388457) (lf 1098963530625744908) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745222795) (lf 3391829) (lf 8560262118987189125158) (lf 11745222795)) (node (lf 65425170161703) (lf 1135012667535679552) (lf 65425170161703) (lf 65425170161703)) (node (lf 9003002017000365523092) (lf 8264961092519480180776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194287) (lf 101165472088100) (lf 16175194287) (lf 16175194287))) (node (node (lf 1302683) (lf 3539325) (lf 1302683) (lf 1302683)) (node (lf 8389107741) (lf 116558702215196) (lf 8389107741) (lf 8389107741)) (node (lf 6510321749) (lf 7822284274044454305838) (lf 6510321749) (lf 6510321749)) (node (lf 13798732086116386390102) (lf 140750642249755) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 127005875298439) (lf 17047249022) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027736542807803314182) (lf 138550545711156) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925351) (lf 9298122895628379537484) (lf 1925351) (lf 1925351)) (node (lf 2089087) (lf 140746615455752) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 1098960780235407382) (lf 13356032135)) (node (lf 7583686701) (lf 900827139535339566) (lf 7583686701) (lf 7583686701)) (node (lf 1958111) (lf 6420241643651337650206) (lf 1958111) (lf 1958111)) (node (lf 16040943787) (lf 972862741193359374) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161191059) (lf 3408225) (lf 7969885260326791331908) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 1080976073842098252) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441649815) (lf 8855355982071061905448) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194349) (lf 17181138980) (lf 16175194349) (lf 16175194349))) (node (node (lf 10551960982613777399830) (lf 11274838056) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292335) (lf 123155906297886) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 8855446057362144362542) (lf 16980353229) (lf 16980353229)) (node (lf 9372058511608756486326) (lf 140750776918086) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 57727112241161) (lf 1134992876326379548) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 131954281152576) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 1130485978969063432) (lf 7852630117) (lf 7852630117)) (node (lf 17249067233) (lf 9002893888271801679880) (lf 17249067233) (lf 17249067233)))))) (node (node (node (node (node (lf 90119) (lf 17249050865) (lf 9002902895471056437256) (lf 90119)) (node (lf 57728185999397) (lf 878296495940796446) (lf 57728185999397) (lf 57728185999397)) (node (lf 12101532535098123534404) (lf 117661166649416) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 6778560549) (lf 828747552714588168) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111943) (lf 3195187) (lf 1153022669743390742) (lf 110512261111943)) (node (lf 4362444841) (lf 1008913530592428078) (lf 4362444841) (lf 4362444841)) (node (lf 14966907023) (lf 7527091324072197799966) (lf 14966907023) (lf 14966907023)) (node (lf 68726792478765) (lf 1071941932995690510) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 29139004465171) (lf 3539297) (lf 1153030369411907652) (lf 29139004465171)) (node (lf 31339772813353) (lf 1144026468625399884) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804653068487) (lf 8855446054063609479208) (lf 135804653068487) (lf 135804653068487)) (node (lf 16175177961) (lf 891803996086911014) (lf 16175177961) (lf 16175177961))) (node (node (lf 14966579351) (lf 13087637548) (lf 14966579351) (lf 14966579351)) (node (lf 17114325151) (lf 95668786282536) (lf 17114325151) (lf 17114325151)) (node (lf 6510338135) (lf 7379517383576880857140) (lf 6510338135) (lf 6510338135)) (node (lf 17249001705) (lf 1130533263338471512) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1335435) (lf 3293443) (lf 8781316788803793485836) (lf 1335435)) (node (lf 3154485291) (lf 878296496611885096) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 123159664394326) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798663) (lf 1098963530357309448) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 3440961) (lf 1044936275599491108) (lf 1155085)) (node (lf 12148170899) (lf 1008905283517022260) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 7379472340983537303592) (lf 14295916691) (lf 14295916691)) (node (lf 139104396091565) (lf 1044920335634071572) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087049461892) (lf 3342701) (lf 1153040265150922822) (lf 954862087049461892)) (node (lf 499739) (lf 1135024766928781398) (lf 499739) (lf 499739)) (node (lf 119311441764553) (lf 9297969755648862617644) (lf 119311441764553) (lf 119311441764553)) (node (lf 68727329300533) (lf 1130522266074546232) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 352291) (lf 13423108168) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 109962706092076) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 9298239976024551850036) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1153056760913527000) (lf 1071986464089030764) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 9463472261) (lf 3293455) (lf 6789149494732342476814) (lf 9463472261)) (node (lf 59926403915789) (lf 1135014319756378152) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 7527046286976412385308) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282160193960349040680) (lf 1130504670935449612) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 918820095354028164) (lf 3457353) (lf 140753326932004) (lf 918820095354028164)) (node (lf 101167217918100) (lf 1080963977066709046) (lf 101167217918100) (lf 101167217918100)) (node (lf 134704470319301) (lf 9371729708147047514152) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826438324271) (lf 1130522263792844822) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118209782210711) (lf 3277175) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 1144052852273938499) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 8855401020266358947884) (lf 1827027) (lf 1827027)) (node (lf 16443547829) (lf 972885282054144068) (lf 16443547829) (lf 16443547829))) (node (node (lf 88859811120682653817520134) (lf 15033983072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377182341) (lf 131953073193006) (lf 125908377182341) (lf 125908377182341)) (node (lf 827427) (lf 9298113886230101524552) (lf 827427) (lf 827427)) (node (lf 14020088513050675347548) (lf 7969633025762309292040) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4764917767) (lf 3490079) (lf 6789149498030877360148) (lf 4764917767)) (node (lf 131403384971407) (lf 963877534184423468) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832738445) (lf 9371864809538799108124) (lf 14832738445) (lf 14832738445)) (node (lf 16175145129) (lf 698139315632504846) (lf 16175145129) (lf 16175145129))) (node (node (lf 783713206178758790) (lf 3539287) (lf 7305793459875714990136) (lf 783713206178758790)) (node (lf 93696104730988573316399126) (lf 963880282359513160) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254295) (lf 7822284270745919422504) (lf 65426915254295) (lf 65426915254295)) (node (lf 16040911023) (lf 138001997414436) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478164998020038606860) (lf 3506559) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523358271) (lf 139648446742556) (lf 8523358271) (lf 8523358271)) (node (lf 8389369941) (lf 7896107279136445759534) (lf 8389369941) (lf 8389369941)) (node (lf 16577880247) (lf 1130522267014070342) (lf 16577880247) (lf 16577880247))) (node (node (lf 8486322024707295297670) (lf 878296495806578716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503909063) (lf 116560447045686) (lf 15503909063) (lf 15503909063)) (node (lf 1925315) (lf 9371954913417183887446) (lf 1925315) (lf 1925315)) (node (lf 115457101795695841518534718) (lf 1153012773199069192) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 548883) (lf 141304224686273) (lf 8781623031379431981064) (lf 548883)) (node (lf 7046766601) (lf 918841536971112478) (lf 7046766601) (lf 7046766601)) (node (lf 128106595147973) (lf 139651399532616) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 891797947497889800) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812293645844612) (lf 3408183) (lf 1153030366324899862) (lf 900812293645844612)) (node (lf 7583834157) (lf 1135002771931029550) (lf 7583834157) (lf 7583834157)) (node (lf 1843405) (lf 8855392005370522796062) (lf 1843405) (lf 1843405)) (node (lf 62129722466349) (lf 140754333843470) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46732801187861) (lf 3260771) (lf 9002983993249698086980) (lf 46732801187861)) (node (lf 1405158271937331240) (lf 1008922877850550356) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 9076798002144061571222) (lf 6641611587432091074604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1990771) (lf 1044926383417786406) (lf 1990771) (lf 1990771))) (node (node (lf 12953313437) (lf 13087653934) (lf 12953313437) (lf 12953313437)) (node (lf 4362575929) (lf 109962437656616) (lf 4362575929) (lf 4362575929)) (node (lf 6376054815) (lf 7527172400960118521908) (lf 6376054815) (lf 6376054815)) (node (lf 16577798329) (lf 1130538760896692312) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 1153022669072302092) (lf 7158066364012550996100)) (node (lf 15772000427) (lf 810740302842593320) (lf 15772000427) (lf 15772000427)) (node (lf 15638012041) (lf 131956428636256) (lf 15638012041) (lf 15638012041)) (node (lf 16577798375) (lf 140746615382024) (lf 16577798375) (lf 16577798375))) (node (node (lf 5167620109) (lf 3178821) (lf 891820483057057828) (lf 5167620109)) (node (lf 8929043885775664726162) (lf 1135014320561684532) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 8855211866882985787432) (lf 1744981) (lf 1744981)) (node (lf 130307497500845) (lf 1130537656821645332) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836371475) (lf 3285391) (lf 1153052359779008582) (lf 47830836371475)) (node (lf 1007679) (lf 1080987063388209219) (lf 1007679) (lf 1007679)) (node (lf 14564368585) (lf 9371765739143089799212) (lf 14564368585) (lf 14564368585)) (node (lf 13724936101522781667380) (lf 1130533261190987832) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1466531) (lf 13690830915) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 123156845821996) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556802136) (lf 8855337975369133785142) (lf 193520556802136) (lf 193520556802136)) (node (lf 1153056760108089528) (lf 1108015261108060268) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 13221601413) (lf 3162391) (lf 8560172033800502018062) (lf 13221601413)) (node (lf 129753983303820) (lf 878297596391964716) (lf 129753983303820) (lf 129753983303820)) (node (lf 12249124496039062568972) (lf 8855220867485170778140) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13282160193960214593576) (lf 972862741059141644) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1171471) (lf 3375437) (lf 8560118003799113007142) (lf 1171471)) (node (lf 134152768102548) (lf 954868679756505152) (lf 134152768102548) (lf 134152768102548)) (node (lf 134704738771093) (lf 7822230227550390878248) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194347) (lf 1130533258909286422) (lf 16175194347) (lf 16175194347))) (node (node (lf 963870386419851410) (lf 3219847) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575901) (lf 94568469331996) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 7822230230848925761582) (lf 1728715) (lf 1728715)) (node (lf 139104664330421) (lf 1130531062973005892) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 127005338443943) (lf 16107724912) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670170696942895236) (lf 105565196386356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942147) (lf 9371909869724328706120) (lf 942147) (lf 942147)) (node (lf 114852565098911132447113276) (lf 1153002877594271752) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 9076626827968315326484) (lf 11208302727)) (node (lf 1071952929991475342) (lf 1080971124496269356) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854107422429315212) (lf 9298239962830412316700) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 747682759824424974) (lf 7449976939) (lf 7449976939))) (node (node (lf 106505) (lf 3359067) (lf 1153030368606601272) (lf 106505)) (node (lf 100617327796375) (lf 954875276826345539) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 7822320299542938452008) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129856946281) (lf 138004279394340) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14832345229) (lf 10940022812) (lf 14832345229) (lf 14832345229)) (node (lf 4228243487) (lf 98966650126366) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 9298077843139431333934) (lf 8389369885) (lf 8389369885)) (node (lf 16577781975) (lf 1130533262130511942) (lf 16577781975) (lf 16577781975))) (node (node (lf 22542605918217) (lf 900827138327379996) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 138550679928886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1597603) (lf 698134917183275016) (lf 1597603) (lf 1597603)) (node (lf 9445881521099733975230) (lf 8560117987306438590472) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204357) (lf 17248821441) (lf 1153049057083326472) (lf 1204357)) (node (lf 128105521160329) (lf 1008913529518686238) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490512009) (lf 131955086458956) (lf 13490512009) (lf 13490512009)) (node (lf 1892455) (lf 972852294557827080) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3277113) (lf 828753594659684388) (lf 1138699)) (node (lf 925737) (lf 819754099167117364) (lf 925737) (lf 925737)) (node (lf 1974497) (lf 9298122870339612098590) (lf 1974497) (lf 1974497)) (node (lf 139104396091627) (lf 747682760227078164) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108525670547) (lf 3211625) (lf 9076861041537218084932) (lf 117108525670547)) (node (lf 106115288719529) (lf 1135023667417153620) (lf 106115288719529) (lf 106115288719529)) (node (lf 1777753) (lf 8855220876281263800364) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 1071947981182058534) (lf 16443662515) (lf 16443662515))) (node (node (lf 12886196380) (lf 13087703092) (lf 12886196380) (lf 12886196380)) (node (lf 17248559289) (lf 123156577386536) (lf 17248559289) (lf 17248559289)) (node (lf 1827031) (lf 9298059832039456702516) (lf 1827031) (lf 1827031)) (node (lf 17248985273) (lf 140754334449752) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 2483101701) (lf 3178761) (lf 9076861010750892507148) (lf 2483101701)) (node (lf 1417261) (lf 900812295390167080) (lf 1417261) (lf 1417261)) (node (lf 7181279307) (lf 139654083887216) (lf 7181279307) (lf 7181279307)) (node (lf 16040911047) (lf 698136016963354636) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 3293509) (lf 972886377069330468) (lf 95118293049483)) (node (lf 64325255864357) (lf 900819991971561526) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 6715398561528040243240) (lf 48933972254741) (lf 48933972254741)) (node (lf 8855504637150434525356) (lf 85222217777174) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10256777044239291965458) (lf 3482023) (lf 1153051261475323992) (lf 10256777044239291965458)) (node (lf 1564843) (lf 1144037459110920259) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 8265006130714777223212) (lf 761883) (lf 761883)) (node (lf 16443662549) (lf 1107986673805738040) (lf 16443662549) (lf 16443662549))) (node (node (lf 88255274414891845003001860) (lf 14227767363) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 98967723868206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821465) (lf 7896107289032050409536) (lf 17248821465) (lf 17248821465)) (node (lf 1040507) (lf 140754334629998) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1006706695) (lf 3391773) (lf 9076861011850404134926) (lf 1006706695)) (node (lf 3154468903) (lf 819749701120606252) (lf 3154468903) (lf 3154468903)) (node (lf 13758980293) (lf 8855247889082935050268) (lf 13758980293) (lf 13758980293)) (node (lf 15638257833) (lf 1062934733606715404) (lf 15638257833) (lf 15638257833))) (node (node (lf 9961448981879698046982) (lf 3490125) (lf 1153029267886997542) (lf 9961448981879698046982)) (node (lf 65424767508519) (lf 1008913531800387648) (lf 65424767508519) (lf 65424767508519)) (node (lf 8117540287063797563540) (lf 9371756729744811786280) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192058031) (lf 140754333909014) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 237595) (lf 3441021) (lf 237595) (lf 237595)) (node (lf 8389107765) (lf 105563585773596) (lf 8389107765) (lf 8389107765)) (node (lf 1663131) (lf 8264961095818015064110) (lf 1663131) (lf 1663131)) (node (lf 69826975162455) (lf 1130534361507938372) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 100617059360903) (lf 17046683683) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630687883271) (lf 117659824472116) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990885) (lf 7896161338824648720460) (lf 1990885) (lf 1990885)) (node (lf 1153060609606975708) (lf 1044909887320260616) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 1153051256911921172) (lf 13355835527)) (node (lf 3154485289) (lf 878300895061114926) (lf 3154485289) (lf 3154485289)) (node (lf 1827015) (lf 8264898036627138740254) (lf 1827015) (lf 1827015)) (node (lf 15906726091) (lf 1130511268139532302) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570224147) (lf 3539291) (lf 1153052358839484472) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 1008918477656555596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110881991) (lf 9298059825442386935848) (lf 122610110881991) (lf 122610110881991)) (node (lf 1657386792662171752) (lf 138004682096676) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 34636696838159) (lf 10603749406) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575599) (lf 112160789856286) (lf 12953575599) (lf 12953575599)) (node (lf 14832804045) (lf 8265105211006091182126) (lf 14832804045) (lf 14832804045)) (node (lf 140204310421687) (lf 1130538759688732742) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7046766631) (lf 1008913529384468508) (lf 7046766631) (lf 7046766631)) (node (lf 40136939708425) (lf 116561118134336) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852597349) (lf 698139315229851656) (lf 7852597349) (lf 7852597349)) (node (lf 141304359002353) (lf 7305793433487435923464) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1153055654153191432) (lf 1204359)) (node (lf 1044936279962468488) (lf 1135014319085289502) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14564270277) (lf 123159530176596) (lf 14564270277) (lf 14564270277)) (node (lf 7047274535) (lf 1062934733338279944) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3522875) (lf 1107976775717404708) (lf 9597722763)) (node (lf 3691421747) (lf 954862082686738484) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 9298239963929923944478) (lf 1728595) (lf 1728595)) (node (lf 130307900154029) (lf 1130511268542185492) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136283269) (lf 3178861) (lf 8560262136579375169606) (lf 117110136283269)) (node (lf 12953526453) (lf 1008923977362178134) (lf 12953526453) (lf 12953526453)) (node (lf 53332287332425) (lf 7379508371979579588652) (lf 53332287332425) (lf 53332287332425)) (node (lf 9224480056519836713138) (lf 882806692436803640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15033958558) (lf 13087719478) (lf 15033958558) (lf 15033958558)) (node (lf 581699) (lf 95669054717996) (lf 581699) (lf 581699)) (node (lf 1826975) (lf 9298113875234985246772) (lf 1826975) (lf 1826975)) (node (lf 17248887001) (lf 1130534363923857512) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 4630618117) (lf 3195149) (lf 1153003977508569102) (lf 4630618117)) (node (lf 59926403964941) (lf 1008898686447255592) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980235) (lf 8264898035527627112476) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 137998104821772) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093893) (lf 3227975) (lf 1044953867785797668) (lf 112710479093893)) (node (lf 101716973740181) (lf 954870335600754742) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 7895990182247599030312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1957999) (lf 828747553654112278) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532435) (lf 3342709) (lf 9076870070726705397868) (lf 118208171532435)) (node (lf 1466523) (lf 1135039060579942512) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 7896125292435443646508) (lf 1810643) (lf 1810643)) (node (lf 16980549861) (lf 891820483057057819) (lf 16980549861) (lf 16980549861))) (node (node (lf 30239724199943) (lf 14362894422) (lf 30239724199943) (lf 30239724199943)) (node (lf 125907571875973) (lf 112161863598126) (lf 125907571875973) (lf 125907571875973)) (node (lf 843877) (lf 8855446067257749012544) (lf 843877) (lf 843877)) (node (lf 2056427) (lf 140754334695542) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543626759) (lf 3522845) (lf 6789077440436839301140) (lf 1543626759)) (node (lf 7449468943) (lf 918841537910636588) (lf 7449468943) (lf 7449468943)) (node (lf 14832738501) (lf 8855337961075482624028) (lf 14832738501) (lf 14832738501)) (node (lf 15638241481) (lf 1107970729880502284) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911367) (lf 3424597) (lf 1153040263003439142) (lf 96217938911367)) (node (lf 65424633159703) (lf 1135014321366990912) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834291348) (lf 8855256902879259574312) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114718443) (lf 138001057775652) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269907) (lf 3359103) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 117658213859356) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 8265006131814288850990) (lf 6510321741) (lf 6510321741)) (node (lf 13798732086116386390070) (lf 140750642962500) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 6715398561535624495238) (lf 734173611149213724) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821732469624815622) (lf 139650057355316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 9371909871923351961676) (lf 1990887) (lf 1990887)) (node (lf 14093884496544902529118) (lf 6789149491433807593480) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 1107967979624366102) (lf 7305658333200028598407)) (node (lf 385065) (lf 918829992434565166) (lf 385065) (lf 385065)) (node (lf 1826959) (lf 6715398556030482104350) (lf 1826959) (lf 1826959)) (node (lf 9224444023324234301610) (lf 1130522263255973902) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 3440993) (lf 8560181070686570725444) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1135019267223158860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 8855392010868080934952) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419363561) (lf 17181925412) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10551960982613777399822) (lf 13087604776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292319) (lf 131951999451166) (lf 12819292319) (lf 12819292319)) (node (lf 14832738461) (lf 9371954891426951331886) (lf 14832738461) (lf 14832738461)) (node (lf 17249001717) (lf 140754334302278) (lf 17249001717) (lf 17249001717))) (node (node (lf 3825541157) (lf 1135014318951071772) (lf 3825541157) (lf 3825541157)) (node (lf 57730333745221) (lf 138551351017536) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 85221278253064) (lf 7315693637) (lf 7315693637)) (node (lf 17249067201) (lf 1153029265873731592) (lf 17249067201) (lf 17249067201)))))))
set_option maxRecDepth 524288 in
private def p36649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c691588b0a56b00e490e52b3834a18ac0e351e98c6647a2958c25b03894abe0b5804d24054ab61cf862709c60f7a48ec91d10fd4aae00980230c26132c1e745138a260212954c21f171d4a9e0b581a0a54b465c45e52a391f221f2950c5e50dd513e627c84f50ab14a7e94c864aa53b192c94dc3dd2533485448a529784ba071290ec39d0c0612d41dc4513907a228446283dc87b70e7c1ed4411874e104490e45118a22151c28952958946143a949c7130c2617c2948c4b70771487e30984cb243d45561d29154a51f00e40425247809a05ac923528185be4a0248ec8a1123a191a946c4e5180d4a2e31384ed07bd4a26933805d12364a1e042883b91f220ea942c06d01210bfe31d807107dd0bf617e833505fd4a0e0239252a41b068c9065281834a49d293fc071012149f60a88017011921164a28844a4f713f41f75279802e004c0a5527780260532916d22d010949d630f8065038d49ce43d8851925e2142938c2170862024a937c1590f6e16241b987e312be05f2936c59707c6142a8cac07d232949ae2cd850ea4d3167436c87eaa3430e148d051e386a20d2c1a68d2682a7011c045801d0191053e0a9801f029d1af63b691e28d7303e409045d58d7a175435c52678c3a192a264c4c90ab1499604f80c483cf0dfc1c181e6a4c70df417b526181f2053292fc5d30baa1baa92ec8a11239496e4a688bb07b906d60d1803d048e06d292cc0f9024d495e08e82caa4ab027c0735253813e0322928c1ab249f18f40f3524d86ee46a244fc969066622b444f42e585ca25964b2889192962242925c24d04a608b4063524989722f52923c09f018d49160b0815b018d490e252871e9277253c49d5241a2ba1baa91fc1ad045a00ba91ec2d7038d48ee01085f0a47318ac1eec39f07b948de1cf806907bd48d6438893d925e24f2919c343049548c60288122a45f06ac31c85f0a45b22ac41b486d90da48ae4a78838910b251444252298c920714913c8ab1229489645d894d106d488e115826aa4433cd415a8eae92af12fc4ab88df9296237a90fc3a5084e487602583cea43717c43de87190ab1254e0d19189037120ae4a9882b243323f42d443b7873a0eda90bc39f07b148564a688ba99b30b5c66c5213834606d23e4c7b50f914846036808c8f8f1ed43e3520f8f6a0d5c3e447158f7a1c542ac520d856a17ec02081b6a41717e41ff864aa413069403282d5038a481e1868877129a224a051c22b0146039a902c74f0fad480e07c8122819b16841c387f08197032c00a80cca2c30cbc1929160a4031d2c39d85f0a3f70d6c34987cc8fb3240c48288a88a6b1eec1bd8595100a1fbc31a85730fb219d409244558b2a47ea227c44f0a6a11528ffc55d0a3e16928fec7b90af21d043ed51fb8f7620148fcc37b0fe147de0ab85a909720592095c57d0fb104963dc87d70fb21c4c30785f0812b049400b812a812702540098092a3eb01441e551f3895611ec28651f18b561f948f7c85d11f547b61c287f2a3d718341e451e983560ba410981e4a3cf1bcc30c864ca3cb17ec0da4413874e104a8f1c3810fd9478627d83ee85e70bcc1778348a3bf067c2ba8196a38b002c00091c4a3bb0ab41a451db8e921eb28ecc3a7082a18c41f751d7854a0be28eac051024d474e8e3889491d7253448a4825904a23ac291417382b605ca3f9c7bb0fe5225e4978896a3a3184423583c8a39f15dc2ac48e980120004474484b929e212a494c94d12513a2623884770a061562743ce891d0e15628e6d1c7122d22de47c88b6a39705b42ac51c98306052c01280e691d3044c4748522a38f253c436441389fa104c1f74875896e3012414c82910e902960b080a4a38b17e4325917f0771239649788ea90c3239443051bf88f646fa8d7d1af10c1470e35f8270906b218441a91c191f616aa8dfc47904e146f63dd81e70c7218f43f951bb8c7a07928dcc1ab03cd46de07f814aa36b03e40a551b396e606445ab51b181ca09c28d7c96111f546b608d8117005d46ae07291a9845609c28d3c57709ad46960c981951695468e8c785aaa3431eec2ce86e90fe1467e0c78b50a33b06ac31f81e6a3370c8c5ce484d925e2132491c945124523a6474884aa3331ee43ec5197929e22c28cac63f03c922ce49189451165464e47d88e192c223828c8c85711f9463e8a688fc91cb25844a8482d905a23928c6cb83231730040c78b66a31322dc47c8872a30f15f423748e9929e23a28c2c88b129621628c1c22b04954606191866b0f5d1fb63dd87eca2ff22c44a78916a2fb0d9c1b88d5aa2f719d435a51799116252c4ab5177845609b22d6c5ad12b545d605389358d0245c2417c82f1269458e1ac9162a2e706b40d78348a2e308ac127516f90ee2534457516d8f721ac43ed51578f6a455a8b5d159072145a6452885792aa215a440c22b049611a4126481f903e2204114488992aa22228b3c3a9075615628b2c1050e4213628b1c56f22c31a343e6515f854a45761158348a2b7055c2b78164a2b3453445251578ade1f2a8aac613079d454e43588ab929a21da419c8331155242640f89090ba1454607c802ea29f128c26c514d92aa254a8a5c8a322932584430495f92ce219e482886690bb25844af4831814e093a2d7c95f12c2228a2d6c83110b914ce2d785330b59451e33f83430ab1) (ReplayFast.packedGroup 6 0x4b729a0c2c509a94cfe28c8b94a67b0b642738be8a677485491c5339888a032299bc5f9038d427e850877f213d4cd62fb864aa667180c1dc5331899a22fa98bc59f06fe0632980c25b03894bee025860d07994bb615282c8a5630a9c0815205896e4812952c215213701bc047464fa136429c0fb90968c9b4a941ef45bf8c9e16fc326515589a64552949c07122c14a2e2d0818ca51310fc052527d9dca3b9c2ac507f85aa0b5c83f5205a40a17e40218917232e0ee2914c06104b6187c0e252058bf219228fdd23925464aca389c7b10e261eba8fbd1b32471479630883cca39319843c687990e3e17c28ded2390c56096c8d9c8c510fe071284dc20d03e6426a8d2c63903c500464268010a2c718fc1f751618c620fba8a3c56323ed0f3e1d283ce92c301cc93e495587fa4a22475c61f11d5109621292fc929f016c980494d80e647224a5c1ab2379251e3df9146928b0e94998493787f24c5a497c6f125f5244e02d92b08b8f01942e34911874a4a4a487c0692515243603492ec920b068c8f249038f6a47ea47cc56122c114d63dc920488ab14d422a48f7a34a46ca0b2c15702c905fe0ac817e8f9f1ed43e741b3834606ca0dcc1a3037106de0d181b682cf055c0b3416982ae05a21ddc39d077506060ac818082fb05640be417b82b205ea0e4c1a503910f7e1cf83de838b06940e241c3834a070a3f0c7b70fc11f9e3db87e68fc71edc3f147df8f6e1f7a479c7b522c51f2e3da87ca87c30e7c1f047cd8f6a1f323f2c7b70fc922b61ff922890d322b4434485f915a217a46bc9051205228648288d684532284114483d914220f2441c8f91105209e47c882691db23e447648c391f2230a429c8f910a5211e47c884691ab24dc46a48c7926e231a424c9371091222e4a5888a9137255444d482392aa208a468c95511a122764b0889c911b258444648f1925e251a21cc94508710a8e4a782a2907f253c41f4887929a221a40ec94d1039174648985d091df24442e848cd921e1742465c90d0ba114ee47b853a919323cc29d489d91de14ea44dc8f10a7510e64658438910f232421c4883919a10e2199c89d0665208e44d83328547221c1514229910608a2008c823002120864108010903b20740084827904e00422f2c5e50d694b2e03192caa56701a495952c587f64b120f3c1ab03cd490e3de9242836b18040da52698f7649a291cc069247104ae3dc812aa41b081c90651f5874a47d28fcc7bb23f147461d291d0a3d70e948f5441380f6104a081c15f02051c7e3de871e846b06b411a47eb8f761faa3f7c7bb0fdd1fc63dd87f083c706ac0f141e1835607820efc1ab03bd0f2e1d283ca87a30e941e8467f8f7e19fa3ebc7b90fad1f563dc87d48fa71ee43e943ef874e0fba157c1af055d12b61d584ac831b05740c647db8f721f6a8abc35d22ad0f361d283cc87930e941e451bb80f246ea8f6c59d23d94c2631d9308a3d301e48f440cd8f7603328cec07d233945b62be916ca663118c1e65329867a0cdc17c43d98c3a0e7c94f83d8a4eb0ffc9945195842246520e3c61f034a489c0e348f58a760ccc99888f4a4e701940d2927b24e649d2948c3ff252148a6021929091d707dc91442ff88360e9c27d82fe90ef187443b88eb24cd4b5630892d4a2bf0df48af5331920a2272997c2b1024d4cb60378211257521fe450887ea5bb07ec96e48bb8706067a43bc1a5073e21dc45d81c725720f7a914c1a504ba1bcc914532b87160c42994c043241645fc9485227a44e192a8ddc1ab05ea46ea993d29b0c914c962a78514a64706ac175863d03c14aee0d592baa64312fc98fc8fd11bb255446e5291873a17e49485311873e4c42268c0fd0ab1132626884c887730e741dc531d834a071a96ec1a50c3e4b72927c07903560bd4927531b8c3a0f7298cc16b02414c5e2fb9266a32b06ac8ca5315806a0212989c0dd005d4c4627283dea52f069494b519585d24652987c5f90c321bcc32452bb8c7a4aea986c6770ab14c2e1248348a4bb497441e51ed8dd247b2458c8b101094b4628392d0883301ec20c4487890e1562984c3a700f614241f7490b8d961744495894f12154c1e2bb84d8879f01441e783cd09a24c0a8f8c58923e14c161c581969243253c490530388761562980c1f925ff0b5c903923ca5fb012c0484841929a2102496c94512594bee12285ff08924b6297cc04901214bde365893390fe228449952f58096023244cc96111320cca979c6610be148b691692b1834a07d495852f18c1219d437c86b6a5df12f466752ed85aa4aca975c04901194ba60d59194a5cf1dcc17e44df8092022a26dc4db0a7e137a972c7730a2122fe1d283ce908b211445f52e38a9e152428552e1808e022a96fc0470119213e4a6884e8b8f171c2df92dd85aa071a96dc54f0a154b561d2804f25a90afe15f8348a47b069491e52d98cde1a5296bc16b018d49ee0798138883318c41d3841924f54a2e1cf82df25164acc951d2a311854b5623683cca5a7016404252d18a021562967c5970ab147861d3862f08324782966c6230d954b2e31183dca59305ac02680c6a58f1d8c2f852c580ba4ab2961c71706914b064a7890b0ba107960d581e4928325344a052bf834a016c91ec62924794af633a86b6a5770bac0f252b989c20b440a852b790ae218a915c2330691)) (q (ReplayFast.packedGroup 6 0x45560289154928b013c4a253a188a24e7e46a88c8a73b181496e4487890a121a94bc625252d49960b59264a737109c80c80ed20ad4e362139019006e43129c3c2b7270d4e2630383b6a70f18140db53778c464dd61fb83dca53b10f433f5227854a0bea8e9d1d3061943ce9ba8112a1c312dc9be4431884e406421883f7009e445a84dc40f0799258631f81e28c9b109c80c8201218910c6213901907e20fdc9bb44278c9a426c4b0842703d210c489e81f721c201bc970509ba712109e3268961084e44ac038841b25bd109e4b080470c9a109c87992270c3a18ac89e90e10862085c84d52278c9a109c879922724e244f2913c961008e19349c3801d00de01ac8709057245221e48e3842d218a489c1fa911708c60f2c06484cd046e41d40208904a44f4a749c3806f21c201ac82b922724514e1e9c68961a73607a421390f3042243844b0909300ca085c89e861f218a40dc01e8241120a21ac455930120ae071412e9386a73719349ccc42d01252586326842d206e024c21390f303d2085c10890c5227a43842fd861f25ba21ac455922920ae1934216896126dd4e5e1db917f0c914e36326936b885a4b7a98ec06b01194b7601e82412425109e213938d22794a7e02182b5036d46ce44b831092c301a4036808d0062011c86290370482484c43588ab242a4acc168896109c20f828a2c06505aa4c72213d1b321c207cc326861f084e44ac20d929f253a191c48a88ab2452451482b80650912424c89f84fd04ba070c1688960a53b19342fc85f7222e487c8a051458c3e48a40e2905704ba4daa213d1b321c2187c0f9864d00d24a7488b921f084e45042fb92f525ba01ac4559057122a191c37691450b6e127423180eb206d4a768d990e100d2187c0f985f907ea4a728d9c64d085a43148d982b520ea4e4603792eaa3674e3489e820d236601bc04651b3809646cc88b538d8c9a1e7c8a251b3a18a17e40229385036e44ac8e3929f122e46cc3235385808a0fd40db91cd24cd4e06152837d05f54dfe29e850ea6e3471c48b8648a6db128c96752b9808a181c9c982b5252322e441481b68c9b44d4326929122564e0486292b90062012c0248047222e41d481b83f3096e09049be52b98c9a01b49b891350c9a4a44895936d227a431403692b90c0e4e1295cd36d227a43149c0806d27224e3495c911701f2011483a9393117220a40db82b526fe022a9c8d36d227a43141589390a72b01a43159296a72712dc1dc5391a70201b4045808d042a10a48709117008a06dc9c7d33b10d54ae69c0806d271e21e445e808b042a4384034862b25664ae41ef538f80da465c9c79385a70a445a9c7c045077212bc25b812720e94e360369385885202329b6d0c5270218741fc85fb270a4db4879864b122e24548cb91c7242a483483a80f9265e445c9c682b1056e049c2699140a71b06dc00083dca70b00c40258049008e445c83a9037096e09049c5536d8bf601b49a4808d0422438403483f90c3a4e04036842310ee445c07c936ca703431410181eb03fe44f487091e921e54a4689a93810062012c0248047222e431483a9037096e09049c2938904824df494880eb20ad4e2e10183ff26f94e161f8841d26fa080c89e53818c9a105c908537ba3a60c4294fc6f326f546ce30c937a915b05ac0cc464d915a44ac20b88ad225601c432692df206d22b6849929f20ae017c3269037008e44d427288ad2366438403792a5011e44f40f4861d07f243141ef85fb270146ce272805f008e096c31591b3227a4e14462887f26024e260f48092a70b13941ef83f326ef445c3068944a36718ac1fc81f723660f7a456d09309ca415c02f83f1085e44f430e83df118a21fc45690e103ee4c02456c3f12126139482b805f085e44f430e83df1186246c45e919700de108c88b88ad20ea137c0f4920aa53f193481b804700d6022c849913503d243149c283f126ee438410a913d0bf6105c895806709ca187494f5381a532499a9bbc3f1270201940dd90c526ee085c89e85fb11d64e1e240913ea70b193481b938380d64b7a326d13501d6415c326806b27064bd488b5383814e4a449c1824121894e0e1298ba6a6fb181c909918907714a461f9936e8c9b44d484980eb20ae01ac9c183f1082e4df421784df2256445c89e907500ce139401f861d0c9a4a429c1c3f1212644d40f48417085e108c895913d222e019c272861d0bf24a7e94f83dea703105c895537f842e43ca9bec04b0846023a412c82511814b7697a92dd00da424a9bdc479227d4de62cb850aa6ef145c09683d30a22139487090f305fa0b545f45375909a21c29b9c30305fa0b5466d537187e202329b7c47b22554a0e02285fb0c92245c8cb91c7076e484c222823725054db693a9074a6d7122489f5339a4260edc11b9338a65f01141dc81b7095e4cba0fec61f03fa07129b4c05b03fa4c529b3c2690c7246e28d2c26923494d2e9a59216a623019c98848458e6a17c21edc84507b50286124867901414d961ba8398a6c716a444d88fc8b8317049ad53618c7a078a9afc16b059d4d7611985f083cf079c9ab535b84be1b2a9acc4d307a14d5e2cf818c8cfb19f4050c0a104694d560f9890ca6a7168c0cd535187020d229a7c163269b168c0cc534b91ca23029a4c06d01154d1e30886b2a68b058c0d0534380ca) (q (ReplayFast.packedGroup 6 0x1514a1fc46f1eaa4bde2248ba894bb18cc0f14a4fa5ee07124f2c9e50686093c0af833902c2515ca228a5d149e09b40d5802f28b6512472d86f114de50fc729870b1cc151260ad9448a8b751140ad89e7015e395a527d445149e511c2ab815f0a9a058478b81ab005e51661d3848aa8a3097c0738e36a88b5144a228e56a8af27941a1824f0aae057c19c854502c211bc1d2802f035609b4a238f17149e5144a2b8e56a8a309041228ef09e2f514412f825b1e2d51462ab854d0a8a154c737825d1d0d511e0b0815d01cd279619c8343049e511c240826b28a2155c0af854502c2515c12289e5149e00bc1d2846f14ba1124782825b1ce9515e7208e371c7a096c1218a4e93cb0ce41a1824f288e12041359451048a293c4f2849128ad27960ad824513ca02bc52e5457850a29aaa2ac365072129760af816114ba297c0175453a8a607ac1008e02a8a73b640fa8dfea8a3395c240944f81d63a12a25d44b08f23db2a25c62b00d24c042408e84a88f155c0af854502c206ac01783a508de511c72b8ef102b6090452f9449815e279aa23c5450aae0e9423783a7288e090c3008a5f2892392472580452896394c37a861d07ea51361019371a6e22412a25c5450aae0e94237824314be51243808a6f0d16512c730544984860e942a2844928923d343808a6f0d163d7ca25ca710f261f6aa24c243074a1bd453787031ebd511e1d28e3d048a297c2248ee0a87f0d0c1278e57287e396c72b8343049e0ce4720826d04ba5114527c15f02c2293c526802ea87f057c0b081ab005e0e94724943f288b090c71e5443923620ec04280ed00ba38dca20c47b1c9550fe1d38e4b07ea125452d45358af214d2412c4e3104a4ab2a1ec0b302cd50ee308860f09a945ae2b0916b0f9950e64039198a86f166c3b981470a1d50d640385810fae466439a942a914f2244453467b8f7e19ec2ac5433835a06ac135411f823e1d2426d5431827e0514017542f8b121edc0ab8563113550b61188270a8571a8434b85f0a8531cf43a685f0a84f158ca0754258ac6503ca11d1910b5150862b1940f283f46442d5541d8c26455445f941b817e05caa0cc54f0a92143aa0bc17f282b46bc2d4541390ba45241b993f302fe1afc067848aa64b165c992848aa823128c2cb83e30a4e49b4286926f8ea604b4937540f86b202b40b3540d887611ba95ec6fd2579502e2bd880928131d043eb54078b024662a02c6430f59500e2cb83e909155006374826e84e71dac2cc87ee84df09cc19b826ea4d31fec3b59268a7ff1dac8f649038abe20ac481480190024fe636d93f8a7fb072c9fdd32904d94fe61c287f0a7df15cc9f741e18c7a07829fbc4ab02054fa62c883730eb64fa29fac07503bd4fce1b985910fc94fc622180a4a77304149dc53ef90224662950c5df25414fb62b587cca7d71c6425653e982661f9c4af8180a387033c8e153e788a214e42d253e587a6122a9f1c56b12054f863338222a7bf041426053dd90124f6e3a187d6a7b3075c93153d7904e23ba9eac6a30d3217c29e9c3670fc54f461ab87290f954f3e36287e4a79b0a9416553cb8ea604b417e53c990124f1e2b987d6a6674ccc225517986ae45e43e553c591222192406c57310194f0e31c81e0a78321743f253bf8556129c081480d901a4eca9dec2c90fa209329ddc4a30a194ee639082caa76f06f417153b580ea00ba9d9c6a723314ec61b987e312be05fa9d7c68108a145e68bc82bca75b0b349d5c33d04994ea625184d4a74f0cdc12653a58a7211429b3c0b326cd4e6e3ad87e2a71b0a7c44c5367875e4d9c99cd339089d4dbe99c844ca6cf0d4c2b280b3021e05a299cc8d510b54cce450895aa663256446a8450a65f01448f25327825a1d4c17d52d7839609aa912c05b07f618ac042922507bd4abe30392dca52707fc8d2525d883a4a4a8e9d387056e474a8d2c045270e462490e515180e645428a0c62b038944fe07d82aea27b01d49b35135897a4cca01ac03509024e6a895c0752349445e23191f4a1e7497432550c58c0e4cba849c717055d0ba603c82e903c941d647184eea0af013c1e55037881a4cc280cc5fb25b9193611a834889ef17ec30c86f326e24b72213c05b252d00d601a9037084e03bc80c44f389fa10348b1443189ee13cc2ac4035886244f43268427203200d41f883fd080a100c8959135222e013c23188b1079617cc2e98613218a12bc2668413228200dc83a9093057603cc87981b68b8301340b592af0d7212bc1589291077100d69c6864d084e406401a905700ae021401a9057227e10c489e86190c9a20dc41d892912361bcc2e08648806b00d49b748b18816251201ac4272032017489f8431227a18643268035009e445c2fc9327086244f4379913e806b109c80c805d227e193401a90572596231441e938d010900d604f8427203222c401c8035222e41d423192d6916310c489e84272032017489f86190c9a144a218c427203203bc81b93a3222e00e49cd847b225610c43269339009a431483a860711624e4c1dc9135097a1e648a048b1884e406401c843100ba22c299cc427203203bc81b93a3222e00e49cd847b225610c402e864d2672021292dd25b10d54ce6213901901de40dc9d1911700724e6c23d912b0862027c3268839232e471c862860726714e8e30684211289) (ReplayFast.packedGroup 6 0x184402584231a251926324815b02ba06642498092a87f1fd43eb54178dba09b29d8c343067205840ae80e7091209b29c5c2b719454d0671887d11c4d3d962a2866d1eca0862997c59127614c1615a8bd088330ce419f91e108320bea729c609067e154c33a85f10f361e3c38f492588f63a02324c9250c92394a622c6090a8a19b42ee87990f3e1f5c35946498686092c6228648a5ef205c0cc4c4582b6057424781988c930a6c38385450baa31143eb87a1067e3114164829b0c9205840af87070c121adc2f385e9005e014c2ea854502b6154c52984d501294b36100820b1db9311614d87070baa05840af86090d6e179c2f4802f0c92056c3a18741012a014a324c7070c1215142a9846108424cbc1e485d5188a192295ec2b91a9d49c618a82caa2a7454c0e24f658f421e6c3eb4f479eca0fec1fb8f469ecb3d042008f6494a715145294e3d806e00cc71e4e539ca603bc70d51e784023bb27aac34306721bac52ec48104d5249614d8343124a297472d824b1ea9396e23c8d3f08060ff472d4d3f9c1e0fd47054a5d924a34fc1fe80ef14b940668e389170c8d34fe1a1824b124a0fc414d833f1bde388c6ff86f3048203ac6f9847b1c1e0fe41fa8e151c16184469f846100a20f246fb84cb1c4e0b3415d8e310e1234927aac6111ea93d6e03488ea9cbf080c80c4925924a37bc6ff8203203213dc8e38e23122e37fc10185fb24ce397a72dc4791e81249610780ef1c7a00dca2189248d73014435c49259c7a17ec8f39267124a396a7aac46125793b0e02e83de9d63080c6ff4e5f88f2383a72ec675245d39261d283a7086539160af815b0a8a154c0919341024138e63088d129a83186c3254d3f8c22107c689c4610799343e02e8c49840a0212529c79914a52a5e16b8a96988b151438384610f321754529c79f0fad279616b8cc8923f138c91246498e82136214dc9e500620d0c12785570a8a0a6c72b864908de3d4448f8e1f009251147788eab14a63114217842d1f323e1425b938a988b3db402480eb1d0a0d0c0ad8339288e12041368c49188a02bc69d4c499d563bc419f83f307ea3e147cc9271042a3cb416381ff056a328a623c3f3128d294e14d8e5708f6513a4a3c9311f09247e14d80ef1cad192672b804b01de387a14dc9e50686093c14d891f128e1514025855708de192412292f7009612040758e74928f247c14d89e50686093c324848101d637ca498c15b02ba249e2dc81988c9300c46f7804b00923924a228e3d0c92394c49387931cc1249e71c8e3d1c92151419f85531cba0b3426e8c468c9317fc37a8203120a471c48b84791c960fd430e8648924b11e4725491f81de0a6c2408a52910b120473c44f38f423bf214dc4f30536080471e80ef0535213e49288b7076d0a6e27981e906860ce414d826d0a8a15342ab8553128e279400c801b067e249c44283ad109e080c0ff8e1b1c0e18cc30692bb0be21e6c38f4885924e37bc1a1824f13ca0a6c44286f10cde0954705892f123e24a49668930924f2794a2285450aae012c2378343049e0ce414d826d09e622140ad854d0aa6249c4278e49040607fc7a68f1f265a47a49388f5b1d863d1c28784e7189202bc69f492786860ce414d89e5288a15142ab804b08de0124378866f09e609b412a8031049e15342a989271c7a24bc48f89290d96188c8df927c924f1bc40f48545067e154c10181ff124e11247298e391c8a1e6c9388e5d09b20b34623c4bd05763482493c5ff0cde056c6238695123e24944938929116e20a436583bb0372185c310810f03ca3a6c1758eb0910b155c2a28e5b1c460914025943e89e70a6c4f2803109e6221442782430c02484c43589291a1e388c0258f549a1f09541a183390cde1bc436586231262012c8df8f4092630d0c19c91bf1c1d22161a1824f04aa0ce413885570a8a0eb423788851dea1bc42a28557075a11bc0ad815d288a38f42248d41092e0662442c5ff0062090c909886b10de24a4491888525ee396a442c66f0de21b2c49786232881213e770804b1bfd13ce14d89e5006251142798601242621ac4948343067209540778e5b237e19bc37886cb0c46392a3bbc8c3126113ce0778e3c884f162ca0b429b884e0a6c0b0815d01d613cc0738df289e703bc213c29b0686093c4f29449288a15142a685570aa6251c0188e3d1bde1804100921310d622ac44284f3084e3902279c66f0de238f430080310402484c8e3891710d6213c0d1801900360cfc2798e530c66084c8dc8e450eee39241ce8d0f12121c3c2f8860b0cba397416482b71a49343e3118a5d9c9611ec529c0ed1c6d1dde7228e3d0346006400d833f00a2183471c82c70be20ad43878a531a1e242431086c91cbe1ddc69444f38c3219241f8840307fa10147248e4b1c9e01442799163233a38e471d84e105a2016493d48858686093c0b0815d28a2328214dc343049e2794a2494451a2638f414d81e9040607ac7298a5d1c810a6e30086f10062056c0ae921310de2214a238e3704be4c1414d4d138a8a155c4f2804b08de0d0c1279449288a05840ae94571a2606d44378923125e03ac0738e749a27012c0b0815d1dc21124689825f01ce39aaa2bc04b28ae3b84224827f1a25515e0f4804b040607ac5d484491e9a29747825449a88a396ca24804b01de388aa24ce5b0aae)))) (q (q (ReplayFast.packedGroup 6 0x143a492c0570c62020401983f1124a10044938f0b0e0e38dc4a3c7a50431249e200805700260fc43188649009a00cc1a18339067e1c1c23c847b237e38dc8ce8213058e106473e8ee91d463e24792825f056a2eda492c013183a192202bc0331bde015c1f892d5124a0ff420189471e81249602b8def00660fc496a8f4d07ee24947b4426982c237ba02bc0571bde09a4492c0ed124909a67b48eed00ba09a47a6803902f200cc0ad860701da3a04234848101963e7411b862324b6484a134c033009e11b492240579bde015c13483a7124e454c60ec04f128f03b423d8e74924f37bc02b8269110a00cc47a93b101da39d247ac61111612216442803284d337bc0198269110b004c211426980ae11e444285f900ae4ec40768e6f04d2016c475488580ae11e4040834302b60ce40ae847b04e225848ce8223062e065a41cc0ed1ccd09a62ab854d0a8a154c23d8e8680af37bc41c805700620586211803280af00cc211803300ae11a447a4057802605e411b8057238e241407684811cd5015e02b88bd01da4c6c442405782c2057402e805b00ae3c1c73c826901cd23d60ad80ca907337bc0bc803302b620e402e861d11ea11a421180cb006208dc77a925b120923d630e81790066056c37988f508d249140658031009e08dc77085fb26e123d630e805d02f24a6c987483982f200cc0ad8f7108d2108c9bb80cb00623d0411b8ee5261e473448247e990721fa409248398a9a0ce419f85530e3e1f443f747e98cea1fa437d86ea8a27468c3e644f3a31e1f320bcc03309e605e410791e682f313cc0bc8eb11c3513ce0bc84f31bfe07fc70387a11c6113ce10084f32599102e7b483f71e9905e60bc81e9085e024a0bcc51302f23ca40f4840b03e63c3a289c17903d2102c10681f71e01102e037840a884711a492241798aae15340bc842300d601bc038806d1d7607dc7648e410915108e0f4840ba5c219220bcc179076f004c02386488537057c0b085e70bd200ba0bccd13025a07a42a685450aa6024c045842d085e105c037850d1c8a135c14d81f71e9a3a9c7b481791f010a6e2a9854509ae1534096850d1e163c1c7828e9702f3139425b8c1c80670a6c77881791c3e10bc7cc8203053605e470f84171eda10bc7cc80331ea23bc430383f1076e465c48b9266876f0a6c0bc8e1f085a3e140198f511de2181c02283f102be056c1dc9393095e3aac024812282f3056c0ae8179124e3e120bcd44f1eda01740198f511de2011414d83f102f20804042417985360204a2780330a2e10cc7b68f5107e220e441b9197242a4ad49628fab0f023eba0bbc17702f223d2019c03326ee395a019c29b0846387c2108f99041e0a6c2118e1f0066102c7b6805d08423e6430e83f10a250a6e14d8f5126ee37ba14dc29b076e01bc70f807528910ede1db829b1ace387c01c8c471e26387c7b68e2b128d311e6b38c471c3d38ae0fa80550c5638ac7668073245a3a126b3cf13076e0a6c1a1854d0672154c035807100da24c4742826b1eda3b347c2850d04b613946b34f2d8a1a4a321dbc3b71c3e0fdc7b68c47853601dca2443b7853601c46238f6c85370a6c7968f9926ee3d442fc92251eda11e47d3914b0062011c70f8ef108060824a2283b7088a4dd2a22d3771ea2465c48b930ea2973cb47cc92251eda11e47d38619074e4ddc7a885f902b60584062915308f608dc7898e851de20184131804503e2452a9bbc04f08c64912912cf2d1f324dd42318f5107ea4dd42318f51088a3cb47cc922525be387a912c5f90c3a00e491283b6a6eb0d0c0ad824d0195489602e88af242a4dd2796cf2d244a387a796c29b27463d440ae8f2d26ee3c4c02d81f5288a3db41fb862b247231d4462887f038a095406a92551d09511678981f527463d441a1815f06720cfc0b083a708f611e47428fa704ea098c65d8a29080200bc7c2804d0f323bc47558fab059a0aec65a53779e5a0d0c19c863303c646fc796829b27463d447b683f726ee080477853778686056c1268ca701960a442488cf49e5b0a6c9d18f5103d251147558ef10c0e512c78982131e5a4a7c435921501da3a1423d84811eda3e9c02e9376a8970d0c14d824d1de207a402d9451115e22ac94b944b1f4d51469d18f510072056ca278f6d07ee4e2422280caa89f11eca24c0ed1d0951161a1804d049a056c0b080c4a887011c04752258686056c0b08649049a011c062515382be05840d5807d005d452e8a992129cd316440bf4e538ade0d743e64e4ba2960e424b0c07d12c1390601080230c5a394a71ec2df1aa9004600881129a7f34fc70d4e3b82b605740cc4e378c1219b26fdc76b0a1537be7348dfb01d603b46f74dfb9cd219246fd8def1c6e01dc03a80731c96390471d81f502b6057471e8e2b124e393a715c4e5244937ee734864900aa056c19c815d01de37cc03b807500e6383c7018dfb0c56065c0cc85bd0b720e6470a84e52892231443f944504fe510c0e482df1c555126701862b07c1511694b84811c45510e7348e0303ee1e3c70d4e698c9201b4038806b1cd224c4a218e4b01d639e2734ce3b01d639a2a21c64900d65114272864900da15342a980710a1a510aa22ce4f01d639f2a21c3390c9201ac1a1806f04d62f0c13d824b17591926324815b067205740cb81990b7a510619183989a27) (ReplayFast.packedGroup 6 0xd22902c07503c947de0b58252a3e30aa41a451e781aa05fa7b4cf69059946f61a49173045e17c28b5d167247d458e02783d0a2a700940a8514b85260a0466047198e3217c28a0c06f03bd44d606181a0a1c316841c387f2a18b159c34687cca13704740b9504985260a6468350378ff646827e4c22f25393dc62978f709f8b20cc1c84faf8b1e05fa7d5c85711e93e9e061824e9f3b1b6c3864f998266163c0be4f898d164fb27c2c52f023a3dc27c0c56f281d3dc61de84da91e723cc2b785ad281d3db62f88f6503b20be27b4c33d04a13d963b387710be13d560b582c69ea31b3c36a85f09e9b08ac1264f4187c61442368c6d10dae17c2794c7b723e1108e0208422876f18ac1db4f2586a245aa687c3fb1a1d3c7e303938483f70ffc0fd4e758e9239d2728c6131ca13aee1b893ce881f3aec2074f178bee35020bcc60502f13c4e202936889ef080c27b4f0f808a4df2785c04327253c1e0309300854706a41514229834e08a240fc1a7103d10e61d0843891070e8444148878742221a742c3591d0939be2c88e6e9caf0db472b4c4786ba311a3b4c59d0ed1105e03884169e0b01149c44ef580d24502778c58128713bb62b393d09dd3100495a4ee580a240da770c1f724513b3637886231d93097c33786ca9c8b167c72244158c26105275dc3a722a53ac62c087d69d5710a497d4ea780fa458a751c373229221742c88e6f02fa1d4c096850e8dcb0e1437281cf22ed3a1e2af85aa9d0b15b4a1e4e81a5aa092a73ec5bd093939e608d81729ceb0a9408e92709cdf0dcc3f14e6b86ba15bc42b914d02ca4ee48ab4e678396498a72bc58d273539461e4857f2839393e2c8914910ba05f416c87e291eb15b447a4e45870603940c64e418b1216a271cc5871c57158c2d44e278db61fec0664e239ca2393c2ac4e1f828e4c5a008c0990076004270dc58b0f6e16ac8f888fb0d7e452492680cf02fd381e2d48e03a3de1f8a6ffc37d25ad37de2d083870fdd37ce3a187d49bdf1b64066409f84da09c404f93b49acf0c84667d3ab0591311e2b781668ed31b8c3b487ea988b059c60ec85f12ba1f324aac6b1025524c636f85f0924f168c0cf4925906a05fa47ac0af02cd23ae1c286db0fd9232639c85f0910b1da496346f9858e045491f4557870e4a2a235c43b08be156222cc45908d615622a9c0390bf22552193c329064e23222a6c0370bf62552211c4b90576044a0fec05b03f9105e20b9442883b465c8e390c4882b01449ac4411a4ba165c20e860d08224bec2bb84a32605103e306840f213601f445f916107bb15dc21d936c83f707ec99b43b7a6224a8c8a2429b8536083c0fa904885373f140fb8fc882f30aec0db4161897a0aec667415585aa071a02bc07302a900ce1db893100ae058470a8def02f200cc1a1815b067211a414d826b04e20f7470d84151c1e0e9c8a988f5006201347058e5b1bee37fc06584b7046e4df220ac05702c20f7470d8033126238546f783f90c3a108c027892487bb00cc1db834306720a6c13886fd0cea015c0b08def08d224c470a81790c124e8c23c92f10d6637fc7058e0f046e01141f9937d096a4d0214dc885076e24c402b81611bde00cc14d83dd0c66105437c8422882b18cc0f182131bde37cc2ab854d1c46097c718848b1c0e4e8c7058e150a8a0cfc2a983a722a601343c98df709ae0b1c71384b725790f7614d805702c20edc4988e151bde05e40198e1b07ba388c3798619082a383c1d3915311ea01347058df707fe481220ac5570a9a4f921eec05702c2386c14d88851bde00cc23483b71be624c470a81790a9a0ce433a84790c721bf43758e0f03c646e403183f90c3a0f74461891b126e389c30786b30fa2088c17587ee8537221402b8161076e37cc4988e1502f200cc70180610536383c20a8e1b07f246f220ac05702c200cc4988e15110a0edc6f98e0300c20a6c7078def02f24e8c70583f323790a6e7018def08d223d423c8e0b1c4623ac70d8415053523ae2fc83ff11d50a6e30486310e0e249c14d8f650d6522164428dee876f24c402b81611c2a37bc0bc803302b611a4211847b26ee032c018804d1c1e382c11b8df71bfe0fcc87041619bde0edc0b049478c0e01144a3487580d221d2492c9251c15251e89a82bb252124962fc803308d205e40ad80cb046e37fc41b91c7122e192a41bc0450c0e484a134c6a9018d015e02b82688fd311a4359442b804648ea210c4211c711066623928710e5015e0198057083218cc0ad833902ba1c1c0cc8197092616f471b82130731106620c803300ae249400987e901da39ba20cc41900261924027805702f200cc0dd805b08563d1c49287e91e2e251c41b88ab252e07143158f70928f00c404249258e0e004c32486750c5a3d5437486f8885706ec0198057010210aa43ac62b23ed10ae00986490e0e11a4215894718891fa61a1833904da511a20cc057010200cc20c81bb124d1be600c801b0c12151433a86f90be21bac3f488398d66030435a441980ae18c40098649009a013c01983430672151419f8553124a3074383841508f646fc71b919d04260b1c20c84d7107221d477093051e3d20e60098649009a20e243ac87501da39f2623c607253d307602b80810066249e318801302be15342a9815d0e0e10548ec8e3704321e3c18d87a50296)) (q (ReplayFast.packedGroup 6 0x501c3539286a65f1d3435687d4a51b203c353870ca50f09fc14b8d7ca4c702dc05251db86ba23d28d4c20b041e07d48674d038d7e4fca456c35d22b50a76a58829d07260a741bc8337066a22b2636c4a90eca1ce49464c5ba7aa4a1c2f849658c661eba464c3730b2250f49f9429da9620c7c14e4767a02e080c7ee46f982ba08ac0f29229004653444b2867504990a763b381ab0df208ac14e88c9049607340cc89c724e1232614e86f90ece06ac0cc815b29c61be414e81990ece4ba41158c5b02b623240f2922900461b844b24c5ba72627de0b5824a92cb498c91748c9873220540d5822b0bc21b9c31e94a9249a4c4c153811526e20b2c2a8854b0f2a040c285814e8fc331dc66e8d030eb64cba14ec6f90ece53240e5818f18620e649f68c5b13ee08ac125824d039e07340d581bb102a1ffc636836d01ca46a435f86751192391407c804d024604b40a894310e9214a405d82c90d660a7433091db0ea61f844b282e6a9931be43b3815d035608aca648271299a538e4e3945aa99b18e40f280791c89532607286f8a95317742e994a88ecf53243b383130df245dc37494cc8ecf1be4a648766a9a3004c00e824d04961abc063476787321ffc3b394cda99a30ca4afc37312bd53365f594d116f91d9e15282f90ece5332a70c4890a2153461b5895ea99b0a9417b54c98df252b611594aca90b14fc0b946f9a90a1be45fd548d9fce07ac7ee46f98df20c74a664c4586ba15bc622548192a2217472b46f9a90a1be45fd4a17a5f64d5a37ccc3107325234a6494e10df20a940e882c9058e1c840cc815b296a05ac08e816d022a092c1298345247e1a043bf8a87142e459c58782fb01aa16142b3812d02f621843e346f987321be411194d30df2088ca6881988df306ac0379481237217840cc927104960cf437c54e198624fb40c78b60a9bf1acc92554dd9c12083470e54db8a7a150424554c9978a53241cc54d98876122aa6bc555091553561038f1ea91b0e64a66821b29aa52340cc53ed86ba4fb416482c70e4204148ab85ad22b54fb62b7835d067a4eac125868127d95356a6894d38f260b22a68c33d049605ac3c982cea91b533410c821b0732063ca40866b0cae19843c9808d0592359c951801d00460084154824b291a031a3b3c2a5279e1dc43b987670efe0b2c93081990856056c9e854cf8c5e1fcaa66cbc5299709fc5cb54c9850a09fc40a8d06a90301240239480a8eb51d47f354c78692155405254c58c7a01d40f15457a8ae40baa61d49716f9530600a80e6991332245e28369298132266448d56a98330bc5be9497186552fe2568558a97b12e400849318b3a1da449887f0a977163c1b98e57026650f2644cdb1191236cca5cc36f292d52de86a8fe7040a4282a5ac119058d49c605e9270a96701b40a854b1a90a2feaa57c047049552b6072826aa95701cc05154a9849a20e4125495f845609ac8bb80cf0d7e257c73454a780da4d24a52c01702a1528e0ec826ca94301bc0f252638f7a498a938c16b016e49c416348ad858e22b4125549f8446086ca4ec06f24a1526e072924c8b8301142e05499a5d60b3aa4bc6c523ce257e4af93f2a90b0e2ca4254958eda37daa49d4311c895216a4292cca92312d4875548f8b1a3aeaa46c69f0be1522e93c9348a91308ac8d854878d463d32a42d47d0456067c8d8c3832361520e05e824aa903092ca3fc33d058d51f61408bc4a13715ec84d547b80d64d5a991d323278646740ef93f528f301e4992547783c246740ef80790a2151d67ee81f1202d51ce1c394718ff64e22a2dc2a5279e457c3de945aa477041491d546f97d60c245cb546d81063022a35d2350e61252e2d08387129551a615380f9058d519e24a8092a8cb0d443e554638e8651864038eb0a8bf08ac353824ca3631b748d8545d8d4e201c6f9433186621f82a2dc2a522be0df43df8f6ca8b318d43be48c9a7262324167545781d23fd2a28c6a904a5513e1199286a5e3459c092494b92964bc4870544b8fa20b3a9c4c6d927115126352812aa88f3f144b45445875e113aa1ec95f02f94c9e737932702f950e629f854f08dd50760d7927091d708ac1c286db11d648a431e9176a80b1b6c0664cfb9a0e3e2467d53b986ce4ee28e1d3f3238639a29f6c0a7188946ae37491aaa7cb0cd416353d18f7e08bc1a453cf8e8e0b228f3c59123cd4ee64a8895d276b393c7e253b18ea65012047c06b011d4e6e3b692c6a60b4c146be525b8186496a9c9c747059d4e262ce87f08d7b1fec35e52fb81c24bea9c2c66704354df62b787cc86630cc413082e2a6ef0dbc0bf531381c64c4a9b8c15f054e45729b4c56f06ba4d040b2529f81be4a7a9aec11928354d6606a836f1f5d4d062d69156a66f01e40f148b391661a5298dc115023200ba98bc33d04954c1606a8c9aa60304740d052fb81b600ba4a5d24f129601d42ab4f418a5a3d02978d13d129601e40c652d7814e311a966c299185d4b1e2ce87eea57b0cf41a19224a56b309c0998b7ca5470cf4164529f81b200ba94dc3a928b14a462308432a51b0aa438f4b2d965a2cc42f8528b8dd2067c8d5c38523554a1e220867ea4e30a9c0175263a2ba45cc15485f0983b0d6c2b78c1d1f01496e2bf8172a48b215c7c0523b8e420b32916c1cd01be09ba914c26d240a09c2912d17326ba) (q (ReplayFast.packedGroup 6 0x55beaa085ad1dd955b62cd88ba92d30d744b189691f8b54d47e2556b8356086aab4c48126ad227e44f81a0aacb202caa7c319073150262bc9408913f227c5cb54eb901651028c2c10f2309355e0608252898f05743dc859f0afa10ec2ac916722da1ac425384c71aae461a731c8152881355e06080bb29e6285a61fc5d30dd522ee2949294913f553c40a93a69117254442a835522b60acc8ab48458662254239dc2df1cdd02b60568bae88b3116426a432b8afa2112056c0ad034108f611e889e815b22ec056880f29d502b656980ad2ac630fa056c19911762b4c0ed94eb2892032cab4951d28920ddc3dc815d22e60d64ab3885911162e5c056832b0606167c72291b101ca1b74a86833d2536073c109870d2856125473187210e76355c15e4e638fae14fc2a0871f2612122a056c0ad1cc60d64a24956710aa055c8d8822511320a7cab25569aac63342ab3c8f518295596ab08beaaac70ddca2048458d561cfc3e9412b8afa04ac3eb869b0d562112ab0c375062e0e62aafc6310be1555e3a087d29aff1fd4a4a4d57821e307a3a6c74d1aae0db46bf53fb86fa072c18b955710ce259c73793f30ea61afc9fd5557862e0dcc2c88e6902fa033c09695571bfd55761c0876d2ab71ffc3f755598e4245629cdc3812735555e19e8e66aaab0e043b687ff258d22ee45d8198aaa71feca4a553586ba54d245dc8bb0341554625384a5055d22ee45d8c30aa9f0c8c1bc8398917722ec5cb554d8ffe4682172c36d0eb60b9472b48bb86460de445d83989007200ca0248bb902a22ea177c2ef04d5552e8d88da2a4871cdc921554990064682aa3c22b22ea258c43191c2aa8b182c3a855438576455a3a2c7450f6155061aa8569021e0592a9fc8a52a7b0d841c8517586ba15bc42b914d22e9470e1b991c2aa77476c2d68f889f330dac7cc553986ba15bc42a895122eb311c8ba87ccaa6f08aca78c38329e154d642b914d22b60ae48ab553383b62f628c2d185057954c600b801f011554be3a285f0aa5b009c00c80c6aa57080c1008fee8e670eac1d284d48e5f013416345c38e66170c39754a5aa36529406455298bf606daa93c48b2a4b0f8c24e55238cee122aa90cc2f2a3f0a445d7551d86ee0e62a8dc01d00260322727c36d1c9e2152a8cc59106e605f2734c3731cd1545e2bb846f0a9e1372a8ac5a101ca391437491ed2a2753642469308aa2308c405c9288aa1f03240b9546fa8de2fea45dcc2f175e23cc5b041db83b622eca83550d81ca5432a7fc6bf019e09ba45dd4ff1175543636e826ea9ff0c74a7f45278a4e128ca85c3bd234d4f660a193d8aa13183c35a48bb9176076ca83cbaf051a2feaa23d4470fc9541611893f0aa0706b40d5826c96634c4c598550188824db2a7fc1db175e53f61448b96a9f7073c2f854f9839e09ba7b6c2a50e8e1ce47b6522b8f7e48aaa7bc6e10dce17c2a7ac4a30a4e15dc1de84d49a07217468187b706d605648a4885d1cd20b6c0678899044a09c2a79c143027a00baa78c0e51c8a539c03c826a966309bca1681d7005d22ee59894eb117553be2bb915885b70db42c88e6f05b605f2598cb3129db0ddc40a8398a9d70a4461751f18f7a47c2a74c04d059d32b6a748cad0522341aa74c289052e3522a73c27104d618e40f2543f8e8650fa978c58102b6501c9788675019953963a187f51d61538e0c78bfaa6bb15fc9ae54d18946137426c852725a9533e2558558a99b165ca6c54c98cd6023257bcaf715f600baa56c15b22ce15fc57d548d8e92495a9c4c7490af64e22a3dc9510f994c9e2c8837322922174993546d8ea614529ebc07b02a14ef619991e6a75706ec10c5389823a4562199c86706654d7e10d822300de46e20e0c39906f206620dfc1c1037e4f5a9a0c07302950cc61b4885d111a0cc444c51598a52453a8a5c06b011536ce2cd818c993b45648ab4b3183b62b4e5e2827b175d22ee0ed8bae8e9b0da41b88db28e7b0dec9c44659a6823e02329c36f06e2327214ec37b10064e220edd14b06424ef4115824b27564d7c9d5815b0ca60a749de8f4d0fa2076c45d928683b70a748a593bd1e9a1ac434e86a70456092c3dc93ab02b61d3439e86530cb2067c1c1917303b60a64598465995ae2b4c2f881cf0436196424e54298b42459a9f6c62d299d4ef6a3e93bca757194c0d05049a2d20e42674d04919d20a5c6df514b853a4ef48a5945f209145ae219849c830f061c0a1813d22d549c6035806f04d5076e3dc93ab0d3a08aca419371253e49c4a1481db04d54eae12993ab1ea94bc63dc8df7019a168431a92f0a77b194c5fd514b8ca6357e8a58ce904fe357a329c29d0ca60c749f6837704560e649de824b049a0aa435686b10fa20b3c92392c904e209ac0148e5ca7db0a74329831d26164e9e617932f850a2f12985c80f0d4e1be69d383988ca70a749f68653072e0ddc71d928703320ddc189949b295a18e437c46538ca62e5a943c7b90b023ac4a0382c505824c2c0b9524ba69251ec0454653a50e4fb4189829d101e1a9ca24932f280e1f54126873d035a08bc129924b008e006c00985f10daa077c407928d0ca651b4a4653ed853a4fb4a58c37710160e629f6d3ed172d50f626f8049003e048a9f6c29d27da0de4a1e54a98c721baa9f6c29d27da50f61cc880f250d4fb614e8199072a) (ReplayFast.packedGroup 6 0x157460855e7804a005c06455e58e921372af1c3711e5157862c087daabbf0d9c79455cd80ea5732aeec33d054a48a2a6ed4dd0416083c79555d58b1216aa88fc34f02cd4426aea910907ee447aaedc1ad04995766aea8ff92baf0fd480055d587fa100c87e55d38ac2157458b55d1a9d2494aac9d31b283a564aae7c681006557369fa9361244d572e1b98426ab93182c16455c780a20b3aae2cbf70a322fe2ae1cc230a3230aaae0c5610aba308a630c5630abe157463051a981ca0662703c5891c0d3f7e8d495c103ee08347ef55c1a3523f8c0f98feea97f0a9c1a082a9297d56fea0e82c8ab7b0dcc1b58bf0ab770d641ae8bb2a82b0f3400c85f082f7162ca0a817a98cb15842b1855f18c956e600a801301cd56de5148279144931a62b085630aba31a2adac1ab043156ce42b8e84879318441e451638c22458aad8c303072134ee2248d3aa35f46bc0be55af8b1650540be55ad85aa474a9a8c7bb054a4d42ad5c5870b5156a60c181029ed3013c0288f68ab4f168c0d055a58ac25192ad1c4a326da11c4286559fab1a567aad0c8d70b55567eacf827f04f63292acfcd11051232e2acec58b06ca2492acdc1f71de956661b78426ab2f283c50393e3143d4ede1b493b69bb315842af855d1bb1565624a808cab2705cc017853f020556462a7848aab1f235c299558d850254be1468b9e89df161c2775153803a454a95bd541256e3e6239bc7372a5d555e2bc9556ab171da409554c382ba530c0c6554b8c1e1ada9bec35d10ae4534623937d014e552a9d3c0a708dd02b605691a1274d4ad695a8bea883300e420c486d810a21b4909558982d65032684d5671a1217c2a60c06b29820232ac3c31b03964ca46ff558580f246e2ac1c6570f5d530e178834880af39e402b53419cf24d02a2bc38702b61eec8b992f099d30e1ca4a827302a10bc61788ce8a78b515c8264e79804a007c0734719a2ce1c642ac4d09885600a40734cfb8d5a1cfc3ea4ce981fe1c6e38d82ae995b15e426a4c778c1e1d42172c13305c9060614f83070b220dc43ad8133276e4f140c042598caa10ca056cc332a6609640568ce88fc315ec05e8e78815b32b463b8259185e02b40c78eb10b02056c3dc81db298608ac1bb834919360e64849879d0f0a007c07f810129ce033c2438511052e1f8263bcc2f195a0964ac194c306ee063c14b822b1a1231dc1ab813712a255dc67d54c3ab06063c6178bc506e2530aac1cc2f015b0a5c05651e786e2479aac0c59b252932b612c8cacaaff137c024801f024d05363b9814caa9f0dd4aa7557d853e461212cc1e904b155ee0678d7caaf3165c75155778186092a38bc2ab0e2d09669668258aa4f051c72254e3a4361d4203fc14507d201fa997c3510f994c161a28558a4371d94254850a9ccf1c843d34da38eca1dbc9ea4d8b8af64db2170c25705c1194e31d921a84b3194c5fd82590159227e113835310451d363548fa684b35584ab183230cce0964a248581280e1a9c44f81730446086ca4f804900de1d3244fc6672a36088ca4f80470e9b1ebc216808c84b330ccab095630cce0c8c44f87a90ea61edc0c7874d03b62df42c88e6710c6219c4b387e704b22f62644c42d25d509665f59305053e056441182591789227e64483230cce5584ab18da3113d1f3e1ab87ce913f076cab095630646199c7318337113e362c3a8530586ae30c26c5c24b0446086ca4f80bd00de362c3d74c8986465584ab186671912527c3d44c89aac2558c1918667113e322424886bb0bba4d7a733c74d23ce2f12644c6672ac2558c19181db113e32242bd8da30ea136c628a853099135584ab183230cce227c386956b1cc60cec0ad8c891b47177c9af4c899ea211f48b3489f8ba64d7a329cc8929c6194c0cf47178636399a329c0ad280e3ac43dc81db0ca61a74ab093a70c1e056c1bb822b22e6227c1a487170be2073ca7b91768ca7558c64d86529afb165ca93465398664cbc3294d49802a0094093465383b6368c6d8829f0ca5326e1ba95648ca71edc0ed8d491afa4c146d18c9b06a6089c3298e6902b20ccaabac43b09f1538ea7180ac991302b4a718c89033d548610a87ae991302b4a908c3103b632241bb8c2f17b230cc1ab822b16fa04dc4a8824b1f12030c60a4c89aac23222a61cc3329862f12453c29f06c254f445382e2aa871cd43eb489f913e0d228add54322b546161aa91852a81559e013802101cd5546aa8834891771dac45d40ad83422e5ca2080acaa971a04129538d86d24e32a9dc35d2a7551061bd87ff28811c7638e84ab055d02b60568c32aa8f0c14a9e553986ee551a056c0ad172d532633386a7100e1c32a49c1cb06fa257aa23c1cb06fa45daa19c367288d470e3c487950e3d36861c180e52865366ea648218815b02b40d04d8b8a5e023244fc5eb005a0aba09dc025002e031a056c0ad033104de8a4885d238502b65b080ad026e04ec1bb94ea827708ac0ed813b113e36946cd835d23b6217c4ae8f892a95227e09d889f06aa559a553c52d093904ee11581db2aea3694a9c885d049602ec0608aa7155604ec6c58e5729263682abac22b113e55d4053824aaaeb311c618489f9e9a217c4ae83550d024df4618413b845603946ff4137913e0662004c13b001204daab9c4810e1955668ad9157020a5562ab8c3571f11))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1c88c90e307e601bc0f2912d0ee6497207ac2951b7e18343c7878d0f0e43c487584011fea36fc3c3878d0f021e3c30490f10c1a43ac1f9839d0f6a317c330865f0be636ec87790ad21ea43ec23d930924ba105c0d180450d161a0c34687c50f86413484384790ee640bc1dd805f013243dc97488af103a4354420888701ee03d413180d7103e05da14acdc5052a1be45ff4d33a1da439c2008fea837301140dc47d3a16a432c25a90c0852b36fc62f86f90c1a18243c787810f1a1e1c6f9955719f60cac3e98573052a0a2c68e8d351a6e34cc28f83af221e43a415b90b09b8b0a5462f4dbf8cbe182433086f918be2fcc141828f052a32ec7a68ca69b773fcc8784dafa24e4c24974909105aa437a62fc6610cb62e6432d86f918be2ff41848bed0f021e3c976964498bf59143c3878d0f1e197c32d860d0cc21be487890eb18be36bc6dd8dbd023e49fa6ddd0eb075e36fc6dd4c5f8f0e1e043c7860d0f1a197c32d86f921e236e462f8dc51fe7524487d4dafac8a1e043c782cf0f0e197c32d860d0cc21e348788c5f1732308428d8c290ee6428c7f9804924fe43aa62fc78d0c1a591408f87810f1e0b3c08e87870c12197c32d86610faa4334878862f21d60d44167810524fe317c6d7953d22d222b26d7d6471b5e1dcc6e5527f87e61004877927f1fe9591eb238c370eda2fb2b23c4e10bae1f74976877cac8b196c5ed865f0cb6591460555a18b1256849e956458cb61be45fe96470f0e1e043c7830b21f61e1c3c6878f0cbe18343309647061643c487583f308025912b24c60d218242d4b1a840124ba3f72b23c6610cb62e626dfd0f10a3e123c6df56459fea42b487782bb00e24be483850cd8cb630d2851d64508024ba485181ef21993fce7f484b51fe533fe86d83f321ad32a67f483f31fd51be632d87870f021e3c3048ca919fe1be2b20c58b0b5647bc73746f98df21f54b20828b176559063ea8c34ac7307fc8604cff8f0e1e343c0878f0cbe18343308ca919fe024c6839637096a407c865820521f533fe67f8ca90c1a196c32f878f0f021e343c396392c8158deb1b8ffeac83341cb208c20ac8b10041fd90e7040a42bab21d6431fba07b47fa5643a96e3ffc75383f32011590626d81050ea659046058c290a3a02b40ca819316c62dfc2b7835d02ca21548a4885d1f322fb43b68e6f186d590625184d50ae215dc24e563f8a9e150426a56398cc2197c04953a9984230bc28f8c0a99ff1e1c3c78609195233fc9d45613808a07b4b1f90e510e612d445b83ba99ff1e1c3c796130f0217cc32f86090c1a1984654963919fd58fe0dc81ed056e4392b1ed63521b607b48774e038b12380ab1dc57709a958e622280930df258e434680831ffe3f747fa901f12a7011425a82b712a558e63468ba6ac6f42d410290eaac2718243c787872c261a3434586f91751254e4a983baac2732a4304878f0f0e4ea2871d0f5218e07b487153a9a1ea07fc863537b9d4e1dcc9744cff99521e3c3c6878719fd341e87890c1040a405267fd0c103fe43c2654c6610c1a182432d878f0f021e1cb1c963d091e1e1c3c687810f1e197c32d86090c1a1984b1c963d0be633fc68380ad2c260e2cb1d868d015a1be46545235866e0e62654cca7195214742bb93a91955341e2229113227658fc889872921e243041c5804526f606da67fc7870f1a1e043c7865f0cb6182430686612c7258f41c585f319ea341cb1b91132c8233fc1d890c1227643c43949234ac8333d4683963722261114257963fa18244ec8788045270e46268c483baac6f147c28e8cff2c6e3412b1ecb9917221a2c1c5963ba28643d48639119056e011491ad37b270d170e91a85c2ac7319843c086090f0e1f545cd56378aee4ea2b1ad0bd07e642d2b19c8110fad58c62ba8172a29f15c4292914eac5f15bc2d2918f22ad4c36a1d86b30f7e4c32b16c58906a20d9c2d588fb11fa241c42e914d10664f4c3e583910ea61c8418187acac57202c8cc56298e861f6aac5c7f52b15589e4079448ac4b202ca0456238d364a723a5c6ab0e961f6ab10c52b0331587e1aa8164ac3b0ddc138924d04661aeaa82c3711c0d1536104854c9f0b1d247c24d0f806e343a0bcc04102f1513e06e95048dc31b84a27487780d221da70dc3731c3505de0ac8176813f540c04f54138b22504a9b9c12d26e5472632b91c88a271584289561ba6365074166561997e6147c5fb5049869e4122b0bcfdf12fd4f062c493c10b51580e27e96029ab30d9c1b183611ab158565c996138a3e2e3ab08d155058d583e1ad87caac1b15842b189fe98f716242c58c7aac174ee49f156098a3a147c5855049a092059ab03c5890b16161c64c559981aa566290cc58b243116b62d693e29063215c7358c47067a20c29bbc0d526ed58162cb850cab23151cac8560380f60fbaa7dd44f29f546be8d785aaac0318fc2f8502191fa16aa7e3c3731e513f067e08fc701de40828b1c46d22c557fe8dd850aabfb24a49ad55fb9fd20fd47f54d0199f2147c68055f98e8e18527b4cf690795316e2f8822f18b557de88495d79ff2575c8054fc181d603b47e055f58a9e150426c55a1ab42259a701ce030b554f069e088faabe716a48c984f0abe30cd416455efa786078c1bf814326ad57b68ce8e1f1d4d4b6e96d848aabd7162461c55e98abe) (ReplayFast.packedGroup 6 0x1e343c380130032571c028847907de1d943b9850108e2156423591eb229e15ec2bc81e31fce439486f9085209641b48508059057203cc0d189952979078e317925103ce53ecb0e819a82e3000c23d93a30f0e39947309023082203b47e1405788ee4c2407b878f0f0218bc3c68787117e0f34210845f08ae13248ac91d9004211e40b84003a746023c0f483f1007e03dc3c0878d0f0e078c02b804b1a26000c81d9033205640e481682b70c0a090c0d9886b115624349089028800703dc1f880570096023c3c3878d0f0200fc0f1800301d64c74825400381ee0fc402b804b117e12bc75584451a26023c0f4803f0f1a1e1c0f9803d052a430486382450006484484041f381ee0fc402b804b117e12bc75584451a26023c3c3878d0f0200fc0f181e903e60a8489d91312286091c001921121290a8615b938710e2225c43588ab054248442a342a186220a0477a41f387e2012c3c380eb263a411209cd055090244e205ac5c90e61015e3c3878d0f0203dc01f808f03c61e3c10c400d8306015a004d2072565000e03484e5121a0b5443c887b107e214444b88e5001204e418785210006003407580b50ac656720f1d3a303d20fc410a877703c607cc02888bf079a10842578445109e0adc3028fc3203606d4120803d10de21c48e98923127a0b4407587311f96173489e86950de240720f9c719084607cc7e78fc3007605e48e98871054246ca0f9c03703e64e1a211c81d20290a861b08871127a2134435860503761d4c0f98e2f1c663f3c7e1838f0972108c1208731001a03cc15085cd1fa20b9c927888f04aa207c41141f390e620ec68787f083c744ec80f83fb2261023e1f880f70f0218bc3c6866d011e006c009801903e601443e981e303ca3d94383870104664a7433f95f523d51f4e3c3878d007e023c0f9805100961e043c782cf009e03dc31783f10cda10bc38382530fa61ddc427901f20360adc1218ca2909f1fc41fd881d81de40d23f8c0ef20651f4e07b862f0cda1c0423d826f170a09ec5c347779fba43041fd90bc885f52dc0fc81ed1fb907ce21781f28e330ad415b90788a8f44c486d95ad211d07ce07b862f07e219b4383878d0f0e141c0f9408f81ee18bc1f8866d0e0e03dc31783f10f0e1e34217808f0a8e07ce0f986f908f6170e07685c28df3441c20091268b874154200905083e703dc317866d0e021bb401f87872012406c80e930908f619bc7e88fcb00be07cc9bd8fe683e7097c0f98625038a24cc9ad454787e219b428384910799141e283901507ee444a283c3f307f63ffa217c3f1012510a6b1a90c0852b3bfc77e84112179023e1f8808e82e315dc98391590a8e15442528719253a0cf419b82f70fe21df2047c0f7079a18bc248866c807f03dc3c7878d0f0e43c401f817107e210a414a842f1fea4e8c817808f01d6413214ac29521e110a60b8803f0f1e1e1c3c690f101ee10a214ac04f00963fd41fd829521dd10a62148ff5085f0fec87788b1052910a60f48f3b1e7a104410a90ef215a4354034862b1a264e8c87a902f036a21ac4558f07252e413424090f682e300fc3c7878702e23fd40258429085e4844843442f8f0e1e3c79e803f1e7605c47fa841121de1e3487884290096024c27281e9042a43543158417118a21fc783931d20990a56040847b278905c601f878f0f0e03bc9d1902e807f1e3c3c0878721f61e3487890eb1fe605c401f8ff51dd222bc45a88b9242a239441e80ed209a11ec877805d0a0e421c21782948a0f1394291442f80ea46ec17a818303d246d498a9070882f18ac91b4295a472435201fc1710f1e1e043c390fb21d6180c07b862f085e0a5433687070e0243d487b803f082e40ba01fc449007e213c4974417808e105c04790ef209a4b2c3bb8ecc852b05c43c387810f1e1e348788ff321d607a433390ad1e1e08dc121824121ea40bc23485d51d62032a0b8c78f0f021e1c87d90eb0c061e348788ff31e763cf41f8840107e63fd4877847b26124974826908708f21404283805f08e243dc2ac829503d2085485690d5008a4a5c43c9197238e0eec96e883702f21114817823720e205c4065429588f6413420b80eb205d072612181b282ef1cc42e4914481ef197c330809301eb18343c6878701ee444c3c3878d01ee40543c3878d0f1e197c6df80f721e203d4330878100720fdc860913b23a60b446d740f781ea36fc62f86610c1a182432f85f30f1e1e043c380f702ee072480f8fdd1fea011425a82b70b864e1a0e4c7870f021e3c2f9865f0c1a198462f8dbf01ea182407b8fff02ef0fec20090b5223a43ac01b82b7036e474c435887105a222ac49e872d0b92441c98492e921ae451484540f781ee406c200911881ef03dc1fd840121d6441c88e90b5261200dc84591d305a20b5497490d681ef1a343458fdd203e3ffc25a8837008a462207acdbf0cc2183432f878f0c5e1e343c380f501ee58dc683840107e6590c7ee877303da52dc804807d03c903de3c3878d01ee58e407a40f781ea18343c380f703fe42d207bc29518be03dc346868b01ea36fc330860d0cbe17cc3c787810c5e1e343c383f302ee1dcca50963d2c264284984841708f611e43e9902b208a420403290c9007e0b541318625077645bc0e4417787e617cc92e964912a644c207bcdbf0cc21834304878f0c5e)) (q (ReplayFast.packedGroup 6 0x180633788b28b6b41b441885b90c020e9c2da85b10b7a3e4c1f98f7a8b6b18041d385bd20f20fcc7bf45b187520eac2da85b10ab120c641889c68b5b16b47424ca9874e0e9465495fb1fda1e7c7f7483190623d7c00d81630052031c83683f1093a423c845906d0ade0e9c42b885f11fa25742998e5307fe0fcc82c844920621c2c819508f8ade423c47e85ab0a724164829d05323b541662d5858520b141ce011801b01193d7e4dc857720e63d7c28b909191fa14ca81fc1a70352208a418d06d207e147c29988fd2ade4d148a68e530d02215c4cb831f1f0220c44c343b786de0eda847c8572117476c4d850858dba167c072929aa07f55bc81f50818ade4ccc7294f938b7a3e4a83cc5bd1f2d41ce1d283ab234e40bc8284dfb874e0eac6fd506da0da26c424689aaa0db26ac24a953b139d28561d383ab142a37ec5115059874e0eac29985ab0a2e161c2c48af51bf62c1a82ac5390b55414e057936ea0a315dc39948419082035a300c5bd0b6a1802826c367072141167c489b0a07f076c555503b937e14644dc502f8e4204149b44f5f874a0eac42b914d115a455c082872109b918061d28f5f1ec616c48b340578c02015a815c6750cf209c2814c5d30bba1ada787c16b2592032c0128237024612bc78741c385ae09740e1501f80de4be2624c059006e3122519d5b5146540768b1841502e53fce1ad868d0ac21f320b4d42302d13f46230860f0e121f4435985d50cf23a0261fc675187e1aca7e7c04507713ed62b996329f67090c0ff92129dfb18ec4884ecd8ede142a755d3111d8139861f2850a806b3dbc27180349c833dcc7da84e31f1507f612e81fc92a748748bf920a91d30d1419d8952904b138c47488249c6707dc1068f029c63464c2d34e2f99ee33bc3948ccc9b8b3cac3a983d30a960cec1a085511d96145417d84ed05b2336a6dfc7b90f760e5c2de881a9b771bd428941f99e221d4c19d83411e560be40fc82d719bd36be5788b130d162c5a51aca43053228d269bc1f9257d341e12e8cba903f207c70883f51c1933fe2a594d68d2b19bc377869498bf38947028345067609b40fb8c0384ba32da4a9d1bf12c120fe3de87bb0c7620fa426c059109924ce23c8fb2925f30346018693174d24363df87bd074e580245cc7bd0f7618f417a877c916311e47ab489389023e7a447c7a31f05221e3df87bd074e557a436c3a70ca5213e48e92be909b100c947483f89f61df240fc3fd08063d0a40ec5f50dde191a3f8cf8307fa38623e9cf6307ee38d23bbc2d705be3b0238cc7191c323d9c1fb8f488e331c6470683fb1e851c661f984011c211c3e79383f91e451bfe23c8f8a8df31be41fa83f91e911be67b383ff1e851b366898fac8cff1584b1646258a5a142a2e6c61d0c3e3c222e3cd131edd170e6898f568a8f344c7c345219e1a3b8473f45079ed63d3c1fb8e1c8a03236442f8e8488ef205418f951c88e31a2c289446b8bf20fd493344298c5a18e410e4423896a180c39844218c3e192a208c62d0dfe19b2177c33d05dd103e72087d92a790eee3628f28876f0354187431186b61a34289430f8b16158449242a18b16144a14ac57327b907ce42b914d11ae079e8a3915683c70decaad41778876473a047c42d2885015e121820110d900260f683b6800700fc3c0878d0f0e0fc404781e90cce000c0048057042a435c87290df2142180c25a8cff008a4e1c92e887110e6138447288b70a420eec2d184450939015e3c3878d0006015c09cc5070df2402202bc08f0f1e56d43c38781007e0fc4333800300121e34283805703d203dc31783a708f611dc2e190151fce38d480f8e311d4e01f47ee84b508e213843b287730a02494402293870be21564370887108ca239429080f38b46127202bcfff220e11ec076905080131e1c3c687810f1e00fc047800301e6015c1f8800920a2096c09c80ed1ffd04e688e90b5056e07a409c8177220e4c2484584792412189488d41778c564824908908a801344740f483f108f6441c2838429056e04e4908800905aa422a09cd11d0092136c167924920e5015e3c3878d0f0200fc0478667000603cc0f483f10c5e0fcc02b93091efe3dec8988603096a10a402282b7270e21ac4388873115624a449e88b70e620eec2e685c90e1e11147839053093a120423f8475225e097436681c30fba0b443be85050b6a156202bc0570f0e1e343c0803f011e000c07983f3080206ec8989095203e11ec16a925d027241620b8c299061d015e3c3878d0f0200fc047800301e60fcc0f484b502e210a484782b700ad05c63c3878d0f0200fc047800301e612d4301840103d205c402282b7270e015c4358871115624f423d8731207e172478341718f0e00fc0dd90811fba0b5423d925d208a04e623c877304b609bc5dc40f387e2444c89d81e9218201149c3886b115603cc98491270c5601a47839297027103cead6909080af0b54186889300ae22ac2e34057912a224c49d88ab02ed000e1d283f101ee18bc3c393a3000611ec0b8805706761ef41a287bf1d1e11e42f894151f6e06ac23082511dfe3c7413a8fb1048e098c5264057800611ec9d1878700ae3a340768e3100e2192202bc3f10006023c3c7841100ae4eac0794057881e015a079c003082205c41f8847708f64c241d2808f007e03dc3c787810c5e) (q (ReplayFast.packedGroup 6 0xe940038169025211243364129874a0e9c0038169089204a225dd58f12b504a609483a5074e001c0b4867109761e4c3c385b10fea07a445984eb074a180c26d82cf1372265c4ea89bf0ace3bb42c3882a8c070e6c3ee86f709d6001c0168023074a4a8c30183f72222443c85886270e2200dc9c3886b12821d743af84ed05a205448444603873613ac1d383a5000e3d1c0168023224a4d440a8860305b2267a2d8c3a5074e001c0b484bb0f0e1e4c33886f703d213ac2d8882f00720fdc89291230e221cac85b439b805a006c1d283ab073520be1d284eb105e42c21cdc39b024d20be27583a5074e001c0b4878722221e4c88787110dee16c401b872ba70e0adc39588710f82225c995881a8e5700dc9c38605056e21c449e872c8c0713ac00383a7074a42341fb908882530e941d3800702d204a430186f789d6001c1d383a521da0fdc874412989d6001c09483f70dee17ac2d885d90bc2179c59684bb0e560a6456b472b874a44442f585d90bc2179c596880b0ffe2ce4395910d0de21b147bd910b150e2c7c35a875b288e2b12395cb390bce17843758f7b09022c7cac3875b15891bde00383a5074e000c0b44129874a0e9c003816900060e941d3800702d213ac0948f93224504a61d384eb224a0e9487e83030bd616c42ec85e10bce2cb439087ab0252202c1ea8ad7161e0ebc57d916d051e29a2094c7210bd617642f085e7165a0e9c59a812920a22c3c3948aab0dee1ad4534868d22411bde18185e1074e008c1648881054a46e456282d721b104a62f385d9074e1acc094912089d70e941d3800702d216c41f885e70bc217641fd840109d619b43388d330272000c3c9910522061bdc7bd8fef07aa4144359812922011bde38881e908020fec1d383a50a3e42bc01b8605270e0adca354671874a0e9c00381690c071e8409c44eb874a0e9c003816908931c2c09c4169a2120fec202840121fd001e00384bb0e1611240b444bb874a0e9c09c44b18b321562224c3a7074a3d7c1f0c3f307f23fea1eac74107610e6e26a857b024105a61d383a52bad001e1d383a5000e05a4aec8f93201505a61d383a5000e382c1f983ff1f26400a094c5e70bc217642f58b2d15f61a2c59a40079c1616c42f385e10bb20e9c2f5800709c204a41f9851d1fde2cb482883b115f61acc59a868b200904a600385e1074e008c1d295d9201604a41cd82d102d2414409c80030f4232a4809875b05ae2c6c7f091ed237105a61cd812907e217642f083a5074e5764805866d000e382c2d88169076204e43c387f520261d6c58d41698bce1764359900d1b5e179c2ec86b3201a40442f085eb074a0eac26d84d5020a156c2bd83d5165a2bf459f89fb0b0e11243e2816887ab0eac1d284d50af6156c26d8105201a0f545818b3513fe1a3c224858714e2359c557835502d10f56806868b0b6a27ca1cdc1290bce17641cd8abf159241441d88abb0d662b2c345900c87370e941d395d92016000c2ec85e107e20e941d395d9201619b418d8fed0252382c8088603000e40041ea90130e220e6c3ee875f128624ec39882b71fa90e6e2ec85e107e20e941d395d9201619b418d87ab2002001c80984eb20221c440948e0b0c060f5441885b10e320f84828896b16262c3c58d839b162e206c2b083750b4a23ec47e885d229a523c7f98a8314c6072ca23822b14b90e6e1cd83a907561f042be872b0ab224e423e89090d82403a1f0c3f10b6212721d8c3a5075632b2094c3f10b6212741d283a7027204a48088e0b097a3f3425d84b1076212bc1f885d90bc20e941d395d9201619b40f48603000e40041ea8e131c2e16c42f3839b0f421e1c65490130e2213ac1f091ff11f6227437b82b11faa068c9c3867110d6220448486eb0ce6403a338c5d90736068c9c3886b10e2242449e86730ce21cb4807900d0f8245ea37bc02d0036049a1f0d013005a006c59c875b158a4bb40934129a022382c25e8fcd075e12bc1d283a70b621c64016801b07c21674a5681db02510f867059011097a0ebc2ec85e107e20e941d395d9201619b400388310e32179c2c3813923fe1fd447e914d07c22bf43598b030e523fcc54d8d6714bd0f867e684af005a006c2ce91670afe048a003ce0b074a0e9c38c900710624044818903316160ebc57a80070b3a459c2be857f164e16d44fa40079c1612c41d785b1163e1574591896d074a0e9caec900b0c0640047098e1707362cac2c4800323fe404c47d89010c4e1c4444e882f000e19cc33886f6800f4b0447788bd1106001c1f05033a00e0e941d395d920160e9c1d58597206540c62ec9007074a0e9caec900b0bce0eac82884d50a7a15e4359900d2066383a803ce0b0b62179c2ec83a7074a0eac1f990071fde414426a85790d66383c8025007874e382c1f983ff2006401c1d283ab2062135429e90338006142a818ce0b1ff312d44dc4fefac122c7c28d8b0e9c170e947fc83a71fee0fe47fd8e0b1f271e4c09c4f7b874e0eac9bc4e0b874a3fe42d88e0b0a3e271a707caf516461a2c5934e0b93720fc42d89051093937ee14c89ce916716746fd45b1874a0e9c38c88b31c1e0fcc1fd8e0b0b613d7e7fb8e1587fe400a707c3a5074e1c6470a8e0f0b6138561d283a70e323d1c2d848b3874a0e9c38c85b110630e9c1d28f471c290dae2c5836b235d) (ReplayFast.packedGroup 6 0x22cc59389e693d70e9c7bf83a507e22a1a4bcc7df091a2a8458b47df8f72179c2ec86b31fc1141e40f85068e670e9c1d48aed282628322c1cf5f0f7228b21d8c979076220bc0d043b192f2001c1d88583091a27ba2c1c3b1000e16d42c1848d15d5160e41789c70ac60ec400387b90afa160c3fc8b2d08fa1204374848d22ce29f450680d51d19160e2be87b9105e271c00386bf08fa12348b38aed02ba1cca1d8c979105e271c35f81810b0633a43ef88b313d616ac47d88fd10ba215c1d88165020a2bf447a8af087630c941aa87e515662c6c3a783b093d720bc4e3858907aa2c6a459c5b50302242458185891e5216ac1928fab11f91f7e2f085e719d21bac1bb8979105e271c0c086bf13f627cc50285891e5222cc192956908e21f7c4ff4583905e271c0bf8979105e271c0c086bf0bce178400d80290dd611f42c188b314462814063858b0b5623ec47e8857284e460c50345838b0617842f386eb06ee25e435f956913ba1f7e1bb882f138e060401680230b1216ac47d885d0fbe1d4c7bd956502a1160e2f085e70dd60ddc23e84af12f220bc4e381810d7e1764016802300361acc2c189090b1216ac47d88fd10ba215c8a687df0ea63dec459815d2ad2459c901815106822c9c18c82c7155e3bb44f548b3905e22cc4e3490992122d224bcc82f138e001c35f8ce908fa2bec58b8a2d15ae063c4bc8fc713b92b5e0ad8ce908fa3fe48b3857b105e271c57d86bf000e179c58b8a2d0bb21acc1d2881b15be26941a88ffb0b6244dc56b9119096e2c6c2c485129ff720bc4e38ce908fa2bec00385e70bc21bac58b815b1ff2459c0b785d90d6645c2589cb130d162bc27fcc82f138e33a423e8afb0d7e001c2f38b17145a176435983451fc2206c7f7cfb115be09342d84adf95be577c5a44fe1945a063c5938fbb0b563f6e2c4858b14453eee47d88fd10ba4534acb93f310622d22593c3450499281e1d383a914ea504c5034b1795f612344d58ae915d62bb41a28589062255dc52d4a91964e4d645484a83962e2a0a674c82f141d2c5e1db8b16941f05fc4e349e192f24fcc4ee48b38302162479485ab064a0dcc47e89e11f56283a399cfc7141917be2bd873282ff00b4011817f0b420e1c2f787ff23f233a4ab445ef934a22cc7dd817f165a156c2d087bb0b4617bcad389ab0af63f6c47e914d13aa0d448224fdb92da161c4df45ef8bde1fd497881a095032a043458a909f9b0d447c448b382fe0e1c13987f514be039c0bf88b30a5a168c3dd85a1135612727ddc0e7139d3e4e2da89729ebf156c0c0815b22cd05fe4bc859d124e0dec3ff827302fe249c3ff91a1131d05fe2c587bb0b4603541b7817f229223ec0cc8e3b13562bec8b38a2d0af6169c1db95c29e8f1ffc0cf4e49a846550270bc7f527352abe4ff9541155d27a64f485b51521382e3fa895481cf1fec2ce80e69bdf235448040e7a7f20e9c01183a90052039a3ecc7d907211b66ad988fc81cf1b642458def01cd2cb60ae8e0a953704745964a55870e09ca4f5ca9b14aa3a144f5429b85362782591c8fb22923e62564c669011928b62b0855f160526ae0ad857f22cd0a6e2da8a1e8303158c2af89f28143137c0508955131e273c13e89868143137ca038eb10b02056c3dc85e70bc217640168023003617ac35b818f135605cc0508e172a9e0abc8dc834906f60e4c724808b03020a6c5168285148506060118e49005a052c1d387990f0214444bf82970c06286c5648b4315162ab40c08b229c93008c2f091b90036366c9af429b804600a4073829b052e180a70bc15b16560e4c9434b2ba7ca0e624d5c4df280e179c2ec86b71d6205aca04802d0036049c162888089bf203c75894070d4e160459581730bc2008c4d5951d07320dd47248f471c2e137c334935e9e8f203c7588581165605cc016801b099e384c0934e49805a006c7248007099e518c0934e4994b609ec53e49ab901e26ac7584e178e0e39224d5c79d000e12544d54e138e86202c7584e0b8f7650a26d7c6a71de11a963528ef09a670ebc8124cad8d4e1f52654c6651c912ce62bc8b35901e4eca596c3a5075615ecaf24b2b803600a4b13880f01921a9ca034b1f86264d92587c74305952c2e84e81f51fb52bf61d283ab0af2135a57dc7b902b616048b34af5a2d2059256bc16d20ed2b1615283130595279e4f989ff13ce12ec9f14abf86ea0bda534c321059d298e8c88532947728ec8b387d702b6297e4b985b513a928ee52f83a51ec60d04016801b147612bc25e8a631d6a049c1648eff074e3dfc1d28f630bc2008c18a87a506423e940f28a691e3d2aae1b38e069477297c51d852f13562a861d38f7f074a2a1e011801b011a1f4a51dceff068217840118a6315420b2418a87a506423e9451d81e514d307c478e4a639dfe00b400d82b10576049c75a4a5f874a3d8c1d584d51ff23e5a52ec3a907563eec7de8558942b23f44fad14d1dd925b681d85a892d716142c4858b0b0e28524a0c7531ef524e618f8398921316d45024881a46a092a418cb0727c629d2417c4930e551d767798f9b1f5213dc72c472b800e26aa37bcaeb0b6a27ba338c7510f61180e50d80d5151516c62d88afd0d2629ba2d8c68b0d1a297a275c20303d64372224c51d137d04a61bb9222800f006c1f88023011a0fc42f085d9074e)))) (q (q (ReplayFast.packedGroup 6 0x32a413f8a7c81cf00a4aa7829b0bc20ddc1159563245100a60148973005220bc4e3844909be589c40780e70046006c4f0808b0d7606042c48fdb149642144bc41818302169c47e88570fbe261a35dc5171952023a2d8c7f923f1137e4c38291139d11260148a5e874f20bc507408f8a2e1caa021c80b1be500d61899226805300a42c084df0bce176401a86b72c5500d60148afb105e010c24685970a621caa014c029006a256c46b882f138e010cae9818f0b5614cc28b896a8053124401440358bce176435d8029102a20bc4e380e70086574c0c795970b1616ac47e88571062271cae9858b0b5623ec1d383a9092a1124a094029905e271c021803502fe00a44d589c7091a023c2cb8531000d00a637b801b005203242d885e70bb21ad401189e7072e0c8c81c808b01de406a4f3c18f06ee0e6441789c702fe16c424e85e70bb21ad44f589e70cd627b4216896b140927ae011801b03d2022c4f590a904163f624f5c1ff04023fc237bc9cf050a263a224c9c72ba616142cb85ab0a6223f4003914d0ded010e508962502b600d42bd9167003600a4064818f213620bc4e38a0d145a16142d588fd229a565c41789c7145a16142d588fd229a215c47d885d2292039c00d85d90bce1aec1d38023092a165c37b808d08922054505883100860dcc737817d010640247ee84ed13d52846b12849102b600d42bd9167105e28364e385851409282e19193e0940b261c4e7831113a927b61cb82228c9f193c0ff820303d6433a4f3ca27148631ec1888a468c070dc475d8a1b0c06109a3aec1590f6e0dcc9de46f794b62b949f18aea89e713cc29946018ac2572a1d5c5892849010e37b8589149500d63dc87bb105e0eac0218007138e00d4047c48d14b62bac0478aec806b1ee41d585e70bb21ad401a8043000e0a6c50685b10eb90eae24a84910086001c3dc8aeb14b600d42f385d90d762834572869314210e967758ee3096a3be201ac7b90bce176430086b5074a010c2a58341074e0eac4f387a10f261e1c33582c90a1612342d88ef31f0e00d44f549e78a960cec2a18a050f360e62300c495074b010c00387b90f76296c5758aed074a1c2c3838eff0bf3090c7d843a5905e271c047c58906222ba2021c54b0a86010c3cf87991409010e4f687b90bce176402184910d69010e4f684450a860e9c1d483a508de282c4f3844505360e940218f571dc63d3c377824314de126452d404385360e9c04780431ee63b9c37786190bf1023e2ff8f9f1dde1bc478282430c01010e011861d0bfe1bd42fc8043272e07a4107808f1c01010e01c80431c02322474a4a0b85360e9c1d28f6f1f523bcc7a98f9b0de6080c31180450c0e0fd49cb49ed9416179c3dc85d90d76283450f8a23147227b4216907293db1ee4a6e822313d928e6505829b0bce1ee42ec86bb14460e5c3864a2386761c2c3d28398943f28443858fb094230e947a983a71ede0a6c7cd83f50eb9283600d80290191282e2f387b90bb21aec1d383a50b623dbc7798f531f621e7c3d187951f363cbc7d682b729a9281e41587cc940b28ec52e482f8b7220ba1cdc20103d6080c7f1429b8736271c24b829a93ff008c3249167068a092a4f6ca39148e1a4c513402d805a006c014858128c636bc4039409024e543a4f5ca3d154a06c453349e186460702459c12702e50e6e14d80e7073627ac57186dd05022a52418cb07106229d45a48e85280e28121cdc39b11660a6c38186fd13c2039c35f8b1f13ba162479485ab064a0dcc1b688fd14162aec42b818f11ea27b24f5c6bf11660a6c38186fd13c23ca41b886dd131d278651694070301136e35f95de87370a6c45980e70d7e0e6c4d889dd0abe577a1cdc29b1166039c35f89eb145a27544d289dd0b120e6c4f0818f1f250e6e4cb8357074a258c4b3914d11ae3bb43e585a513721c8428b839b09b527ce3a98e6693df0db479449eb91660a6c38186fd280e060407386bf0dba2774af1898e92f309fc54a48b389220a6a399cfff0e6640222fcc5f9008a080c9cb47df9d0a26c2399c3f5202d16c62d88b3f14e21a3c58146f7944e28e44818a468b072a0c508447d9522287a1d8c58b0b4d0a6e1d885b9141e0a6a205d62503350a6e1d885b908fa0ec43ef858307e241cc24e840b1356271c28b86bf074e0ea41d5853311f62174484858928261f941af836d05360574ab481770a62051c7c98aca88170ec41d383a50afa459c5298e5b081634fa2c1c7df138e11f41d885170b0612744d586f70a6615f447d916702ba1cca2c1c7df0bce178423e86eb07621afc2468583091a271c28b85e70bb214cc47d88fd10ba45344bc86b31166056c0c791671f7605bc8b848b3921222cc2c487e513f627cc4ff83251f1125e628b89c70a6623ec42e8afb13ba16243f283251362145c4e3853311fa215c47a89728b071f7c4e3847d0bc2179c37583b10a2e1afc29988fb11fa21748a6858315f606822c1c9c70b06179c2ec86b303422b7c0ad916702de45c441885b10b121f9419287cc8fbf271c23e85e707621afc2ec87b9068a1f7c40d89eb03422c5c2c186b31fdd1f7e4e383a7074a25e43cf87df13cf0fc483985068fbf271c4bc879f072e1ee43ef849d162e1bda3efc7b9085a1234a6e82230fbe22cc4f149798f72145c2f385d912f227ac37b848d0d66) (q (ReplayFast.packedGroup 6 0x1de78e80551e7a3bfc0048e35040a00dc16b923d10f221f48e388c3270e3ef403b807b1efe0bfc8fd40779e7a3bfc0048e35040a00dc78e8055247a21e48e393871f7a21f4461883b05ae3b5c62482ff1efe0fa403b42ff9c6a4b143e992ab1f2d01de76b8f1d00aa3bfc01b81a3068a152c19d80771d1e063423c8fb704ea098c53c8c7f1aaa04bc068882680133cf477f83450a960cec1a0855103fe0024035806f00e201b4747826b1e3a3dfc76b82f704b60b542f08fbf0a2a13b46aa40099dfe3cf40ff833b0682002417f85eb084a1e343cc82f9059208545c445eb9dfe0adc3cc8fbc884b0bfc0048eff1e7a07fc2a183410aa21e647de82c90bd64be42128eb51ec6137497745eb800e1e347df87bf0682154410a91c9152e3c72235ceff056e1e0c7de42ff9f4a00242f582ff1efe18742358f3c8bd73e940048eff1e7a07fc19d83411f7e1ea490f8f630bd617bc17d86031e3e3dfc31f96028c073bfc15882b51d6a012426792588bdf487c7b18eff03fe0d143de87b90c063ad402484cf0bde0ac43a881270c1e03e47d8824d1dae090c16c8ba28bdf3bfc1a2833b0bdd180e77f81ff068a0cec15a85ef9e3e180c7bf45eb9f7e3bfc79e81ff06760d0478e821b05f20b5c97c8eb5058e0ad4664446b9dfe17ec0ff85eb238e245c323846b0dea3d8c6898fb08bd73bfc90685e7a5d63ad2004c0091e3a17ac3d785e7035617bc48645eb80123c742f38345067617ac10a91bf26c117ae0048f1d0bd6179c0d58f970f7e3e941ff8f631dfa1ec22f5c5e71d4e0cec1a2854b0aa217ac28787730c0746fc8ce45eb8356179c48685f3261217ac2f7c60b0f5517ae79e8fbf1dfe07fc7d28d41122e471c72f8e65008e48422f3c00703563e5c77f8f3d03fe0cec1cc87bf068a1ef42a585511efe070c2f385eb0a1618f48dd82f50be208543d8860f0c263e947d8824d1ec6090c78f8d2b060a34c22f5cf971efe070c2f38eff1e7a07fc45c8fbf09c6548467845e79efe3e5c2a585511e5a3b5a0e1c00703561efc3de83f907e63e947b186330c1a17c2004cf971dfe3cf40ff81c31dae17ac7bf9355001221e48e385e68bd7001c76b80651e7a0b5419d834103760bdc3df87bd0bd618ec2f7800301ee2adc2f845ef83763e5c77f8f3d03fe1efc7d2821b0f6207ec51889111ec517ae76b81bb1f2e3bfc79e81ff0a9615447df850f09ce458410d9372838706ec79e833b07320d040e1887b11e217ac9848fbf05f218a416b87af000e3bfc0ff87bf0f7a458431884e10ec21c447de860b0be22ad4518866705322b1a2f5cf3d1f2e070c43e88c310f2471c77f81ff1efe48e42f3ceff07f20fcc7d28f632746344c73281b51f61178665b8d530006527a2ecc6350f7a1eec3be84e107be0fe40018fa483873bfc0ff81c31efe18ac9598ef51e0e0b4412a894d1d1d070e77f81ff26123efc31481c31e0e3edc2448e8e8b6b0124908458386760d043a982f919b114960f48eff040207ac71a901f1e3911fe7b18fb11dfe0d142aa85431cca094423782471a7511f6251852509a9116e0b984d709b2013c309845b07990f56340824c87530f9c99242a397264cfc5cb429bab8a2fea0bfc01724ed02861518898811f0a94993402d91be234a003c007105e271a003c3a912e60a6c28b83d50bde0284003802d1bf5001e050829b02fe27740478517000e2754ae9847d2c5a19ac1498a3488fb0a6c0bf89dd011e028428b86652c590f561ea872101420a6c28b817f0e861d244ea89dd2ba61624a32895112b6217446b93d3128225b21eac7210bb217ac23e8afb07aa1d4223ec7210536168c00383d51372146423e89be87ab028414d851702fe0f544ee89d50b1215848d1946488fb166c0cf429b800e269414d817f13b90a6e14d828d130d00b6016880728910a6e14c8281052611f4299898f12fe0a6ca23836711fa241c8a6883313aa267c2b0835128ca1f341c887210d020c146b3899688fb0ea414d847d13f653244f1447d9b5e273a1d4c5a3000e4d121d3c4ed1f7d028600389a480530d3c8264007814220bc2da80290536001c92681990afe030c23f89fe800f001c37b40e791f614ca050c82f0b6a06642da882f138e001c1d38fdb0536179c2f085d9075217ac0738d09014235f4516849d0b5623ec47e914910ba453423e88310d762a6c2c186030f8e1c8407380a1000e0c7c2f385d90d66333c0144603905e271c00385b5074e3f6c51685ab11f6217439587df1c1e1464301483186ae3bb43e687cb16261c8429785ee8d77001c41789c70d762ab2073c0070052179c2ec822b01ce202c359824c8b6b20bc4e3817f13ba00a4484818f0b6a25e44aa80e7106125e6014818f0b6a0a6c405949b106116d6003802913f616d459f896b90162552484c82f138e162400380290536273c4d88e8711f6217475d949b131d20c641789c72c1a242401189e88143202c05047df95022a2a395cb43160e1a2c5a4403586ea00d2383c31323ad1aee53b8ab309bf162475d402386e20eea00dc37722ed001e01185e1102a553c07391b90036001c19186672b2a0882003c0230bc22054aa780e72372006c04580072c2e00a440a800707320cdc224c7070499001e011801b0116178440a954f01ce46e44bf800707371e940c0d4750736083c8614007800e) (ReplayFast.packedGroup 6 0x7947b140659f7e01647bf8eff068a152c19d83410aa23b5c28a84ed00ca3c74180890f05be0fd47b18d13049a3ec41218d2c80cb01647bf8009042201bc678809107ea012c7b1406184063bfa02cceff00c201641018fa480b301842928eb500b23efc0048eff0a861ee41a085510c621e6c7de82cd057601947b184dd097a367c54e88870c123ec403b87a51f2d01de3888605084624fc32d88291b3a1a340dc4065800e3ad477f8fbd05760d0416687bf0f7a150c2a8860d0f4a17c47cb84d909722a72030c00900c23e5c03287a51f49019600480611f2e019403b8eb501d2471c48b886f124601647df84791f6e098c23181dd1cc9098e30d8eff0bf61efc3dc8647103a1bb49a38fb083bb3bfc2fd844508c23ec4123869480ef3bfc2fd806500c23e5c77284cd0c2247d47d8844503ba399412381b510de248c34a807683bb01940308f97099a445a0b0c613121903a677f81790f3a3ef2032c0611f2e01647df80091dfe150c2a88f630c0e05840328e350f4a3e940ee8ed709fa11ec74780e91cca16e42e085310f3a13720eec84d0c363bfc30390f280cb05840328fa500e23bfc23c92df1f6e13dc73241619ec605847d284031c6a01c496f8e6501d611ec747416180c23e5c0aac7a5001101967b180611f2e002477f854306821544038821725f21e6475a82cd1f7a13740b0406180b23efc2a5833b0682154428b80611ec6019476b850f09ce3a9c78e830105be36b41ff84011f4a497471a406580c23d8c02c8fbf001201ec0aa8fa500ca100471a821708f64b8474780eb1cc9019600380591f7e01840aa8fa50c621efc3de80651ec6145c2a185510c163ef426a84b50cc233ba0aaceff1ec6181c02280090f7a1ee430d83ff12a649d49058fbd1d6a245c16280f9232e10747e7804d095e31dc23f406180b2018431f86311f4a05540ee84051c6a0796025921083bb0164030863f0c62055478e826303ba38d20aacfbf1f4a3c7428b8ed709ce0b7c93981e480c3145c02c8fbf1dfe152c2a881551f4a17ec0308d41122a22ac17f8ed70a1e4a047538f1c85ff01647df81551f4a3bfc2fd80611a82245c8e381dd1c6a00dc48282631e3a06ac48686110bf1098e77f8fbf1f4a17ec6a0891b1076145c78981e59d6a45543d341dd80f64bd2030c0591f7e05547d2861b0a2e00242a58551080a38d403884791a2611ec1f78fb71f623a3c287881d232a245478e88ab04c601840e24155800e145c02c80090f7e1ef42a585510c1a10ac2f883ef0a1e00ac0aa814b063625ea0aac97b0cce0c8c6d0808593962684141898a80b300241818059007e3e92032c9a70be101669848ed700121e447cb8eff00b238d49968f1d03e2187c032808507fe3d8c23c8d1308f63edc7d88e8f0cde1bbc1318a4e810b002402c8e35265a3c7477f81f100e217ec2108917238e1e147de81790bcd016600487911f2e4c2476b8eff006e10141048059010a20ec48d85fb0c96186403bc4791f6d002677f8f3d001238d410281dd00ee3e942fd81e503f63dfc41f93091f2e3b5c202805902aa3c74111937a83f7153477f41e59dfe01dc7d280091c6a07ec0f2854d1efd07ee03b8fbf0f523e9479e8eff001238d41028f1d043e34dc2c188790806471c7b1920d22aa3ad20f2c07703ba002411192e880ef01dc0f287ab000e07947df80091c6a3cf403b8f971dfe081401b87bf0f7a182c0fd85f1110e18cc7bf891f1e3907ee0f28fbf001238d479e80771f2e077477f81ab1e3a0b5c4a78ab7056a100475a91551ec507960038f3d1dfe1efc3de83410c5e03dc3c080030be23ef416482b7153101de03b878d1f7d01de00381dd00ee3cf477f80091c6a081401b87bf068215443cc8fbd270e21ac4558d371e3a06ac31991c903c907760048e3505fe3e940ee81ab03f63dfc4868eff1e7a00dc10282d123a63ef43098f630806183c7d8863f068e3b5c02c8056868f4c24b0187ae85ff07740d581fb1efe243431f80771e7a3bfc0048e35040a00dc19d83410c1618347de8f63270e21cc45b8ee91f2e4784b0182fa83f7001c0ee81ab00123cf477f87bf068a1ef41a081fb1f4a18cc2f8860b0c1a1824ae48fbd0fa63ec412682b70486347a0fdceff0012153471a41dd85a23cf477f80091c6a081401b833b06823c7417c82f726120bfa03bcf3d1dfe002471a8205006e0cec1a0807705a207ec0ee8f1d05ee01ec17fcf7f256621e443e91c710764e1c6878fbd1f2e1e0423595291f49077603b8f3d1dfe002471a82050f7e1ef42a5833b00ea074403e807903ba075c747818d1efe10ac17f8fa507fa32ec06a8c7485ff3cf477f80091c6a08141a0860b0c1a57247de87d3056e33320fdc33b06820be403c82fa80ef3cf477f80091c6a08143df87bd0a96154403b807d00f23dfc76b81fb1f7e145416c84ed19b636b40ea87d307fa10ac3068fa483f701f47bf8e351dfe1efc3de863d085603d42a68fa480ef001c02a80211e7a1efc2aa83470a96150c78e80771f7e0bfc7bf807b107e194c76b8f9701ee1ec430982d51f4a07ec7b142ff9e3a3cf477f80091c6a081431582ff10fa451476b807312263a3a17fcf1d0c5601dc7df8f3d1dfe002471a8205006e1ef43dd883b1a1e3e5c3c18fbd270e21ac4558ef5228a3b5c03984ff1d1e1df413186351f6d))) (q (ReplayFast.packedGroup 6 0x1a67888eef006e3cac10293091d960b543bf91d31f41018600381ab1dde3cac3df87bd0f720d048aa8613058e3aa42f88751056a18f43ca84af1f4620947c1400d8012018400681a31ed6020470e81c300d63bbc04992df011a07a41088e5500963c441208f4f00d220dc43588ab252e224a0e1ce83010238742a5833b01d639541cb85bd033e011c908818c8347003403080090102387423d8e83038603ac72a408181021e2c7d181a31ed6223c02e8eef04024b141fd88c501de20f472a9315072e16f49538ea88347082447440819e221e5c3c587a31f423e8c7c187110c5202043818dbe81033bbc3028f1100b6020410e820103460d1419d826d1f3e097494b8cbb145621e420091c725823d3c9ce866f0123395496a8f9a801b024400681fb00121e5c3c587a3038a07c420281dd1f1e3c3423c861b1f161bcc48e81fc83e300240488061001a020410e81fb0f721eec67b8cf90f4607c2006c09100c200242a1800d08f2084c03881c3072e16f410bc1a1011a01240b94213868a0cec13681fb1c0a087471286f304ba330c384824d02f232820e3c6f30dea3e2c7d483ff0b85070e03892de801b0244004800d038e1e5c3d181c504261be42e681fb0096344c0e18ee71e123dbc37a8647122e24548e388ab1cbe3b847268e7b08c6494a0e1c6f9009617340fd83f903861bd4323891511564c7429041e59dd6090c0e141c782aa1e8c37c41c38a8e1be2006c09100c200242e681fb0a9615443cb878b0f46071428581c3122a22ac90a81c71e363e3c7bb8ee12b364acc9888e8b04aa0b440068ed2838f15442a5850b03f607940e341fb840607dc76d41e58386245c48a91c7115607947738f091cbe3b8472693831cf5079690a81e526763c320f2c4e3255a105c02a8edb25be397c72141c7843a071c7088e1909c633c2048c0090f1602440e381e5041207ec7008e2d1c2217ec30d82130f46499c70c891509c6485490b42139c220fe43d18e1883f700240f2820903ba07ea104c345067646fc18d919c83f707940fd830300120d143dc87bb072e36fc384831b064209346078bf306ce478c1c888a310ba395c5f141fb801201843c5854b0f721eec2a887a30a16373c6e683970b7a36dc33f8dc883cb00243d187bb0012018404881c711d207940ee8cf90f7233dc0f8c3970b7a33cc33f8ce483cb071c1a28e111b7e1e8c3848e19049a05e41fc8ca683bb10141fe87a31ecd071e101820f1c0107162fd85f71df1070e210864b0c363c6a0dcc20303d63c420bcce0104863882074c17901d23bca0bcc243048239620aac34504964b5459340f58dea17fc0228243289903a61228e3e80ef38147008e251c42097437882431a2d01960338077048601946838f1480ef15442a184d51db60e9412e8d6480cf15442a184d5194e34f41d2806583d60804702406180121c2c6df40599dee090c7d440099dfe002402c8f7f00c23e9403285251d6a019c7b1860701ea3e5c1f98f0b115e48540748f1d00ee105a074c00900b23dfc0308fa500ca03d47cb85251d6a3bfc0338f630c0e0fcc78588af242a055471a84b70aa2150c26b91e901d24cb476b83a71b85055618192c5007e3efa07ac06102aa3e92033c0611f4a00243d2800700b23dfc0308fa500ca07a4004860d0f1e3efc31385251d6a3bfc3df87bd0a9615447cb850b09c603d40338ae7118217c442886331e3a07bc0348e3500964a1476b82df24f503d67cb806500b23dfc77f81c303d63c72032c0611f4a01647bf80090a961544032878f0f4a01dc2858f9701ea0fec1f98e351ec6085c025928481eb3b5c7df833b06820fec0e18e351e3a0c0410b82df19b501960308fa500b23dfc004806500ef1e3c3d28fbf09c63e5a032c0611f4a01647bf800900ca01dc7db862300ce231443f80e9272a3c72074c54b0aa247a428a87910a19019e20b83df1e3a019c8f48ed680ef001c03280611f4a01647bf80091dfe1efc3de854b0f7215443168077146e33dc3cd85f11f7a17cc3068f63128e3ad407488bd082e3c748f4901f01ea1452074c045232e471c7e78729036d01de31687bf0f76084c78e862b00d2105c462887f038a095438086ea80cb01847d280591efe002467882131e3a18ac0348417118a21fc0e292971f6e0a143808dca80c301647bf8eff0bf601947cb83f900ee3efc271806107b101de0048eff00ee07c41048f1d265a38d203bc0771f6e01647bf80651f2e00241fc861d1dfe17ec3c2864b1f7a245c48a91c7242a05e498892cb1d6a3b5c74780f905da01cc43b81511e3a13849968ec31c6901de02c8f7f00ca3e5c1fc861d00123bfc3de87bb00ee3c7431c80e905d64cb43c2877d1c6a3ef427082091d864a6449b40e9800e1ef43df80591efe01947cb80771e3a48bc31c81ab07f2190c00483030a961ee42a88fbf0a16138c6e687a70e8e1c8439b86131b26370c7b184b3096e45e475a829f0a4a36b418d8cf080ef0fe477f85fb03e201a403b8fbf1a824a64956407780d23bfc0f883f90c3a17ec21081c7122a0b4490a85d880cb00243c880591efe01940fd8e3480cb3efc030800900ca01dc048c211012501de02c8f7f1e3a01b400480611dfe01dc0488f6325be39949c792ae812301b477f85fb243e3ef478b8877122e03e48e380e91d6901de02c8f7f07ea) (q (ReplayFast.packedGroup 6 0x143c0b0804924b105867568eb30c3603d2040c3451eb2183c0fe8243049a2e9a03bc3410e420adc1648bd080b701640d580570c860034004834506760d0402d87210592020403b86f908f2243423d86150e12058420283ff1c1a3b8c4588e77056e46fc0e3825f1aa1058637c84790102016c2fb8eeb1e923e2c1038403008a186470c9387238e245c0e3864680ef0024006805700b2020402d872106820b242fb81ab0c860cec3dc87bb00ee3bac103806702c224343088f8702aa090c37a8ca31a4e34a469287ad0f86398c40987531a3a348c1c68e0682c3190c7b3861d0fe2151c0b091c7122e1bd432341619ece190c3f88eeb03ca06ca03bc08100b61c841a082c90bee10141fc81611dce01dc70882071a263dbc0d18f730c32207448b91c70391068e773870302aa090c37a8d2482c310140b0807d08f24bd4712416183562434308807d080a058497a8e2082c3186420280810dde19bc0ee8e0108f6081c6fa881d2bfa2452040cf270e1e068c1ff807125ea3c8202dc1ab00b63c9c3878f3507fe24343098f2080b7020402d81ab02c20fe41ff81f103da07e40fe890d0b8e1be20fec6130c1e3d4a0fcc6cd1eb107c61ff83f9035607c448688b10c2624ca0f8c0070f7e1ef437c8f751ee6184c91741ed82c20fe430c81ed0df23dd47739155040e3a8440e91cd241907b6040805b03bb0d1430c806f067611ec47491bf03d257b440e8917124207742fa86811cfa111434a92df01d1077619d84971cc6067a0b0c08100b606ac7758f8d0bf6058437c8f49121a11e4022847b0c1e3e2c73f8f870c321bbc337935b1256471c7d94161800e3bac10385fb03561efc3de861322aa48bc2f88ea50a8e3e2c30b920d0dde4062040c1ab080a0ff42018f8d1ece05847a4405b8356386471483f907fe38440b08e0c80b3015c321800d00120d141a08e330102087c0bc805b034601640f68e011c3238a41ff8e0d0c2645547e88945058e37e47108df104a207720f6c3450aaa152c2a183410aa210142018eeb1f1a3d2430991551fa225141638ea51f0e094471181dd856a091c65141a39e4e1014704405b9c0a1014786405986821c841648643043e38cc19d80591c02386415b83f900b6384498482f71bfa0b54664405986821c841648e33080a0ff47758f67006e019c9c3805910d64c2445593431d8d05e600680571c66190c04092a882e320ccaa34081801a015c321821b012501de03383f900c9019e79382b71f1901967ba82b71e45017616c8ebc80b30d0419d82f91e4e3c3402c8f8e80b738b47008e0906760d0470282f900b307b44f2405780ae002402d879f0f7a0024006805d0f261efc1a2808100b21834304824d0aa2150c26a87b900ca019c0b880771dd63be477184011c5d05c62a8854309aa1ee479a81dd1c5d01de03b82431f0e3d4c7d68401252501de6538ca3056e3d642008f8c80cf01947048e0102f24e2c714406580ca38240ff8e0080b31ef43df8081068a0cec20880590356178ca81866d0e0a20541268067012201947004067ab6e28ca02cc0070f7a1efc04084110f0e1ee444385f10c66194402c8155034605541a2833b0c6609b432885510a96142c3de87bf01021eec03b93a301d201946598ca1195e32ac3628e4080cb08041058ede80b30d1420887b90f261efc38c80590d6605c4234824a80b30d1419d826d049a019c03280588103001cada808083bb3c9c79084011c11070e0e18edf1df20ae474a41c3a4420adc15d8e9c834718240b8405b80ae016c10a809280b7002402d800d0f3e068c1a0833b0f0e0be20d1c78700da152c2a89211002e00640a8850b110e198404940618c660854a50405b868a0024006805b04961efc2aa85430f7201840358093011a012c3858e7d08de198435a409183fe07ac78140618676152c0c6800d0012016c2a1809102e60182048c049012202320b8c7050d69024601087bf0f7a024c00380818cae4bca02ec34129a5016e2a5833b0aa2011c9528093011a07a4010805500e201b4035818d00b614343c3805d02d601862de819880bb0cec2a5818d06820bdc02e80611d823ae415a8e9280c30184034933d1d4a0ad477540699df60ad47594061868a0cec1358f391ce63c9c78184e704b638f202ec341058e0cec17b805d1e723c9c7818ec109ce0b7c6c4405d80ba2f345b7813317ad017675e92ff1da5016e00387bf068215448e44057801a00241a0805700b6086c037805d00c20b1c96f8eef068a395412582411741018602b805b2722086a02ec05700b6086c0378eef1e560ad49758ea880b7024c02bceef1e5607fc1a08e1d044600dc02b82c91f420adc9c38ccd10d622ac02d805d11d2141a02eceef02aa328c12182410121016e70e8eef1e5607fc3df87bb1e22016c91e92971f463e7c03486351ed63bd438182550dd5015e0408eef1c3a088c79581ff1ed605c402e8a37034601847a78607083203bc7548e5500ae3e8c2e08dc480af001c77780370f7e1ef431e85f10c1e015c7cd41a39dde3cac0ff8f110b061dfc7d140818446387419d8341010223a403482f88103088c70e8f2b25d201a47888fa305ae02020b8ce1d1ed60fec3ca8f828103088c70e8eef1e5607fc1a2833b037602043818f9f04da300a040c05b1dde3cac0ff923d10f6225c0dd817103f1) (ReplayFast.packedGroup 6 0x36ea023c0570c8600342a885430a9600c400480370f121e542dd8345067609c403a804129ba033c01e8341059206ac28b87b90f76037407280550386011c40f8cf719f233cc63a8373061d015666a8cd718e618046684047800e1334028853122a2145201ec03100121e543c4800d00ae00dc32183450a960cec2a18551039a088c01e82710b76010697592df011a05cc025819909ba060c6d8403d800e1ef43df81ab039e17c402b8643001a088c0e581cd068200c400487950592145c2a187b90f76154435f803d0d02184437d85b7011a4bac24e8047038613740b986af008236ac6938c5907563692020c0411a4234a468d8d230ace27ba020c35b008215842794041983a315201ec0570c860034111803100121e5497a8614806f0d0475384fb067618fcb0182fb03464672018c0370062016402b8643001a07a4a6e806f25f900e69b082fb03bd00de018800d00b206ac01e890d0c26015c32187ad00ae00340188059035600f4486861306820b243088ea70072016c2a587b90f76154498480371b2e36643b9919d1c8a3d346418d1f1d460d6c4a893e31b1e0f042488d91218a365201bd3091d4e13840d5890d0c26184403e81c300a2015403289191236239441d80371da20adc76040378a4600dc02082b7011a38a2020c7b900823cd201bc03725a501960d5890d0be6192c2df861912660adc37a8f2e80ab13843dc8ef31df2010429188ed12361bd42df40418e52303201ec007007200c402d80590356015c321800d0f7e15543de854b0a86154401e927d0c3a010403282b100d218f42f889110be6070c9338051122a485498883df1d720154031924f05ea03e4736929f236901a62a885550a96150c93e80410f7a1ee43d686130ea212bc9a5852280cb016401c803d0aa215542a5854324fa010400680570062016c321834100ca1d4c2858d932c221eb2032c00700b200e401e85510aaa152c2a1927d0082015c02d81ab0f7e1ef477d863d0be217cc1ec404189c2138c2728efb11723ae201ec007001a015c02c803100b606ac3df87bd0a961eec1a085510bf600f430991550be20b1c30b863d0c96142c48b91c700ca33346cc8d93036e074c0208d870eb63aca032c00700ae17ec006805900b61ef43df81ab006200f430985f122aa18f401c804500ca138c1ec40659e460ad4750404580d23ce201ec00700ae003402c80310356190c3df87bd007a18442f8863d0f5900f600680570bf6016401c805b0c8600f47978f6f1f5a187493382b7122e24548e392150f5a06dc98880011d9e0f7c27088b8807b0d0400682c900ae17ec02c80390062016c01e8065038618749338051122e245448d91c7242a20ec0da9311008a391c760806781f24c62022c2b71a1e3b440408e28807b0d0400682c900b6090c5938d1e807300c402d8057001a15542a585430aa23bac79385fb040e01147b39267122e471c9068ea522aa3e340339387036600f471192d50071011602b8eeb001a3c9c6f5803100b601640d586430f661ee43dd8341121a3a9c30886131f0e0b247c680671b32365c3e287ad0ee61d4c984919d1b0e3b1c7228f4d06da0b4c6418d1f047a39ba018c05b00b206ac02b800d00623bac7938f49040e03d44868045122e4c3c37f40459dd6011479382070bf6471c41b81b700ee019a07aceeb1e4e081c2fd87bd0f723d9c78f92670562019c48b9197238e3f3c41b84af0ea201de307803984863e1a018c05b00b2015c0068009006200e42fd80771e423d0c103861d24ce245c48a891b238e485441d920d2622343c74f8ec51c1a0124040c079011901de0408f23040618742fd855324ce49d47048917122a3a7403b92151d5502062fd8207234a020407a85531eea058402285fb0f7a1ee48cb91c71f9e20dc0db84af05621d4430782431edd03d62fd87bd0a961ee42a88e111c523c7c93382b1122e465c8e38fcf1e0a20dc25787510c1e1dfc710850b1c5a1a4c2718dcc8103081c8d285fb01023dd407a8161922e35043bf8f7681eb46947ba80450f7a1ee48cb91c71f9e3c1441b81b7095e111411b82b10ea2183c4978f6e810301bc10392b9234a17ec3de87b91e3e499c1588917232e3f3c25792eb1d5e1dfc3a8860f02c101de07c8049083900e62aa854b0a861544771927d0c3a3b7c106855324ea38049c88e948063016c02c8057001a01dc01886f308f23bda018cedf041a3b8c03e81ab121a16fc48b8915232e24a404080310072023470040819dc617cc1dc83a50c1e3bcc23c847b1dee39b430c8ec880ef016402d8057001a00243df87bb00ee02040d180f50dda1bcca548f3081eb3c840e387031e62186438480f51e5d071e10187bf0f7652a46b48f3104be186427b8e732506391a0d1c345067646fa040c643044623a203bc00700b23a9c31f805b0356015c321800d0f7e152c19d87b90f761544103807704464ba44b08cf719f250dc3b98c750f5a3a8c7b6873712a233347768cee80ef015c1038059035624342f98ea70c7e016c006800900ee020402281c7036e471c48b920b0c3224cc3a381a28393065406541c780ae016c006805903562434321807701023a9c31f80090a961ee43dd85510562068c30a86810f5a4c243b9919d1c8a303c5ba8c0d1d46254490741a3840e4ae430780070f7e152c2a8877f0e6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xba04bc6db0fe500de05880af1895000601b833f00020b1a01bc22b049a0ddc1cc800123060b3c11591f10c1e00e401b85a300c6025c9b8809f017a03949a64097859e183c3e8917326e219d437d88390d66068c061819880c709c407a826a806f00041bb8399006e512c7a64037845609348c184690002460c167860f006e0ddc01c915d04564dc41cc86b30bba19d4aee809f295e1e4c111403786ee0e6440c81da803b45d447e4001845600e41bb8001262e48cc1a4400184560934026803906ee4dc4115809f0d0219d401991f1000211b43089247084100061bb80390d0200cc8ae82c322be08ac8f89173009a4dc404f83990df605ac11b82b104aa16f42348e7d003a031c92383f129ce025c37481dd0dce46fc0f48663044617cc9b5812303321eb425781750efa13840d98f0f00c642dc85d90b9208200dc06b8001238a0ee42e488b5127a108a01bc843108e24ec48d803680c70f64821806307b6035a0d9c20b07b242cc82781b300c62104435420ba20643fc85781b310e2471c105420d87c23fda105c93d122e00da0ffc1ff084a08341058fd6884b07fc853820f1fa507fe0ff952a80730d043dc83450f7e0b2401c8b270496183c23b87e880b7277c4af8a0080730d0416382c90f7e0d143de8377084a00e4138826b0e8e016a212c34105921c8416387bf0f720ddc1cc94ed0f2654243a3874901d2118c2308119022a11ac0d5842488d70d1423581b704d511ae3df87bd068a016c0db827088c71efc3de821b2ad6073c0204461820a1ee4230943d29b911866589369187911561389503034510ae10d84258c9e2892210c05b04d5007600e8013018d1076725817c88331ac47d344178466588a207c7b907b9101628e853284b7096c3f742478b0e091a200c4ab027e143a1ffc025003e08f21fcc7790eea01021fac58b26ed0fbe2c0811b28350f7e21d86b122da030c2468e51230d0eee2c483ab8aba20ac77643a787c6581217ac76b0e6a0b7417a43a58a3212842d3931f09850e3611580b701ba4fc21a3c595100a0dec3f74029869e2bd4014430f90ae4534aac430189b21ae426a42ff9bde112a17ac5990fd50bb62c094071d62098caa542eb90ae453445691650f950b7637186df00810b4e3eb853d0a8a1fbc8b9812484c7550c67d91990d3a010212dc635233219d402a42478aba16a2008c8ad0022311a122c4a10b0e13c2120c3410f720b1c3a8404f809e458c1e886130fb5001e0039150847b001cadf421f800e586a10bc007237908560038c5a8427001ca0e4209800e564a103c00726350816003958a83fb001c39b41f9800e53ca0f8c0071b4504ae003812a83db001c59841e5800e3db20eec00729ed074e0038f50838f001c49841c5800e285a0dbc007262506d600392fa8347001c94f417b800e48920bcc00725790586003945a813f001c04f4125800e221207ac0071cb902d600393d48103001c368407d800e3d9203bc007286101d6003943480d3001ca154065800e46b202ec007247d016e003922e80b3001c9004057800e115202ac0070249010600385f0805f001c01740378bee02d499a40318eee0174781400d9e723bec15b8fb8801300c4006878900110036006803700ae190c0208055043601640498e0507fa11ec7844059801200c4006803700ae190c020805504360d0419d82f90126016c02c8e0907fa11ec791405b801a00dc02b86430436024c0208e2d07fa11ec7bb40598c3e16dc321821b1c66145c16b8795038a01643768703109e317a02ac00d00ae00dc71980310a2e190c004834506761ee43dd83410f121e5417c82c9043609ac02a806500b639cc2dd825b198e33146608cb5196e32e42b08357081d016e1a082c900b62e2a032c345067609ac1a082c90a2e1ee43dd8f031db63c6473882b70b76332c66a8cd7196a33441b3825f0ac24f0202ac345067609ac321821b06820b2417c8e33102e205402c80651e063b6c78c82b700a901961a082c90f721eec02d8f391ce60b7412d8cc7198a330466185610de64f0202dc2d71df63ee474582b704b632d202cc34105921ee43dd8cc919c2338c66f8cdd06ae1bd401e4041806e05e201ec5610b12281a01cc04d24c900de02b8643001a01641118039025a0104a6e87b919ee00240188517006e033c2db8cf30ac205ec0c18c74806f015c321800d00b2088c01e8039266e18e4018803719fd00e602b8643001a0164111803d001200c401b87bf0aaa152c19d87bb068200e403a848b0e0652a202cc06f008200f4004800d00620d141a092df04964bac16380590f2a070a02ccd4d04f6347a020c009006216ec006803100121e543c4805900de00f401b87bf0aaa152c2a187bb0aa2016c40a80412952122a02dc05900de150c96f821680b300f4004800d00ae00c401b864329ba088c28385b700b20554acf405986821e5416487890a96154440a805500b2070a02ac7b90f7632d46698cd519ae3344023c3710ac20eea01ec03d0062003401b804701261afc01880090b760d0400687950592145c02b86430f721eeca6e8055199a335466b8cd10a0e16242b085a90e06055479488fd19a6328c8a688f880ab190ca6e85bb06821e5416487890a961ee43dd855103861c0c02a850700b313348ea853101f2145202accf719f233cc67a83570b12) (ReplayFast.packedGroup 6 0x3615a800d096a0dec1dc44b5856a0b7a259c54f0906142a1dcc3b903310b7e006819e85730d5447a400d892e0ae40064257939627644c5949712e90036006819513410036006880d04bd03a61b38363152500362de82570019031e00c8027001a03a416f80c6801b06b4006824b01d100360d6824b00190b5e0ae87b905ad11fe28c95ae88d71c9c39285d088c3538487042cf88f2142a014c38b0052065a091c7910f060b3a014c02928e600a41c385ed07161eec2ed85e3035e057410b80e8805300fc0148303024510860d782c9205e0b1a014c96f13a200fc4ec8367069e06bc2b78421247600a2215c59510011096451914910ba1072211c92b0d95108664e8390856b057415a441d9cd253fc9f943d98ac216a217cc5610b550b5600483dc84bf097c1468982856b1eec1c3917284bf00344d04239870a07ee0d581ad282d03d62c0817281d30ad456c829114b103162c5809186b611c2006c091001a0ddc07a8a2904f62892048c32305a900e612f825d20950036062800d0646024401c81b9144900e60628091007200fc0068323063203a40dcc1ab03f503a63d987b90f7628bc5228a49147e28c41ab8561053e0db46f68eff0472090c44c947a81230e5c006c039007e03143dc87bb0732205400681b92ad60f645228a49147e2904018c589062100362f485db0f721ad400481ab003206bc3c987870cd60be404880e9051228bc51881c3001a019c0184091835629445128a57060e024476f4039835e00e418f94d3073107ee78e81eb1dfd00e606281b903f60c7c1cc8039102a28a41428a4083f70c74ab541b9835607ec0dc8eee87b7161c2d543d9835610aa062c1ad035e03141a442bb85762c2a0fbd09903ee42fa1c4cac92ad5031600c8021004e056c062864886c306b40d795db2b9e0d2216fc6b12bb50b5e1bc9172857708040f58fe4829b0c640a642b5851a0a6453541b39d124b6a01fc03f060606cc15a835105be0b5ca2a88a5229a0d4424b82bb13950b7e15a81b3007e0d44181828d0526260c4bd831b06c2266a15ac2b513a106ce01f81ab003200844d0819507260c8c4bd808b28a60a2414b91731306272c59386a903650aee7c482de807f264c1c48195032600fc0a6c1ab004200ac0d78375029a0aea01fc03f13350e264d0829306610d869be953e86630b544bd42df891e26b216bc975032225ba16ac1ab003200846cd956a857706ac0d78abe856f023410e42b5856a502c4048573003200ac093819502e60adc4d082b98532272a15bc019004e2034a2480c8856b264c00c802b02420ad44b789b5056a202412b810f0bb60064247849307a226b44d380af1a650ad6404940884af006401380c512aa54b20d9c019035a009c063824a808b1d048ac403f808a00ac00c8123024206cc0d5803f22e63b7c78181c31e7a1e4c0f5956b12f500fe15a89a106c225bc1aa8157053e011401580190246048412b82b713b21edc15c8383131600fc096953d114622341708898807f262c16a81bd12f60aec01f949e85771edc1aa8157053e0b5c83783312156043c4a882bb136a455c87c874113a10b5e3ad82df1376417c087956d13690b560d59067212e043c15d89b521a21dfc3ca90d32b021d6c4dd42b9934225bc1aa829f004200ac0a5897528aa0b9445188a51376217442b8e6f2a821d4c4da85290946066c2d9850e856f0e1c3fe819a84af0ad44d0836112de0d540ab829f008a00ac00c8123024206ac01082b713b20e1c1c2814b12ea262c15c89b5281227443da82d5137604cc7cc88631046095c84142d58b3222ea15cc1ab021e4adc833905f13760b7c3b5906e856f0ad44d0896f053e01140d582b713160e0c4ba82b913a250244da91850e424f1c0cd42b98b220d841aa8969083a1cec86a42b78fba0ad412a8389030a25bc022802b0032048c09082b713a225bc022802b0032048c0909409136a043c83842b592de0d5414f80450056008415a835f06f20ddc1bd814b13b225d42c8898b0356559c3ae937701aa219c823903d12ce098416f87e6856f1edc1aa8157053e06ac83890d5215a421c15d82df108a455a15ac02b0032048c09081b30bb617b48b985510f72150c2a581c313a209040048f3d0a5e542c40a930d135a272c3458f2e808b00ac00c8123024206cc01082b702960ae41bc917305aa264c15a81c307b20b5c022877f1dfd0b5601580190242264c0d58e9905ae3acc0e1877f1d690ae64c9830513410ade09182b9132600ac00c812103560c1c4bd82d520ba416c16b82b720c60f6c83042d5860e25ec0d582d505b2419483582b707b641a21ecc1ab035a06bc18282b513423b6c1bc83488573048c0d583d905aa0b644c982b9056a427c84e43d9824606ac1ec907b056a264a1ecc3d9060e0ae415a897b20fa41fc1edc7812ad50f66091899283670064015815b024604841ec8993005600840ae81b3029606ac1ed8f011dba3afc74d82df05763cdc799877f1e750f6e0d583db056a3adc16a8ed887b73a5c16a8e9087b3266c0d9c33902ba06ac010802b035e06ca091c019005606bc16482c70e92048a1dcc15b0f7245ca17bc4c908dd082e3bd91ec83670bdc0a6c14d05f103d614481ab035a0a4c13f829714b229345358377282d035e182957c813f0df4115815b06920aac8c180b7017a)) (q (ReplayFast.packedGroup 6 0x162417c43ff8cea548a1fcc60f004319dc020400d801a0082095c00d02550d0e00684a483f700340fd4239801a08e212dc00d04b50cfe00683fe85bb003416e4339801a0fe2131c00d04c50bb600682ec85eb003417a409f801a027a003c00d000d087e006821e842b003410a4209801a0822103c00d040d0816006820483fb00340fe42e9801a21b20fcc00d03f107c600681f084db003419f41e5801a07920eec00d03b9074e00681d2838f00340e341c5801a07120dbc00d036d06d600681b4834700340d14161801a0582092c00d024902d600680b481030034040407d801a01f203bc00d00ed01d6006807480d300340344065801a019202cc00d00b1015e006805680ab003402a4041801a0102017c00d005d097e96187d6801b097c11b800c83df1dac87041ed885e435485681ef1fe906ae2c5831082f304b4a36414ba2922174a8c93cb1cdd00ae1c18084804307f4261401982f21b7406e859700320084251852904de00ac97484b3277500ae13785290ee60df494a827105d20bbc1a183450055037625185290b2e0f9c766402b8466490c0bd81fd0cb61eb2010c4a30a5200843b9926d001200aa010c1790dba165c010802b06760d14136402b892e006406e80e3005612d40cc402b894614a42cb815b0af6130c032936d090e135c220850b1d9a2442010c4a30a524ba47669204803312d436e84a30a52165c0158021003206aca8181ed04de0ce419d837702964a54286848523be4b420cec1cd01c609ba0bcc1790646125c25a819e82f31b7425e826f039a199cab584b70ee61dbc25a81790dc21c3424a849703fa2054004819d0a52165c0ad857b22b246d4ad141798cce12dc29486dd0eca55ac25e8709084a118c3d884970d0200cc13781cd0ee61dbc25a8597098a05e42bd95a282f3183c0bc806306ee0672262c4a30b2e14248da848b29b6135c22089112be912f633384b7096a128c2948597097a55cc212868108c6125c23a80330ab215ec0cc44bd81c60374333956b096e1dfc25e84c38af601948ac44bd9026205425a819c896f199c25a84a30a52165c25b87bf0dc2110434080330ab212f438487ae897b0c8c8ef44b7896a165c29492950946142c1f484b70dba00ac00c81ed029512de25185970a52142c1f383e9252a199c25a81fd0f5a1e9c191831b102646d48ac857b033512d636e84a30a520e0c72280e5092a52240a2813f096e199c12f950d04e250b401781cf067a08cc0fe84b50e3e1e9c02083c70e12185225ac1fd0a52165c9848765091612d402044b79c8a549c25185290b2e12cca8644b5878e58fa259d2e92bfd04ae405812a894b037c06c802f03f21c5a23ec5790e82201c3eb445f894a05da212c0f70e8910863a09460879b0f3445f841d88be115c26285588803005c009815087ff07e4722436186960d820f6c37d03d9079618a81e487f7152425942418f7a0902122c51904890f861fd83e085df0cd417742d5a2560b52022c57900890f262cd8400812f0e1404b43b9802e0ffa1c7c3750e0d019e2b8847c809b013403343898afa1d2a0bcc33702f106fe34f8fc8834b06940df41878686061a1b0c305114d0cfe1bf84c686630d548ad41edaa0607b216fd153294907961be81e485af0f247b442d58c7257ba10ac1d3042909ce19f94be84d3056c9434161862a058203fc0e100fd05e61a2817884b7166411cc37b03f71fe412d85b083731fd4a0441ad8aba06b45c941af8fee51220d6c175018e05362d180e9ac4a067a063c5611735016e1bd87ff04e500fea0882d4805308ac3a640278fb216a2006c983004e00fc00695db035a092c02d80c30052063c0a640298bd2176c35986810066031c0d58195031e559c4c580e9159a2ae45618371005103a62f485db0d660da407485e90bb61acc0d58b4515fe2ccc014c55f005103a61b481ab135a270c4ec856b0051031e0d681af0f760dec1a4405b93a206b412580a72bb61a04622896e807f260caed80271306268401f835f00b61a040d5801900421a9c3548281151a29fc1a8856b0f9a0a4c4ae8a2910660e441818389043100fe01f805a810b1ee41a4405b93160a0c4e5403f8d021a9c354803f050229fa01fc033035a06bc1a487bb001203a41408a8d06a215ac14987cd1452257433488332b6255aa014cf290e1200e2013c027130600a40b189a104aa06ac00d80850252368424492f700120fc40d581b91e3a21d47bf4029801a260c0d581ad00520ddc00d808502521eec593824b0bd2176c0d586dd01ca1acc061805a80532684013c9830bd2176c0d581ad00520c0c1c78027001a25bcaed824b0d02030c359823913a200fc4a8914910ba276420e82d712e9009e0148303071600640d6802702c6031c0fd824d0842092c134836083f70c0c4c9830b066100a61c581fb02c600a4063d45f018d00a60fd8163071600a40d041fb8bd2176c0d6800d12de576c12580c30d6607ec2f485db001a25bcaed81ad0496030c35982390d020e0c4ba82df06a227421b0c29916750b7e0d59455056a22945828b45229a15ac99742d7835a46c201fc019004200ac0d780270f924cbc39085610ad60b2401f8af6856b1094a2a42578ada4122042c37706c100363dc825f06c2003412f835f010a0b5c1c983772616095a042c2df0706021412f86a72bb5) (q (ReplayFast.packedGroup 6 0x37dc3fd91ed05020a6454443b187160c9c0cf413582b60c9c57c8b1d064e076c55487bb026a0f7458640978a460c9c04b8b1d164209143fd8a13280a0a0454240978a460c9c04b9269165d025e29182450a6623f48a68281012e286454491ab0a41025e3b58599012e1fec6fb8a08865b0e8c1d081590b164d8a17dc4ab027e0454958402d805a1fd4403832d05322d020d7c7b909461d048fe852908b100b6193839d07463ac4a048721005a2cdc58c855d097e237447e83270a662cda016c02d07620bec5798955035e29941478b2087635024016832709860ec42ae82d9163a0f6456a43b19d62501c30782f51d621c841d1839d2812130c25f88dd11fa515c19383b116390bee75882fb280d130e5778b09159e0f662cc846287630ec4509432d90161fd4570402d864e0e741d0802d0fea2cdc2af83d9163247f4340832d08950f662af839d07460e84196844b0d02578439084bf263e14ca196c8d1212100b62228581064e501c75894090d021c8480e82d9005a515c17d8a13163a162c197402d888a0b641ce83a3074200b458c42fb8c1e0bd2122c58b04890b6619382d1161a159457c42d18aba157c577424582b20e841d187b50ac2226c47e83d8826b159c2a9400b864e27144b8800b0aba157c2b089b7135e274c3a09625084245b44d189cd051e2612005c327138a0e7c1d1800b0ea604d2005c327138a0e7c1d1800b026b13bc41688ff2b55002e00589d3048a276c3fa8134848b0c9c4e2858709c21edc122880b100e141a122c327138a50242614135864e27142c383a3073e515c4bb92c7070213444ce400b8016267419389c50b0e0e8c1cf854709e204cc16c8977031e0cb44d1400b848a1ed419389c50b0e0e8c1d082d105f616342e7800f0016172c0ba813510a625243af4547864e38c44e242fb864e151c4e242458f6a0c9c4e28587073a0e8c1cf875b133a163c4db8553132a0c5417d812d048a238c46e84c1097e041439093cc85f70a9419389c505f60dfc2b889768b1f0c9c4e287b50b0e0e8c1cf8e75132a0d5c2c789a306ce16a4196803d278223ec185868111c225f4278812d06061afc19389c50b0e15c44bb837f27fa263417d8279067a09344c2457187460e842b8458f864e27143da858707460e840c7858d92ee15c60ac9362865b15841a8832c8ad315a40bb432f873a0e8c1d08f611eba4d8a196c3a30742009c196832f26c515a625381b48a9b0a3c53042398af208e22a3c39f0746161caf9453b8b42118a28dc59d0471140640d80ac809f160402780f500a210541e886112bc113ce3ce87a30fad138e18a93cc89870c9c1ce83a3073e0e849b18f5d1f223de42068530882f0e8c1cf84ef2326091a193c4e3032a0c9c2618970864f105c25783270926146c4d444c389e6105c2b481570a02138c193839d07460e843db853b113a217c46d9541098212fc0828721137a265456284c289e713cc4ed450189e60c9c28085910b1e2ca2280c4f309c6064c1938a130b1a2882279c4e3032a13ca261c7b702ae130c3ad899c882f15344d18417032a276c279c19309e625da261c3a3073e130a279c05713a60c9c4de87b502b216541d183a10b1e25c42b7853b10d23e64aae899c882f15344d184170a0113ae0c78a12882f138c4db962502c6064c20b848f09d5105e20b81570f6e0e8c1d084f30b1a14ec42f91db13a513ce3db832709e6284a290cb3d27c629b2226c39d074202bc2b6844c8a0306544b844fba5be4bac07a44f787d20232279c5910ada13ea193c32709c715344d14327832a105c27184f30b6e25c42b685b30ada064c1ce83a3074202bc22688d911aa217c47a832709ee28742c88b4689ef064c02b850089c7105c4b884e30ada064c1ce83a3074202bc22688d911aa217c47a82b9064e016c27b85210d0216449f78a1c89ef0e842b6839d015e113446c885f0572016c27b85218a8e2d1a27dc39d07460e840ab84fa8a034fbc34085010f6e15c4290849713f115c62c88497143114061ce83a114062d042b6880d0896140453944f78f6e055c2b884f68b6f015c22284eb0e7a2cf44fc85b3873a0e8482944f3902213cc4e944eb89d627f42b68b008b63139c73745838ee6131228dc9b70a3626f22b8c59112ed154e1ce83a31dda1ca44ab454d8a9a125c4e644c3898641d22a6c6ed0a970e2c283402d889600b425f4549965250fc5514547852a2ac2291c3510ad6148a2a2c85725ad149627189ae8a470e741d0868b26663e22271c39d0742138a290c15709ed141e4e68299134513ee057939f089913de1d183a10ada02bc9d044f3903206544b889cd2a76105a275c56f0ad627c2272c68b1ca5138e345908089bb0e8c1cf84d1826613c447388691f31105e24789ae8807166c9dd43fd8cba088a0fbc4eb03ed0fde0ba83ef82c646321f5c3eb222a0fdc89443eb88060ff4883438988760e241f7815b0af21ee42ac845f03ba105c2538041036e5444a6c83eb005d115e22b84d123a9135e25284cda3220ae2263c56b2ba9003606e857b02b60f8c00644c581ba165c2bd815b0a52128c285926d001b0fa4004936d0882110c00644c387420e8c44d44bd86fa4ff225bc35d0a250c5e1be831727f912d62c4858b192112962af95d4890b0e5c000446386f615f40fd442f9ba637447928db885f3) (ReplayFast.packedGroup 6 0x44e36c8e86807f15b41b982571c9e447a007c86312c639bca8c8753025a00d2005c8152a9d00160898005001629543fd876b21c21fd4197832d0471002e0dc800f026a102c16c8753007e002c56783a315a100fe09a8abd07462b02005c00b069e0e7416c8753037200fc09a953d060a0e841d18a9f162a1fd417f82d316210bfe1ce81b9026a0b643a9800b069e00fca9e830507420e8c58a854d026a0b643a983a107460e7c0dc87f505fe255457743a38a32105a17fc13505fe134434085191be62a7a1d0c39f073a13ac09a8b2515461fd42a48df30afa1a0417f8af2873f103409a439d837204d4206800b0f6a0e7216cc005001604d42b1815707460e846fb90e10fea1fec19787b505b2003c09a858715a22c84374839e881704d4205840d8b0e26f2205c00b000a35fc3b690e1292a1fec19787b503720e7609a856302ae0e8c1d0845926c50cbe59e800f15ba1ba41418a8e83730cbc0dc89d2865f0cbc1ce439f85062a121cec00b0f6a04d42b1815707460e844de858705b10cbe002800f14aa1fec4d1832d939a148c14189af2a2a263201fc7bb000a057400581350ac6055c1d183a1114600fc11c832d13a61ed444e8587137a51cc4e683dd0a4626ba196c1b9007d08e600789a2807f26dc09a800b000a22a446b803f14aa1fd44e988a5229a455c42b88ad097214ca01fc1350016116471c89bc801f13ac4ed800b0472274c3da81350ac6055c20787bb065a00fc0074005800a25da196c113026a002c2b183a3074208e44e987b502ae4d8c2c3805b13790ca61ee8327891a002201fc1350b0e08e44e9800509d6002c01f89bd12ee05741ee85248473002c09a856302ae0e8c1d0832902260c9c23682390b0a4d8a193c113065204d400583270b0a118c29989af11fa2344226432782261fe4194800b026a158c0ab832707460e7c1d09363065e3e547be840d00b614c2194c4eb13b6003c00282390b4225da002c3290f6a00144e943298016055c09a85630b16103a089c4eb13b50016002817509d6002c0b183270336016c4ed400f89d6117409a4005826a00140078458800b0014007c1750016058c193840a800b002c09a8563065a0ca42c585a911fa215c0b288dd11f623843e084eb0b9e0e8c2e5839f082a1374277875f1286212c49d80052a822c6470b8abc800b002c09a85630b9e0e74007800507461714089872d097d1056275800b026a158c1cf8b29082a1fd4a1f8df3065e3df47ca840d23a111b62bc839d0ff211b47b084cb1f2913ae09a85890016158c1d183a1285e4082268c1350b0e002c09a856307460e7c71884ee882b2c2420a8aa285a71ee4a1f8df30e8614fc29e86a10d2e0b4c09283350e3e1fac3698068882b04d40059541021e216446f841489871dbc3b280408983128cabc446d8ff21f5a230c3c107860b742b481c52a264382229c7f528ad00b62cd80770319002e193800b1389005e2308556801725c4005802d08da005c4e98459136e147c4d4845312ee063c4d184c10a95114e0ba845288b311644db44c1873a0e7c352880700ea013c1f2910688a716243db89b712ee1574229401793b600b4236801713a512b605c80bf005d0bd630586092bc108161f49604802f16742c087b902b61fd41028eb1280e1da413187350e7e0fe417a8559095a009400b80fd019203d2236c02d08da274c0dc89da88db00b400589d30b12145c01091fd0d0226f428e89a9091a26bc17fc39d0742157c17f8e86804347f43dc857b02b6128c26280dd26da50ec3b2802088bb276c4db805b08b314644de402d805a11644ed8977031e268c1408299131a389c4e644598b161ed42b0845382b2103e1d083a305b322748e0403f93b60a744e6402d801616242b087b50a2e0e8c1d085ab11f622740ac8977031e268c14c867f139a0a4c333897c801725c40168135001615843db832d12ee063c4d18281051a0a644c6898529122732005c00b007e26f2168d627033d00fe016813512e20b4401f818f12ee1edc0ad82d9081e0cb42ae89b685b326bc3db855f065900fe4b882d1005a04d40ad818f143a0b6458087b7065a00fc2ae8b1485b300b40ac81350b121edc1d183a10abe4d8a168c9d3005a04d44b882d113460b643dc815b07ba14cc08288fd11ba10541ef8a61051e12445884415873a0e8c2ae84c087b3501c3ca95e085b316243db839d07460e844d7855f0b4a23ec47e889d11a2112c34094072bc210543ca8f4485a3268c1ec89710f7204d4016815b05a20f7492d80f50b021ee42c487b702b60e741d183a105b216a49b188fd11ba114caf08721097e15345884453873a0e7c236845d1e8a10c479f42d1805a0d9c09a83d912e203d405385890f6e0e741d183a1008a0b4402785a926c64f041978f4511fa1e543cf88d12bc23d2c34086f308a6305a1ecc971005a0f6409a42d98aba0b621ecc589100e108435282d1009e0cba16cc2d924b60a3453043b1890e1452122c0f50b025344af040978b02146a016c97100160c9c01689db012e09141d88b1d00b62b521d8c7b50ac20ec4568832d09d50ec602d83b124d22b6a1d8c76b00b647b41428a7a848b2c9402d8adc812f025c4e94135864e271204bc097026a09141d88a1307b251cc59043d9848a284c29988fd229a3fcc1408a6523562a121d8c76b0762)))) (q (q (ReplayFast.packedGroup 6 0x15342b8c76f0daa0ea22a6c0b5042a196cafc44179bb230e45ef841718490f7e6ec8d631a960f7c6ae454985022f2a291c281176d01563b7878900a911666ec845905022f0222cd5d511fa0a048a68eed179110662528bf4882f28542d543df9dda463caea434580e21442195c3e308650bd602e834884d32fdc1428bfd0b120eac24a9618849306d40a2823580ee040602e8458804b05fc197802504d6168c00a8101033107ee0e9928c820332b439a8cfb0d4e0de41cc824d0f3608bc94686d5008103ee18e81c0804b00942d180fa804b09ac1978c9b065e09ac1bc94eb020205fc4aa80152a6e0bd4012410182fe0cbc67d823504d503ee00a819881e316246164025985a105c5e14015802a0cbc1358581166a06541a7880f2ac60092009c01f0026049a012c80f2ac2589419186671416527c3d7842d0a610056197826b0b0205fc8cc8eb10c1e065405680fb002a03d40ad87b90a92148c06182492a3a0ddc12f834904d2018c0fd83452c0e033c053832f0b02056c13587b92c4a326c279879b22c6009484989012a620404424848701e210cc0b48c0683f70ddc0fd423586f6071a0bfc26b10160cba07dc32f002a03d41358195068a1604405962b2ac65104056846907bd01f611589f6802b09ac00a816b065e202cab191830a9100561358195068a0cbc00a833706f60e5405683df0832151a012c58d0b5500561358195068a0cbc2b8854d0b02056c3dc880b2c4a384cb15812b06563ac434d8025024e00540bf8235091a0d242989093063201f2012c02501f619322a6c26b068a0654197858103f615322b8c345065e09ac2c081fb04ae06542a6c58f07bf0f7cb03854d0ae10f7e646855f07bd163e6f38de51aee52e464945718ae216ac2af8dde8a9b23ec8a483f5178501f603e896505f907ee2ce81fa868b063c135c54d092e0d1207fc0ff04d516162af851f075e169c6f7844e868b16141a28bf88b1b15742af8dd68b0b06841978daf0a9915c62528c128ad302f401743df87be32622b3c2af2bce03d22a6c54d17f11596072806285eb158c2af8c6284eb0e0c0ad822b09d61ee41c680e51c8a0cfc17987e104ea013c0ee82f50e7e1ab430a45558d5a1a7402045538abe008a2a6c2991851152eab490e082e30d2c0b843858dca1b6c1c286670ff63e743f68763016915262a48cab052234122a4c2970512351a2a3c5251af20a4468a4525850a09ec6a345238a4632fc14b8d788a470a1413f8d04898f476c8c884c68a430d540b3451b87ea452447d858b1d0d141e2eb85e488d71a04a1c42e388d64b620d2c1a505c511863dd85a102ee129c22f838708c1134644184d0897312e4268449b8ac216ac8c793e2889b1e1c33082dd21c110ae2c5883507e90cbe615832f093610ac2478c128857141c5bd856b06a20a345d6828117860a64614842b185a16441498b9529262fa49dc9465265e1c8434088131ace199c5eb870d060a1132283c28d175a0a045e1819116be54eca448c2889e31b2c49684d2897f17f4398893d097d13ae3de91dc88d7248c2694005800a11aa008c0050021069600281a489bb001441044d3800a232a268c00511dd132e00292c0897f001446644b9800a209a24dc32f17f212e425f849b185206545af84cb032a2d7c0c98b7b2a720b4c61644cb91e62eb225fc4b917f20cbc60984bf032a10ac5af8c2d03262deca9c85ad175912fe6098c29097e0cbc0ca8bf8897f54ec5af44b997f20cbc25f848f178606545af8c130972476c42a9149053a479c61644bf98520a145e144b983262dea236c7390e8e074a207c7fd23410cbe207832f17f20a646148281178652241a2c28d1759061e1bf9357030e07e42aa834524c5115634980b112b2256c46a88d720aa1142153c22b07060574a4391f1290602041388455022a4dc415385512b51118e9ae82a5062a4f349ec83b9040e068ca88445d818651420c3c1f9030e11662219262889b1afca19440f881e309a20ac29f276d103e1978c2b089a103c20a8803185223cc8d58bac881f1134615832f185a16242078c29082a158447985ab003a2eb2226c44d17860a741428c28889b30ac1978561178630b42078417804630a2207c379081e10560c78b5e881f102c5eb84d70922304a206c35708e1102e40a8938865f0cbc0cf43a3800a0d6c1b985610b563ca447d88fd10ba4534737960f0f9a1c4431085fd0d0e242a1cec2a51cd50cbe197839d185a5104614829717290e76197829d18590cbe613832f0b120e8c1ce822b06ee30ac2b08b7b026e47021cec39d0ac20f7c5e194b918510f7e640802319290e8e1978199074608ac1bb802908162dec09b88fb07bd102e01483770456325c6ee813711f612921d1c3a316f62f0c8f3914911f612441efc4c718250e8e64b8d7b23ce452447d84a5092237721d0c24b073f05ac595432f984e0cbc2c48c2b175a0c44614439d992e35eca5c8de8865f0cbc40a9563069f2eb41448b94865f2eb413d8bc2865b160459a42e190c62194411889105c1071e2ce81c685b71fd467d81c78fde1d8c0e340ff81fe0b6a17fc7f928ad0bbe07f812905de0b6e03c815080030c7c00042d99116227a169c8052341095e2c086b122da10ec1ef80c324b6134c237423986e61edc0ac914910ba0b6c44c41b98456106209ac8fb1d0d) (q (ReplayFast.packedGroup 6 0x1442006c053001a030c09185a3033e166c17d935d06820afa091c00d00a64d742d1819f05f606d202ac74322d9014e2d1819f001a0bec02a8053024605ac05b80bd005e06d40e283350b460fa416b8511059a1e1416342d78a5a415c22e412380a6168c0cf800d0b360b5c0b9853f09fa1534091847b0a2915362cd82be89fb0b5c0b9853f0b46067c00680530b36143423d859b02e614fc287850d0a82063419a8337014a13f41f4820889fb52d43c282cc88db1dfc3c582ca88bb163424e42d78b46067c00682fb023206d416b42c382b61d1c16193d10d650b5e2d1819f0b36014c15fc18d042f0cdc1254053842e13f42d1819f0306003429680530b96127423686fd2759014e2d1800d033e060c029421780aa168c006819f05f605140c2818305e20afc02981730a820f7c12c82fb03060bc40b9854107be14fc63681850b36085c2e58ecd080611b42a6849505ad100e3758c3f04a1085e0b9854318da056c1f39483067a0b343a3821687bf051403b805d0149014e08c805285e302dc2e042bf8b0258a434e86ad098631b42aa87430f72056c07a8119040e017405282bf25c618c43d64055a7120032010c5610abe3062006c5a3033e05d40b18021231a117402a85a3033e00342bf859b02b613f427f84592ae90156006925b018615fc2d1819f02b6100c178800d24b6030c2bf80210b46067c0ba815b02c6051c09f8055068247548c6804907be16cc12c8d59087616fc23780091d121a0409c8f251ba916ce5f8830517bd0bc6006823582b60ca2029c145027e08d2006c0210b46067c00682f100a6145c29988fd229a30e45ef85499dda3092243c1b50956121cb02445d9c8a1522029c5a3033e014c722816302ea00842a4918c883314fc25588b280a7058c2d1819f02ea008400682f1231a051c0c1841908ba16fc029809304b2356424e86670b661a040f887af06063c9461c40538b46067c0068183083202f42e181730a7e16fc178845d02c605d4010918d0b3603cc029921b1d9a02d41294053817a4c2402986671f820a4c6804053817a1e9c72880528b87168c0cf800d0b7e0024178845d0042056c0b691f50b6a3a2409c8c0e8b7f060c20c80bd030a04fc0a3859b02b60f8c24a921b055e4f4426785b702e6172c29f85431d9a49022dbd1d5009210ca267c6550cbe010222ec5a3033e00340c1841910361c242d94327ac2a3f02178c5a31b5e2a9c2c085a3033e0034178832704c610fe1f3876f0a210c9e2cd832707d20f9c21783c90a1e171425485552bc21cfc02080bd04a110be3b2877f0b850bc62d1819f001a013c6d78581027e05142e285c905e2098c1f3849d0caa45aa178c5a3033e04fc00681450b8a17240278daf0b3603cc1f1843324361e4c32a85c2801b1f8429484c5001a056c09f8145030a060c03b82f100ba02dca6343ed894607c498643278a22486c3bf876f0b8500862d1819f0b36056c010857f0186496c12b843b0922206c1f68e45080610bc25583270ab110be28b83290876049c8ea804908de123434086af0d3e14cc00488fd0ab210c4261914d09521d44020842f0f4a195c31981ed018e10fc6738ced1dda332a21fd32f0532342a217c7a906060fac8be842e87d70fac399442f8b4610bc14282991ab5100e21d859b080612ac2ac83a70011100e2cd8403065210ec8ea846f08f61abc34f84c30a21100e194843b091a00242ac84a90956475423786af0d3e01041f394d90c6a14421f6c3290876166c09f8183024e4754246804908de002474486af09f21564a6c813909521afc0ee917d1e5215842ae8dc687bf117440d43b18cf606fa1afc4a303fa130c1e0963a868305140c1807704d301749444055a4b6067c02a86b1018615fc09f91d5281901568b687b924b615fc2cd815b09461f842678559087e10f403b806500b20fb4201402184d215842af8c1900aa14a4010426980aa1f842d1819f04d204fc124426980aa1f842bd84a30b46067c2cd815b04d2063419a833b06be1564221834107d200bc03281028683128c2cd84030a2a145c3a98e0684d301543f0857b0946168c0cf859b02b6391406d80e1036a019408183410b7e0ec424387530806145ca828bba80ab57a42d1819f00aa09a40c185b707bd10660a2813f00ba10622e5c59b0916536c22181730b8302f403b45b78456096420c44598aa2189400442698b46067c722805504d2168c0cf8e4500aa11622c7c28105322f1a1efc45904d30f7c5e7826917fd106609f8077024e02dc0b9854101490966115948280ab168c0cf859b02b61ee42c0804f1b5e015409f81450b8a02f42e482530d5a1a74744849d0b9614b412c40559b5e168c0cf859b00aa4d5c1af95250b1216dc20c88fb10ba1f942c787e28b6f16dc26d959080ab36bc2d1819f0b02166c0ad8055095212ac0da80bd01ea27dc11782530d5a170202ac7b9090e156428683b1088201522e5c5cb008117062e080408b972a9c90d45c9817a012407a45c787da075432045c5824e00bc05b80f48b871554af045c18b461dbc1f38aa70a2116fe24385b684a308bc128447588ea156222cc4590a4516ee254871e8b6f581428a85170ea62aaa2d9c0bd04a5169e1a59546801b128c00696048ad302dc2b445a5855602122cac5972c0a49bc285458f8ea61afc992458d98da) (ReplayFast.packedGroup 6 0x4f3c9e884c300820f9c22c8349045a017400387950591001e1f38597087e001c0368079091a53647e0862d043a3f7cb0a40718b462a9c006818f00064e246ec831f0002016c2d18071017a02dc0b5939307a212741f1807d0ea61dcc3bf8787098608f4219844100d635f435f8325085659045e5407d87c600340c7800327123764000805b00e649b47a084ab2b2204b42b486bf02920c9421588c9179501ce92a807307d21442038c00d072a000c18f824b04a651fc16192a280a72e1c2158b688007000c06191830006496c2bf80c3001a063c03e815b00b6165c21d8329002601c424680090ab2115c254940d0d3e0afc97583e72a9e122c8da94a90852014c2e840719cf256e4093400380fa000c03885a3154d01c6006954f031e558ca8e83770456056c27b87850f1e092c0b7816b01164564038408ba4e24b82038c0f307c610cc8b1824c800701f4006954f0b462a9c2cb807d02b6003403883990676000c251857b098a156421284410985000e03e800d00e20e6419d83370b9e056c02d80a3017a05bc0b581ff000651dc0a081ed01164d241f4806b03a2564461f824c800702f40068399066a173c02d85a300060aec9fb8569010e127215dc76f00da0234335935e800737641118753000619ac5ba9641181d07fe2cb87ab0f5e100c30593410ea24a840d940a391020032038c59702b601c4251857b098a4c343c281fe80e300341919323072601f42e7815b00b6050405180bd05761e3c0c092e1269201c403585d70bb2074215dc00d00b60c8c0a0932305764d247a08092857706043cd827f052e0aec25a8d510e523602051c00d00b601f42e7832302824c8c1c9815b014605cc009957f236a150c3c781808a873d0407941419bb20502201c7ab0f5e506438a95448147003402d85a30a7e15042a185db0ede1d942018d7d1cf22534157960506920fa405145db8b4649b424e45d1818e05062f18b8680fb00340a08397072a15fc061818f02b6016c2cb843b065201f42ed85d1045645c437385e789d60afa2edc77302b610ec2cb925b0afe12342ed800909f227dca5581b28ba31dcc92f92a10ea2094431b862d0c7211643d684f925cd094695086eb057e094203ec14124b601f40068141031e496c0ad8329002646d42ed8397072a016c92f92a1227e4f44a5486eb098618b47a092eb1fbe08840638b87085617422edd25b0186056c19480130876165c2bf848d037e002422b8559281a27dc25486af057e028c26183a88ba3003402d8329002646d492f92a1227e4f44a5486eb098618b47a092eb1fbe088463c850f850a2e1a27bc5510b2e49b428780090691105e2c48b82864b0c945c14141801a05041bb84f71bb208ac2e7805b0ba2162c2d588fb026e105a2e8c00d00b62e0c2c485d08aa3154438e83488ba32dfc5c08b77081a2dba192c5891e5227bc1928bed190e11c4645414189ee0502052c02f0ad20292286c5610abe35ba27bc57b0a52128c0ad8597098a4c343bf81ffa3ee13620eac5150f1214320e8c3a709ee58120a0c1d5001a17440a08b870ee60e5c2f381d103fe024cabf953100de4e649368569290905062cb800d03aa168c0a044b59ae612d46ba8d6b081a353a2ebc01f00da01c428884c30e364f421a2c08d00da0d120eac00d0ba2173c0ad85a303aa175c5c345d9a4be56422ebc397072a175c2ed914103fd175e2cb864f0f3e1e4c3c3850f27a216ec267849c83ab00341cb85a30bb2176c0ea45d19bb2173c006805b085637642e88b832baa008c47e8c8513ea327a0e8c9610f3e18cc99b92e482830e5c2f3877302b607442eb85e9011a0f8c7a08459028117a6044849c8baf175c4f641418282017417945e78ee64ca4973824b029205042b445e5a9c61eb22f1cb990bc3008c5ce450f8e3a142c28783e9236d07569af949f0446177c2e985dd03aa1d4435987ad26d6094a2edd19d0f3e1e1c31995850a21176610d85d78cd612722e8c4b50b5623ec8a483f51922008c64745cf831e00322e6c65d0435172e2c485c98ac6147c72441f386ba258c0f989668b8b1d0c16444fd86a213f21d8c0dd04290d7e2ad859b02ba14b46348c65094653d41d8835f1cc207f22e1c5292b020d7e294876f06bd17066d58de32a8231c22ccc80712a9152e3fd8a54805708ac01544838bea3d6a0e9c6a719f632b439a821503a6194438643df898247021e4c1b502450f160af94ce86830d04287940d09520afa006c00d2b4d09a61e28614824709a405d802e801b00343b584c5024509262c58924824700341e483df024609242d192690a9509263b585990b460924281819f0f76056c870848323950926934876b0b32486c285824901861272124c0f9033e0e1c87082490dc6014424e82bf28710f7e00683c9024649a42d183df0a97496c24e43df879200340b581230b46067c27a92690ed6168c52a90e10dc6094c125833d23860afc24e41238b460f8c0cf852d0ed616641c38122879300343b585a3033e0e1c2a54123828e0bc41e4815b0a164b8c29f817303060f7c08c921b0b6e0abc0914249849207122dfc29917d916361428bfc885f16043b7842f04c515362e4934889fb0d9c47d93b5120d1176332867e868314fc9bf42d787a210ca15fc6af0d3e0102134c269005d048e9e884ce80a706040f687a50f1e))) (q (ReplayFast.packedGroup 6 0x2e6a01cc7bb096100360118c20800700342d18003009600e411595632a9e53c40cc40398096000c00685a3038200e4296804b009a25543ce8cad01e5013600685a30096000c0e080390a5a0034191831f0a52145c02d81148073003402580ed0006168c0cc804b00da074c006804d2a9e0c8ca3b8003063e2554b12805b0b4612741f18f4125c6060c6be86bf18c200e414b827f03be35b46c184d7189d00e68cd8039018d01363b2804c80db012c00680ed00da1254036807f0cb619443c7879b042a16ec19e844880ff003419180930096553ca3b831f00da000c2d180b701ba0524ab9870d033201fc0b741498d3205220b7c15d01ba165c36786fd08f207f4593921b076205bc1e38614829307c40fe87a6816f0034191809300960c7c191805b016e553c1919477030101b6025800d00da03b62d18003038101b600185a30332012c006954f064651dc076848d000601b2076c04b001a0de419185a3093a024c03f80ed0b2e120423d8183037e486c21f91f30a220afc02083c90f0a1e3c13440ed8b2e063409f83c9018201f2071c7bd057e2c9a046c53f0a7a3b32029d48b24f20b5a026c76f0f0a15543ea404b80060034025804d2c42014ca93953680a70ddc115852d00a649c496f918280a71e7c4f6404d8006012cb10804d001a0de42cd804b0f3e1e8c3c4852d0a52145c40588150006016c2d1805303da023404980e3036a12ac07640e39aae1a04071859b0a6623f442b914d03ce145425482bf0c8257340e18297050a05220e1cc69038607846e941e787ce0afc636811481db11ec0ea40e385aa3f7c2878b98811b003402587a30006014c070804d0f3e1e5429685290a2e202c40a805b01c602344f640e38182355c0f486810a6623f442b914d01c6078414280ec83c331a40e18de10b82369c2e58c6e8387394c3e6835718ad014e026843b001a0de42cd815d009614b4004818d09f211942338252809b012c29681e08097000c2d1819900a60394006805306ee166c0c68e1f045605740008551249a1afc1cb80031016012c1af805b24da092c3bf94c3009a070c5ef89ef1799077e6c689ef1b51014e0258053001a000c246880b102a01b602d806d052e09fc6b68c4f1b06131c6c04123898e30d2063c9ef196d014e02580030b46031c0f680530ee63d02029c5a3001a014c04381ed0cd60c8c0ef821a818f012c335800d0646202c40a80030b46031c02980870112079ca4e91b903be1eb42ef85d30bba537c091946901f2149c3a841e7801a012c3358323043505be1bc9357027e0abc17a40c79c3e0662029c66b03e9012e00680530096002400185a3235208ac0948e3b033205bc17994f080e7218c8a48857229a23ec0f3405380e6012c006880b0006168c04981e108f6165c90d80c703da47cc21f8511057e1e1ca6282531fbe03040da805283db060c0cc40c7872e0032036cc6500da17845c3407380960024006881500b607842cb843b018e01cca6c94030c6238dc129824d0182119c1e2805c818f003400181e100960e5c0498009001a168c71d819902de0f7470f8145027e51dc0918fdf01820c9a039d25f0821014e063805280db310467e8d0d098e342a025c00d0006168c02591a9045637fc92683770002002471d81990aa2166ca6182ce80970784039804b00d901ae1ca8348809701aca60808d0b3603040258d570d3e1abc0c181fe80db01cc0f0806d0f261e1c32b81ed01820d120f6c25304960afc19e85ba80db01cc0f0800d0006168c0f6880b00da05ba0ffc43f09860d020b7c199072a36ca036c32300da16d40468d570436092c357924f28fe06642cd95ed02de128c2f2407383c2003400185a303fe27b43c386610cae085c02082bf045e06fc6ab824f091202ec03980770a21085e2548199030649aa0ffc1e1001a0c8c40a800300b6168c0ff865703da165c128819929b257b410c41ed818207b20ffc00d03eb0c8c11141ed817606641ca802c83d34a8c12541e18b46003440a849c83bf4674928851082df166c92795ed0a15000e0068003101658944aa8eb10b02013ca03842f0e6a098c34e816f0a5a133c8c083e508661534288416f801a000c40589551b5e03ca0a0c3232b0501c65c1842b179500e61b88038800700340018815092a01c418f840b066e0e82038c003001a2054005818f00b601c4a8e8399066e0cec0b7814103d2024c0e884491fbd07468ce93f52786077c0f0947882df056c25185290af64db44fb845a828312440a0403980723ca20a4ccbd198a3bb465a41419bb202dc333948307960524046806f0b9a050428b80ed2b322e045b78b8307762de20a4c66707fa08848ce81410a2e0fac07141418e2619c208ac0b704fe03b65e08bb717960eec5e440e397a2303c60683bb180902de5c48b93173a2e6cb0a83ba80e30034191859700062054005818f02b6002405b807104560ddc36e83490aa2493400d80e325764ba48db8514816f12442cb815b0a5215ec26283ed26da1e3c051c4730e1901f603e8fcb01de408a038c00309223764006832300164c8c40a8093031e014c1cd807080fb03b40758fc280e301c480a81f521bd01c613f80079782147c5de40038006003418f8007073e000c0068007042e24e2003c597001a000c18f938918da056c03880c324b64d741ca8115262e) (q (ReplayFast.packedGroup 6 0x55ea05bc04d00b6306c2c48b5b000650845d4406990164f6a01bc03706ee01340018e6300d22ea2044c55d1c0501a61448b9080a72ea4a108b5a809b013401b85a300a6152c0444053809a05d4034805302c602dc146918c816f013401b8053031e01a4a9380b7016203942af85a3051a12945fe8be101ce23f2029c069016e02c42af81c1186e2d9c347942100a63a120e0c069006e0134a9380b7016203942af85a30b121294a1088fd16c62d54073c8d10d1e07a44f74069816e013401b952701ca000c2af85a317622e8c5da89ef0b12129435f88fd1afa23448a684350a8201a40c78299174901a6001855f0b4606845a780692c5602bc9d740b7806e013407280e7016e063c14680b103be2ffc144807505ea2e3205bc037009a039c05881df01ca000c2d180cb0342543405b880f2bd60c9205bc07d016e08440e040e78dba549c072800317462ed42c484a5120e20cc073818f174a169c1498ba1170a0c8412740e78032125400185a3034211dc07340898b36391410591ed0dd203946be813f028a142427f8505093a1104221802f06720224259940081130efc044866308650cee2cd80e507ce122a127c38304e250b419e94b50059014e127885a809b014c0268b7300060a345b5404d80b6014c5c1858900062dac026805300062dac1488b7e809b50845a5815b0162157c24d8b81101e501c2d5868111fa2344228844f086a01345bc83af092a2dd2029c5a3033e016c029432789362e6a073c0e7169d0b5e5d88e8516c503ce61a932f17f9014e029800301e6078661b8291176903ce029858b0abe168c2d582d711f501a619280f280a7249c2c5855f006e168c1bb8477102a553c731832708fa0664a8e8581280e01d402784f30d4219443b780530b56024c47d806907ce0782193c0030b160c9c001858b0abe00dc19d85ab093623ec5ee8bef06a6340a19dcbb317422e8c25283571a0623ea193cc3909362ed2192c55f0b56126c47e95b316c90c3e18e951c85eb1b5ca7c42f39c260662176d0290e7e1cd40bd913f0acd0b6e02d819e85af06f424e42d5a7be03d2167c31527010b0e1e2802e84b7157c46b88a127cd083e28f83aa831b4644715405387ca014c28840e797422eac2e48ba680b319944f94037806e2efc01b818d041e156c2b1855d00422d6c608825b031e128c60d8b7700b2039c28b859481cf479c8a480e6841f00dc0c682c3182e008c10742c3806e000c5d4818d053a306c15d8b5b0856063c5bb42bb8b12508212ec4bb1fe5083e02d8c1a83d31afc22884351af9077e2af81e883a3063c5c04037800600dc2af818d041e016c0e88d8503be115468c424f91aa4e920e8c0370006083c25288fd229a0742107c003031a016c10a855f006e06342158003094a23f442b820f031e07c2107c20f04f62d3a107d5bb11e907c613d8b6a83bf36149f18d1883a32f249f18b9e837b0f8c0bc416f97024f8c5b54141a8d200ba079cb4f09ca2eca077cbb127c630d2052c68b0d1e2eca038c80f0e8624e418f95f0806f0294038818d2c4a00dc0f8800706e2145c079880f0abe380c79487530d7e03bc03a814102dd03be0c680f3006e01c4b128007269a0de4731827f2c2900de0c680f300e200dc03a86d501de05be32883e702de326c0e840ef80ea1dbc3288a0b0b8e13ea01bc1df031a029407980030a6623f442b880f019603bc01b90352c420de47318003006e168caa781c1041e07448cd81bd205903be038818d01e6077c2af934d06f2398c04980030196203c1b893c12a9e074412e902d01de3f9a0efc18d014a03cc001853311fa215c2af81df031e01d45b68bcb0ede14cc47d885d06e656bc12493f3025a033c35f83a880d3165c0bc8ea307ce12a403441f1981e147c61240f380e203ca02cc7b9049e110c2bc815b01f60f9c1f4805903e1083e62e8e851a5d01c624a852d07c6165c90d818d1016589405287b90576000c03882c302b6083a038c55f00e10aee0c680a5031e000c15d82c38b12157c2d588fd10ae0b0c01181de85872d8ca108bb08577157c01b8b67176a503ca10885b0a722354228868f186d083e7098581280e3ac4814820f07f20ffc2ac95b924a610620bcc85d2292165ca09951902f239ba134c5ab11f645242cb94132c8254640bcc54f02f1094e2158b7e84a309ec5d8421584f62ed2052c05b0319017602e80a483af161c10a41c38386075a127c15b1b15091e0ae8460848b167416d422f8a32091a116c7bd08bd00960018024843308ac6ff41b38b2e06ca10bc35d061d08562ae83a4841f01d417641ff8ac20d4401341f58d164cba0f8c065048907ae1da83b3097107a624d93e30d2614e499841e784f62e920f0c3eb181d077e5cf8e8516a106360ef80030319077e001958c83af075c6b082911a21075e142827b1a71074e63687470081070e14c8281051a345a0dfd58d031b2e940aac27b177500e62a8803880ff00cc03f92328147125406e85970a52128c0ad857b0fc2124407d81fd09aa13640aa91e5079e183405184c88303437c0f590c081f71efca8040ed81da03ea0b7c76f0c810526740824c822b083c10090c2811708ac045824a81db0c7491a83a0818f0dd427540b7a8ce01f204fc12903ae027a03fc68126e901b60eb8128809b1ee42bc936c80972d345c88b992a76) (ReplayFast.packedGroup 6 0x558ca8e8beb0606022c14f82e5184e2e5c5ec8c310456305436e8019092a48a460f8c090292177c2e98729075e020c3a88ffc8097001400d8bc5009620540c789e12995012e60a804b186215ac3da8bc5000a006c0198b7d02b20dbc0ed80d517b20d5c14e8c3323ce218c4328857229a22448ed8b61102a553c5f5829f1046089403f80a3183e1ca41ea87ce80ff2fac5be836f184e4ad43ad93e904c20b9a025cbc5000a006c019832d101e2ce45b08cad183e1c84025837907320c0c0ed8bd9230a0a7c5f595612995012e19681988067006c0028ad3175e0ddc73194fc800b305400d8bfb0066012c5f5950728be082c6188c33000a52245be400586a215ac11b89c127724cbca3286852a660d4412a83050b4e0ad445181bb229208e41b08e6901361d64114800480af0d34b05404b80662fec00d819f2912050c5cb8287175d00cea3e8bfa8037012c00d8033101602b2019c01b185e0a645fd401b809600cc05e801b032a01fc60b8b63178e015c61b93ef0d0220440c98b7f23ce02bc431885711a20ae45ed85351842511406b407f832a02f400d8057052a589403f8bbf18362d6c5e98c112a8221548a491e7039101feb128195052a02f400d93ef0d02124c1428b51177a2edc5e080af075e4ce415c401b9f6a4fbc30788110ae61ee41bb822b2a3a01fc042825f032a0b040ee801b055e04ec8c140bd817a2ec40c8810f84f62f1a05ed3ef1f6a183c35b86750322065405e82952c4a025402b80cb03ea06745cf8bb5169e2e845d586c5021e409a0ced625052a4fbc3408493033a09f45db8bc126ce2ef20cec27d16a106469f790291f6a183c35b86750cf22044ab18377193648a205ecba904fa2efa019c033017a2ec41468bfc82730a345d840d78926302a05ec299070900ce05e8033178e0a045fe40bd817a00cc1bf8bfc817b012c2b9803317fa0a5440493c90e822f6c13187211842073c32b80bd16c608aca4185731012098c249819c817b035c5f6831b043500ce2de804b0066124c0759409009e15cc131820d045616e44fb80f5017a06440ce809302710836373863f08f609ba0cec6e70cae073c0ce82b6832f08ac1be85a483230a645f94119abee05a41064033809603ac0cb857323321a0401987d70c1e1ee4115838304be1592075c28500bb163c5dd404b809630bca8f80eb009630c460a8c2f00ba06440ed8bd92ae2254408c8c33031e0e545be94b9178a0a5e11581368323012c6188c15185e54ec5b0411981d61ffc02e40eb815a012e02e80eb0096046460b8ba90d1a30740c8411980ba012c2ea80eb0b7a046212ccbb50b5a2d9a0fac0b1015e2d3a08cc119176216b40ca8b6282331a2c0ca80cb207202c4a9d8b4e809703ac02581190393064c5bb4119982e04644028c1b29722efca9c8191832a2d6a08cc195182e2d6c08c8c1b2a7252e45df4119982e46841428bbe8097012c075819516c6476c42a91490232064c5bf4119823230dca9c91e7178d04661a3880523422f1c9ac876b1851012e02580eb032a54ec079c28516a1012e075804b071654ec47b404b84560ddc07580f32a7204dc4a89571009606542428b52809703ac1bb822b01e604dc4a895712a7254740ca8b53063a0a5c02540f381d603cc402953b032a2d9a079c195234254ec5b340eb8b7a30640758bb3016230d405285d5039240e2075cc3500ce306461a80eb1872064c0ca8b8116ca15b4057822b2a3a0ddc09b88550a422f7418e8297173503ae61a82d300cf0a145e4405d80ce4b3402e80670532103c1408bc680cf01745fd8bfd081e0a145dd405d868a03cc1a180f30682058c0c88bfb06be23dc1c28bf517c207d4a5c8bbb0d1615ac1c6805d119e2544ab887c7179e1c8408c896710ce39a4075844f075a019c5fb83af09262fca08cc5930aea39bc9f987530d7e13145fb849300122fcc1d7844f0896029c21a9631078a046410381b7280501762c9914910ba05e4a8c8e691cde0fa409680cf0ea614ac75194190956096402e435f82c623dc1af838585222e921afd4b91776524c14b8b8c83230a64079c341182e2ff4617838517da03cc0c88b7e81e730d45fe828d17620d442b593b9050203cc1af8bc6870b0a345d8819116fe0a045e3949306ff0a4c5cc43418682305c14c8bf486830dfc1a1829906810dfe5fe8c3516c60a0414680af178e2ec4622835f84560f521a2cc01053230da1a1c29917fd0d06a9d8b56867330ac192cc3929762fba0fad4bb17f230a42b58351277207d217ac561265d0bbe2c4941e85bf08c401742d5862a0e72122c379048904061bf815d04560402127c31525d9086616f80f484230e1c07f855684171fec36d83850d7a23aa04bc0970331080610090c0809b0a9402641cb900e14d20c3c0a7088e0b520a1c31b03964e1209ec25906860862080cf4d09d61a8c05a80812945038618a82a506fe489ca5a8143027a07e40da810081b71f842bd81870306038406d81b500ca4efa0f4c74309c500d601a838f00f2498416341df81ca0bbc722401b80363d340ec8554809b0c542e24037809a00dc5fa8003051a2ea20e0c37d02b60c54073c2a5016f48ac0f282c8806f00dc02685a3182e016c60d8589016e000c5d483111832202cb12818f1d62501c6088b770e7e1cd481483f90aba0dcc35b82490cea))))) (q (q (q (ReplayFast.packedGroup 6 0xbec19e823300e21cbc0e9808d01f20b1a046d40d041a02321acc17f0562010c1c18db3028a168c02381a1063e1e543cf82fb293205fc15880430b46011c0d0831f04450cd6020902b0dc10bee95194e685f30a949ec82f88403080480a42df85be539a17cc207058d05961ac856302c9084617c8b6483530cf4152821081ff0cf407f4071a0565422023c38305f64d740d195110059010e0218071011e00340d480470b46066419a800b068608bc47d914910ba0fd45b88e571705011e006808f00e2011c021401180220f6a1a3c51918210bce2c38c1b0582240c5da417d9f322fb2098cc0f29762f8a023c1a90b0e168c179804702620d1c47d822f06be39d41a285aa8263011c2c383f5064a45242b091c0808f2dfc5c080471705004647d88fd22924c9c42b817d1f5e275c5b38c39026204bc008435f984252e46124347a2924d621a2c5610ac62d921a1c25b16f1025e2d18096866b205418f948d066a0e62186c7bb0b3a4c0a17ac13306d50bae5f094bb18010b56610828f17550ade5fe8ba506222ffa15acbe52976306a12dcbe72976309211dce87182108e66098bad0b5a30aa038c043047608e4038832e847700940478525047308e411d423f85de059211cc043011e09ec11f85a31c76016c01b8329085615842ae82392972378a11fc069006d08ee047800d04f60a145bf407386ba01ca11cc5610aba37820ffc4c110a907ee16a800e81430d941a8858b02b215843da8519045e07fcad788fb11fa0a1c099812f229a0c34ad282f5112a1c8c11d80a0831b162c2b0803d0b5223ec47e823910ae08fc62340b38ac2162c24d837302b21ed428c84a1007a381c21393630d221a1c3aa875701a2134201fc0b3007d023e5db8043001a023c5b6829d179620540c68bc329762c7c5dc418d853a2f2c0388bc90b162624376800307462e7a047cb6d011e00dc5df8bc30b160c7c74388fb22923e645dc8375054a4c9c0d48bca811f01a45b6831f03522f2c5e485610b16063400196410b56021404788fa83530dec173408f86ea023a0c6cbc7173e0c445e440af8ac215746ba4043924e00360068bb7031a06a400681fb05d600dc5e58bc7177e010c5e4953b233d010e5e18e13008658945a88681056a02bc12d8967009a0ada175c06917922f2c5e385610b12063c5a888f30b562e7c47d88fd004a217416a82b685a7314c6278c4300623142034c57d00d107ee175818c835300340c682d3176d063600681a91775003600681a9031a2f3c14e81fa831b00340c681fb850a2f6a0c6c1a9001a2f3c1bc8815031a0e641a18cfb195a1cd43cd81fa831b06a40068bcf06865894b138037031e31845eb8ba116a62f542c3940f0a3206321a1c00d03522f3c0c7849117a62f745ef84c716a50d0647e822e865b158425b85ab0d0223f42a29438863b1234606431b88e22ea20aacc471ca6029c235400d801a0bac0aa4309975623cc61042f9969e09745b142eb870e0b9e18f87ff07310b5e16b8c1685b32d8ca128bb082ab00340d494730b1903866528ceb062233b2006c00d035203840c7828505a62d8a070c0e116ae518c2c640e185b22d5c5ff8c01008e2ff41b88bff0ac209ec1978155174a380c3a9875b01c22f8216cd18b031e2d941bc804708162d8a15dc51916b9093e2ae802283c33fcc5f641239cae2f82076cba51fe62ff2006c1a9001a03b40f08589006e048c01281f3a8422eb2091c5892842048c1b885631c061d6ca2e804d1745078609182d9098e0b4c5fa412386e200dc2b180231852048c701875b009a2fb2091c123182d03b601b85630b46306c6008c2d0b0e50842d58bb511fa215c8ed8c3900aa203c07681af84fe2e72006c1a9092207840068055850a30da006c56306e20aec0d7800d0afa07cc9e086c500aa2ec2006c3710b12158c197800d278254142d486c50eb623f461a82d517d906be15d83710ac606bc3a7853522da05fc12793c10d8a589469c424f8a3a093a0d7c4af06e216243db856302ae0cbc17393c12a0a16a436386c90d8a1d543ad88fd229a06bc1ae803d0f9640fc25f41af835e36d2173c32f0ac61474011848d181507ce2d180690535003628c800c83c30574194800303e607842be800305764f6c4058ba483e7000c0f98bb503e630e4172c8f3186d07ce00185630b120b9415d82e703e6137c5d842e78046350a172c563004630d216ccbff05a70de420542c18a32309215bce5717710ad65e0851917850abe7428bac852b091ca8b427b892200da131c75b1c0509863a4811d14d1097e28f824f891a2e9a0e4c74929dd06a60d4858f0392148c1c582298b46518c0d041c985022f220ddc57d27b506a60d4858f2aa60a045db8bcb05f223f48a695a50e42093a0d7c749049d06a62c781a905022ee20d4d4730ac20a045e585890b5623ec42e8e57004a56320d3c28d174106764b1885d05b10336066878721c103e607c9230832b10e426e41938b3606ba0c8c33d02930aa4031413b8fa20b2206bc8611f3103560d381a9113102f61ae835b169d028e1ab835d16a5026e18d84bc810b2ee43ad8bc280ff2d543ad8b5e809730340418b9a80672d341858b5280370d74175401997360c245f74005800a125c00d4005803600cc025948900360014019804b28be076c5ec837716fa552461988152a9e) (ReplayFast.packedGroup 6 0x384a72804d020630a45f680cb16fd040e01b9607010e00dc06480ff1d0e23ec42e828f01f22eb207fc037056a304a043c08716e50386158804300324d4c06fc31f296101a603485a30032067a065d4bb186d03261758bf8818b2f945d193e317dd02de0b78b76814b00dc5bd8c1318522eb40628c2a810f0a3c5b5407d806e304c1578b5e80e32ddc5a58e8516d501161be8313073100d61528034803301141588043003200040ae81610456168c0d0826129e1011603e8321062a006402281cb014a0ac402184771c4e01c203ec019008a0294158804308ee1d2403e95d12136569a03ec019008a0ac402184770b4601f415880431c8a0ac4021804508ee006405280370e92021a038c03704d6161c03840a589220112043c3830b4603fc92b81a080fb39d40d0406fabee04640b483e11c29011600c82b10086168c022806f006e00842ea832f0b0e16ac47d88fd10ba215c468807d0196014c16b81f5014a513c81c844f034212743ff83ad0a5e047c148833f01f101f60378045006e0cbc2c3818f056e01f4190808185320dfa03ec0192136546c01b832f0b0e00843a482b100860e0ca4695d129d208f40d4942d09b6007a037c15d00320ca415880431c8a03943a483830b4601bc08e8e7501fe0b32037c15d0652391407287490706068418f92ed00dd011600c82b10086168cb128e450b3e4c040d08389008a07a410c40798af205740c9406198c200dc2d4822f2b8630445ae85ad1755007e00f8bb4808f00dc11c8b5e803f306c24d8c3880330ac40218019008e050c190801f006e1b74722922d28d20542023c0190642011a00cc01f0562010c03084771c4e168c00c831500f20a9c0d04079806e0ac4021847704d60204043802100fa01e2043c2b1008611dc11440198562010c072801881032e141468b8c80fb161c2d588fb10ba0a1c0464079970a0a4c5d24019803e00dc158804300c211dc13580192362007c01b82b1008611dc13585871c4e168c11582310342518417c8071804216ac47d885d01f202341438327172100662c382b1008611dc71383830e421d1c3a18739004202042d5827111f623f4483822b046621748a6883303ca03e404695a5069a30e400c904c80c3007c01b8047062a0ac40218061294e3912030c2b10086039400f8037008e0c7c18a82b10086168c72294f10802454c11580c900c23f041518293053501863d1807c808f0ac402180e5003e00dc1588043008e0574722806100e2058415281f9289e3d5406540719c8a0e0c037c0ff0591018672283830e8e1ce40ee826f285a01e40a04047803e00dc158804307060574722840102c20a94164874300e21b840f2401f89220ac4021801f23420ac402185a30706007c0238061054a0e0c0ae846324560792030c315016d011e158804301be011c00a808706420c7c00f81bb01b2073c070806f0f4a0604030820080df007c0dd8087063e0c8406f82b10086011c00a80d901c24d74037914b02050366115957680df021c06f80d90562010ca888047002a4d74190831f003e06ec0e7821f01c2040c9cc806f03ed03862c380e105320a3465740d98562010c023801506420c7c00f81bb07061e74162925b039e01c406c4103822a1d9a06fc5a3010e0c7c0d040d9a26644dc86082430dea080c6574087803e0ac402185a302760c3c043822b226a092a043c13b003e06ec15880430b4604fc023857f26ba0364043866b0cae198429888bf0f561df415485072b120b2a043c13b0562010c09f935d01b20ee40d19511047a073400f80470b461ec42988087044103661588043027604fc023857f070605743a3873901b219ac32b8009008205ec21e859f04e5036639c8747003e06ec158804302760c3c09f8047002a073c9ae857f070605740a480d901be062c0c181a3040e084c0818209048248ac1a4854f02f6088ca84826704ca4b7c1f8817f0f5e0ba40c841cf8b460a6c28c82d4832344cc89b91272272120c86f417f8f06106c32041498e720ac40218047003e05243d7877d28b253e20a4c2b10086011c2d18531085a088a09fc2b10086007c09d830f2b4d04ee09d82b10086011c00f82b10086391415880430706060ca5380ff1eaa01f209dc2b100860e0c00f85a3016f0e640d0401f8562010c00f8315054a05741c180b682474fb432040f99746395c5da408d8246300200fc2b10086545415880430706168c04684e1003e14c407c818f0afe4d7440d87432c521aac09d8191028a052419083b9161e05ac09f8fc082930ac4021819101260b340b58fc0828b146428e8c04827f52cc722401f811a0ac402185a301f2063c9ae881b0e86007c09dc0d901be087a00fc5a3031e206c2bf96290d561d0c9ae84e10562010c1c19511003d03e604682b10086168c0d08001063e01a407c853311fa04ec07284e1070603fc722413b8422215ca138e6b176503e627085192b860c245ae401f81f21e8c19087a1043e007c9258e4527ae4a4207cc74302764a8c0a4408d8562010c072848d01f21e1c3c4877f0562010c0bf80470b460684034831f004a0e0c6d98145027e0234a4c89ec81f30ac402180e50b460ac4021817f008e0684034831f18da00941c18db3028a04fc1ac808d01f21eb432b8661066903e6034831f0f2601c410d81cf0dc2074a046d4e705be)) (q (ReplayFast.packedGroup 6 0x2d62087c10f176102760ac809c83172d3c5a88277169906062988fc082ff0c1c20a417d853e0c1c8c241199f3204cc0ac834b060a0a7c08c417b82ae1ed40ce4169806e30a40b4813e82df2fdc0508bfe82d310346154165977e2f1c2068bc882c32fd45dd855317f905465ad8b5116ce154c5b1414997862eec5e58071177101a66088069183105061aa88fd1f8a241a008c519002103ae37680ea827f00dc609413b8dce0cea02bc57700ad04d6af480048263057c0cb402b82ba00aa010c0210009010e1588042823f0da40d2411d8b220e8a08cc36905c102564fb8094822b057424341138b6e049a084c25704e9040e20f83cc81cf507c8ed40e18b5623f442b914d02aa006a06fd4211875032e8a4951907a613b40bc832e818b147c06240c98d820652062c0830c8a1022059c0b31b7902f62c5831108560e8a013c589004d02ce0508dc0814b147448088c711f6238427793b1080d028650a822e804f0d9c013409d853e0ccc7cc40478f6e14740234099a29221742d89518812313342d540719cae16bc2d340698a320eaa030c8fb11fa21748a680f91cae07845f7405782be129c1864047807a1a4401d403f83d6113a01ac4cf0f590066407951c8023157411784a12641003e1b382628003003c00c82b10086168c000819e801f003c1588043206e00fc00780350396015c73a80111836096461c4011801e00d401f81cb00ae39d4023801900c20c5415282b100860df401080372c0e12bc1b9801080c32ddc5c08b6b0b5a2d2a02bc00f007e072c158804308ee00d401b801900c2145c02b851d00d20ce407f80c9026201c45da8bf101ae4f8a038c45d001d01a605b8b8329022dc202bc03716f6304c6168c2b00ae2fe2030c035001e00fc0e58021006e0064b0380710b522e0c6168b2317e100fe00782b1008640dc01f404d97ca2d547428ba2807f00d400795e9006e0064158804308ee00fc5c18c01185a2ed40398c2506ca0284ad78c39026601345f8403f801e0ac40218477006a00dc00c96072bd2168c038829b008a00fca3195c3012200dc02280ff00d2015e5d6805717d100fe00c800f006a00dcaf48071008a0ac402184770b460a6cb03803f06fa0a9418a804d264e011c47d8060807f00dc02280ff00d22d7c5d6803f17d101c600782b1008611dc01a80370032581c2d488fb11fa21748a6807128c602dc1b995af1cde04b43a982cf0192031427e833880e300d401b80192c0e16a447e885711f62174158804300fa01c4a5d83732b5e39bc0968753059e2d5407f8e8501f102461be82a5062a4c9c8e0408796f614745ba4073858230b2034c519068501165bc851916f500ee0ac85a911f6452447e83732782381c7349519207e19bc310875509d2134c9b1809d087100d6248800e8063168c168400f80320ac40348031001e029401a803b182e2dfc5fe8bb101de16b4050895116c630848a48e7502f900ee00c80690062003c01a80a50b0e0adc1a8828f063500d661a8bb3051e2ffa007c069006200640078c1716fe2ec461a858b0935003e15880432a9a01a40188019014a161c01a803b001e00840398e75010e0dac022407380d200c400c80a50b0e00d401d82b100860ddc18f82f329760114152932711f608bc11d40458b0e0ad40488ba28077161c158804306ee30640228134806b2ddc5c0809116d5003e0348031001e305c5b18bb10b5a30d2007c019006201a4158804301be00dcb038035001e007a01acb771696044c5b540318032249c01a803100d200ec00a80730ac202645d880b3184239d417a8bec81670d6c4e4822f016623ec61b91492aaa05f204cc069006200d401d80730ac2005400c82b1008602f404380991f0a5534ade81310a3a56ba05ec2b100860ddc18f815b01cd02662b080872a9a0d0cade847e810f162c0998311174501ce00a82b100860ddc02288fb0a66570c28e8f851819011618f91491f322fbc1529555264e30e201dc031006a162c9ae80690562010c12a805b2712070401d89c9176230d41d18c36807756f402285610b1600ec2d588fd229a3fcc12f8baa807715842bf8533084e23ec47e80cf229a54447f98bb50876165c0bc848d07d200ea022c57f184630e45f7855d06e63ca4b20836b04921afc3a9812d019e10ec2cb8f412806544401dc009058500d600c8b7f0032021c00c8b7f00d20064158804317022dac188954d082d00c600c85a3033601a400c82b10086037c0188b7f17622d8c61a8c3706b607ec5f694bb031a30a428b8035039204140ff88ac806b168c24693a880630ac4021801901be01a401896070076003c0818bb4801f00d405e800f175a2d3ca5d81fb1745003e158804306ee3fcc3468951229a00f48a4885d001e546473784e71a062fa201ac2b10086006406f831f00d230ac5b28bb3064a0a94007803510ae0594022810508d900eeb038b8106222daa018c0690562010c00c80df068a00c42c580e1176a2d3c5d9898106e60d7406582ef020a12340b381c9174e00ec5d580730a3e042412484b71e5258bca8c80990d1219bc361872300be12e2070c0190062162c0708103862230e2070c58b06220d142c58b6501c2145c2468c0d0a3e0f7c61140e18b165092018cb8116d600c45c140df86ee0b9a065c56106ba08fa034c2b10086006406f8069006e) (q (ReplayFast.packedGroup 6 0x1c0ad80af0022021c047858b0dda015c067844509322f242b08357177a011c5cf4011800e02bc2d18025002252ec0cf800b1771033e1b9808f0a1a2efc5e484a501330d5c3db858b02b223ec47e885d013203548a687e50fc600f43e587570eaa02ce337872709e102be0038013124e002c28d849101fd00462488010813b4d340188421000d021e00a8085865200da018c0070062124401b832f010a03f40474085806e0214197403f8026158c2ae8c6a806300fc0188006807f00fc008805f0a36021409f405f811e2efc26b8b50807f00dc2c58159000e005409a80110f6e0dcc0428bbf178226242528519094201d47788f291c060924ad788fd26c6185c34086730eaa017c068812f11a223740c3803e810b04d428d83472b3100460098c1b0a362f2a003c00716fe02bc2c48087004a001c008808501be31f2042c0230ac62d2a008c087010a027400840878022001c0578b6d09c2137c4b388d70a66123404340af800e010a042c00700862db4011855d16f1010e0098b828023004c0038b8316da154c5bb400780862f1c05980430022021401280e9065e001c2c58013024608d416940078b16004c09182d30b160dcc057857f02b616ac47d8f290d7e0924067843b0b2e06f40bc94030012001c21883c5095a05cc9758fc081d3168c0cc80e9010a027400840e980220214059804301d20dcc2c585a30b56380c1248f2911f61d4c35f811f0331048ea108b9e823f4524a8c812d019e168c00a819f075204aa042c0b30f6e010c0478011088a162c0428bc90ac20d5c15085ab00771a2447d8099007502160a680b30086023c04280fd978202845e44085810a03a62ae8bc0810b13841b98e030532021464d8bba8167015c021c043297210ac2b08c35008652e4215814d0aba3082021c42b076e157402140a380262d9a04ec15b06520052021c0130b46010c0748c388087004c61240118b16056401b8043011e00443da87c10ac20d5c19785ab11f623f48a687cb0f9a1c9c392809d06e6380c7948099207e1884337803b09961034211409d811e004c6b8840d1b05004602b8bbf011e00dc26b8011002a3132008c4a511f64524a8c83730abe092406880d31e52380c310808f09ae1edc2c5815900261d5404c812f09d24d8c21b8bc9178e26240a882990b02058440596250fae2f0439081eb0021015e0098bca8087146c02194b9182d010e28d8c1b0027000404e8013034e015c02185a3251502760218013179d015e009800d0145004e04e80a328e6015c07b8012812b161c0508bab0622308203dc03704d6161c05080fc80af028ca3980950146114c009807b00ae00942b085870b56241c41985a70502059414c8bed027a0dfa04ac0a328e600942c380b3014203f400982b118420a0c04a8bc081fb30442068c208167028ca39807b8146114c00982991869004e009800300864ffc0df40138086028ca398bfd0146004c021826b0b0e114c087805701fa0c445d24057848e54542d0815b045a015c21d857b070e030c06d87e108de252c1e481c50d5e1a7c15f807b024a0b740914095a4b608ac04a40138086028c2d1829b04d6114c2c382b128e602cc087801301fa02841888d3481fb010c2298bfe802715fc0ad830d24b6030c00980fd07924fac02490e1091a12040c0410f97ea10345ff410d90ae0d0207bc299027103ce5ab82b917e9028e0218926813b010cad3409780022f745d08bdb11e6063c5a9406780022f745d08bdb03562dba021d54d0085016e11591712466179a021c04300ce0bfc02d829d01e62d8a033c0970085016e02187f9053a0dec0b1805b2c4a4d3c29d94951bee252c12281c701ee1cfc08787d50d02062c2a340438086063c04e8003065e161c021800d0562168414e837b068a04cc3ff94952882078c3a980670146071c2f985ab081a028428988fd0d021a0c42b810d16a205945e0816708760f042bb93a6821b0ac405185870b56028447d88fd111a04345a6817f16a904368a687cb0e4a1c8442b95352c3e059c082810d020e0acc05380a9023e2f9414a8be682670a74a20818c80870274001832f0b0e010c5b68bc90ac216ac47d87ff22923e649cd8bb8808702749a68003065e161c0ad8043053a1eec099814f076e2dbc050840d06ae2de45bb85130af6496c06186810b3a10ec17b414f8ac2094a099c09d00060cbc5c093590856452401088fb080a0c7204ec09d031e0a74099814f178e2d444798b9e829f02740068133029e16840ae87bb02a62d3cab7953b17562ea4123832902ee0cbc2c3832c82a70274006813304fa053e00080a3053a2ec45b18157044e1ed414e942710aa4e343ff949517d904ce14e8c3501af0a445d9409d8ffe4e6c02d8001053a04cc04e8ba117ba2dbc5ed8bd701ae2f3204ec14f053a02745c08b6b16fe2dec1ab868d0b0e144a04ec3b7013904ce5e38b6d17922ee45e18b9f01af035c7f9409d86de2ecc6158bef044e0d4c0998ed5013902c65fa8bf70162161424a8bf2809f1c840278037002a0d4c4448191020a03d40a98495041a01bc1448b8e8323075c15e829f17cd03c62c380f081f7503caa08d4481bb05742bb80fb01ba128c29485c303fa0c020c6cbc704fe2e620c5c58703160a145cf8bc10a3250920c5cb5b03162d3c5ae80b1064608742c287b1085a) (ReplayFast.packedGroup 6 0x23f48a68037002a000400c8023006a0a6403d8c34806b2f745ed8fcd17a500660078021002216242d588fb006e0054003837d003200d402ac09700cd00d601085ab11fa4534034809501ae03ba00cc00f0022001c115818f026e00040438b80801f003c2488007001e06e407b8018801f00640088007006e005401a805528be108409a800f051a2e8a02ac019006a001ca2f8143009f0a341498b84806b00dc00a80190022000401a804f0abe2f4c0388be4809f0d9c701875b0b7d00d600c80f700b200641c58926803300d424880350b0200442c48001000e004c01b801500aa517c40780191d620c0c03a84212ac60c64279879b026a16ac47d88fd10ba395c07c804f1799015601a80110b12001ca2f8ef108422e9434080b0808b0a245c64035800e00d40dc804517fa2ec4405956305122e62022c007006a06e42c087b9002200040ad804500aa0e0c0c78bcf17c22e941b6835300ae005403c8bf70aba380c79487530d7e10ec0728e450276533420981b280af00045e78be1053e0db43dc87b7002602343ad896312ce380c46b85370aba1014299882317ee2fcc28b82250e820ef402b4055808a00d400885890002001c49396251016558c0958055179a2dbc5ea94bb0aba021400a40559d621c8400381b9088a004403f8015011201545b54089800e06e400882910b122eac2ae808587ce09a203fc07f16e22de41b6875b011101fe2c487b7002605641b994bb04b626642ae84a103ae14641248f2926c6044408580d301a2032202fcd03238101760c78b6e808b326c022405585162da2022c007006a06e41c24035806e00540088007006a305c5fe84a5101623ec42e8e5717da0c64a8e4035806e00540088055008a063c009808d006a2fd2022c037002a16043dc80110002056c003805d06ee5894405962b026a3ac4176880b2c4a001c1bb8581002253aca8e8e1b09e6022c5b48045040101765b994bb17c1015602a8059031e0e1202cc109000d015664d8926803f063c5bf40118026007c008829900a9015eaa8963a803f004c00f8b8307ee004c60d855f006e03c42d589071066007c5c1800117be001c2d38bf1053230dc080828d1769015600983ef003f168c0ba819f0b1601540098c39000e0ddc00f8bb5062230dc7318056803f004c0008bdf00aa30e41ab801f000e08ac7d38681054101560ba85a3033e004c003801f03722ed4b138291186d007e2c5801300022f7c0038037183600542af85ab11f645247cc8bf100aa30e400f840d006230da02ac013006e005460d855f0b1616ac47d91491f322fc40038055176a0a346008291186e203cab0805785122e7202ac1750b46067c11581310f72027ca4181b6806b47bc252403182b61b74115837d09d645dc0ec80b50499008e000816f179d00462488c36801b14bc01a40078062008c24880070022017a003c007002200340ae801300aa2f040c780851776052406d952e80ab001c0c7803100aa001c0068011177602845e48daf2b1900c601185890f6e001c2cf8011001a0574018805700ba009402c805f13122f1c5a8844502ae158c1aa85ab11f623f442e8857229a395c290961f177202ac054810704da12345e48009177a12dc3e5831902ee147434486830e421c9424f815526c60eb420e843909a202941eb84dc80bb2e7ca108b5080b300c40088007001a2d440478bc080af004402e40318022001c5e3818f01d5008e02b8011800e033c1bc8031001a008c00884d70922398c13f8b908023004406780592c4a0d14003815d010a008c01883711c06002c03f40598046033c0188589000e003406f84d700b2009409f9627013a55bc073d42117550276a108bb280b3135c2b1881506e216240478c112c4e308c04e8bab284a05ec32c8517028a01643f1409d9822589c61189b30dda162411b8499013a101460240df8046001c0678011006216240068b5d01be2d7c01b84952c4e2d641078b6481bf157427080a10a322d94a828c9b00fd008e067801100621624003800d02ba037c0429625068a0cbc01189c916c630d426b85ab11fa491404e40df81be158c0118c21011e009412840df96c6093c5ae40d596ca550461140cf8022569a04ec35706e223ec47e885d229a1f943f187cb0f9a1b2436387550e4e0b8a008c007031e0274003803102ba004400a832905022fdc248855d00462ff2008c09d00620a042488bfd091a137c5f9801112cd02760038031001a00dc135809d0ac2028406a80df01b6033a06fc371050200dc135826317c103561408bf6813b0274067c28103cd027604e8daf05022ffa04ec0310502058202ac27b002900c60098031000e30041bc80551cc606ba02ac01300a902462cf8102806302440098007001a02740188b672ade30942bb856106c6050406780f10b55033e003800d06ae0ac400984a3042e14a445294370b660e42057c0130f8200dc19785870ac2376c0738c6a813b004c0488c39013a300413c8283176a166461b409d802625ac10a40918062001c023800c811f0434aa04047808e004c01b8b67183603c404840478026158c2af8c668063001c140816302ea004c8c6401191ae1012003c01116da4d340038011006207c41b88025008e1584701875b16e20a040058b72810f2de40508b6e808f36bc5c04031808600469a6809d0062)))) (q (q (ReplayFast.packedGroup 6 0x23ec47e885d10ae00bc027803d065e007c2bb8216807b004ca1380f8805f16242b185a911f621745f794251cae00945d940278036162400a803b001a01142b083570b5223f442b914d0f961c84013832f003e128c2bb852922b258ec028812102be0ca2013c03b0056006c02285610b1216a447d885d001a009a00dc015007600340148563009a013c017832f006e128c2948577003623f42d4858b01ba010a015c03b002a00342d18031008e158c1aa831900aa16242d488fd10ae4534290961f014e0414015804f007a54d4198915703ea1a0476f8721284a2ea4a8b83c10786429476e8091033100ae2b185890b5223f442b8521014e0c64003837d001a168c26b942518322ecc015822b00b61abc2ef877103b2018c02bc1ed05f9015600a803b008e158c026804f005e0cbc01b84a30a5215dca1b801b2432010a027c007004a007471c404d802630e2023c031008e0d5c014803d009616240068b4f093609745ad849116c5012e340800d000e168c005802b16b61a2c5b14047807601160068b64807f08ac06381d9057e00ae593802a80770054b128030805f004c2c39425176900ae0178198802b003400a8c69000e00ac2c485a911fa215c01d83550a42550405380d5007a3e043409171175500ee0068015005600ec5ae402f82ba0df411591710692030405d82ab034601b4017403b801a31a42c485a911fa215c1dd80d48057005401480230056217c4ae80130a9230e2019c85d004f395c5aa4015804e162400a803b004a158c2d488fd10ae5504a128baa802b00cc0138589002a00ec0478bf7284a25ac5d5403b806200544b59627004e162400682d9006b0a445a74033871600c2011c0130045009e531802680630034ad34027804e00a4015c025001a00fc00980fa805300340514027801a004c5b38023811e309200ac00d006e318400a832f0b0e16a447e8857004600dc197800d01aa02845ae84d71821008e00680130b8202840574015801a318400380110b1216a447d88fd10ba215c00f8e57002a0d2c1b38aab004e4f043a983030d7e008c014945f009900a61858303001a001c25e803309ae2e42011c01f1cae16fc00384bd010100560068c61002216242d488fd10ae005400fc00d004a01f200ac00d18c200442c485a911f6217472b801516aa135c5f240158022326c00a401983be00aa00ac00d18c216242d488fd10ae03ca008c00d008d003e21d92ce801b001c000800d0032007c5e7800f0052069a007c011001e000400c8bdd0ac2007c5e78007006e005414695df2b422e8414986bf0eb62e24a238bcc803f004400c8001000e003400f8bd300522e840078bdd13221bb412a811d00b9007e006800706ee003c000801917ba00442c484a5093623ec5d0822b003e04dc5e6810116dd00660068011000e006401180310ac200d401485890b560a344838171174500d60088023006215841a58019001a1bb40038255006e0054038899917ca1294aef95a111fa1d5c3aa914d0f9602cc3e640318046004400c800f17de01c4197803709220032011c0230ac2003400780110b1216ac018827b065d00c647d885d0046158400c800d0dda004400382550026395c046818f16e20dcc04c4023801e2ffc0078019031e2e04006800706ee2fbc0088589003e2ecc1a98d0311f616ac73182890359007e008836d001a003c003802500521d6c0108e028033004400c801f004615841b380071c063ca402787530d7e026a011c00f051a2eca00fc00d001600640068007174a050c0224019800e00c4006c011001a006401a85bf00e2009407b4019801e00442c4801f056e015400c800f186a007c5d889c90022162401182b68033007c006800f0022162400980190ac20c442d58ba311fa01841b6914d065e380c7768753098a2eaa00cc011001e003400c80070b12007c15b837702b62ecc5f7835300760cbc0c78b810652570402f403b802200340078589003e0adc009803a8033162400c8168803f003400780110002009400f804b17ba2f342b0836d04c5007e012800d00222ff45f694bb003d012e012800f0022162400380190186012c1ab89350a25012e012800f00262ffc01dc32503a100662c480210b5623ec42e8e5717de10345f2400d801a006407b403580020a645ed400d801e00442c48019056e01540088589001e006415b800d186a27245d880238ac202f400f400d802216240078019056e0034011818f006a160c1974035888a00442c487b7006a15841ab83110a2616ac01d8b6a806b003c5c0800f1766004400393fb173606c42468c0d0096024c28e86451faa3f5c3cf8fdc804700442c4800f00320adc00695c10b5623f48a6818f00460c447768baa804700442c4800f2b8216ac48088c711f621740038c2317024fec7378b9b091a032c0628c0c8033003406c8006801b003c008800700420034aef86bf0102511c07b400d801e008400885890b5623f48a68035001a03b45ff400d863200d400c800f004200442c485ab11fa453401185d5004216242d588fb10ba001c1be85a31cde052c993875303b20ab4370849d03fa003201ac00f004200440008007006a2f3c70d805c806b001c115800f004200442c485ab11f60df401a8137031e2dfc5c0840d16ed00d60878bfc8047063c05b4019801e008400885890b56) (q (ReplayFast.packedGroup 5 0x11ec9ab816d1d11003e296800900760574015935709ea05b400780048057039401680490076063c01b80310f461e7c111802a806f1244002402d800600f46a4803b0b36057401b802d02da00fc23a852d001100fe0018037007a49641d38009022900f601d859b02ba128c2bd85290236045c0b581b5007a00b4221930527e100f608d8117036a05ac2518337030a4fc410280648077001401d801f02ba00f41948022807b55bc009403b8076004437680311016068201dc0050922005201bc4a30956049a01ac01511e6004a019c48f0009007e001801e800300042804031800202b2017c00128dd00ae0008d5e805300045be402780022eba012c0011789008e0008c1e804300045fd401f80022f6200ec001184d006e0008bea803300046194015800230ba009c00116c100460008c30801b0004604400780022e5a002c0010009000e0ed80018002003400985890006004400a4003802200942c3800d0026000c02785170a3214745ea8bd1098e008c5e940038022000c003945f17b9000e0088bdb00320034001801111e62e8200cc013001a00740014015a8422e82001c00d0ac6004c2c48011000e2f6c5ee942105322e845e780031c3600645b7400d802200345a9401380262f7c008c0210922006c00a80110042009c014801f065e00942b18589005615dc10b9020805755bc184401f892214742c48517003a007c0118ba711e6302a011c5770ac6008a00ec5630b12007400340298b1200a4012809c8053138428e95c3181a00a424c8c348053158c2c4800d000e168ca10829917662ffc2d58e1b11f623f45c0885d10ae057472b961f17de041401f83192a9e3dc4094877f00ad009e01080110b12006c00a8045004e0094197827b001a2d3c1888b62804f003428e8b59004e12645b1402786ae15842c4800d06220a642898b4f0b562d5c47d804b00650086008801b002a145c01b832f0a3a009c26b802900421624006800700a6007600e85aa8053135c60c4027806e0cbc2c4800d16ca2d6c5ac84a5081a23ec5b1885d0cca395c33f8b5500162d5a008c01b002a0044014804d004e0094248801305ca2ed2013c5630a2e004c2c3851d0582303c2bb8023877a038200dc031002a001c40596252ac6006c0118025004e589c01b834e804f00c440580072ac60054b12801b0046009464d8027006e15f43eb872100561624a108ba3170a05f45d5402b802630dc5da828b1739009e0118025002601cc2c481f28047161c28c802309ae30444aa801f8a32039a00dc0312c4a005400682bb00360094b13803516c5006e01b8b5e802b005401d802b0036162401385630b52) (ReplayFast.packedGroup 4 0xac1bd83810042006c08c801e80570094a388018802f003c00b9473235600cc0128019802a00c43ff82830041005e00b8033004d005e019947305220052007c005091e0062003c0070516009a006c03300020b6a004c021000a000c01281b9051a009a001c2810041000600284910076063c0ae800d00021eec1c381ef0006001421d857f09f255a2001c03b031e003400087bb03de1dac2cd815d002e0fec00185030ab215fc00240038076063c00680010ed6005c00193ff03de0fec004859b0a1614fc0a3838702ba00e40b982f10cf90036004803b01ea16043dc80310b36001421d80b9017e0f1403b84ad07d211a41ec95e10efe1442004c009070e00ec0c7800d006e0002006c009030a002401d800d006201d40c48570801b002401d800d0706063c403849d04ae070a006c009000600f42cd83e3092a14b4018818503aa144425587870225002601d818f0b3600b40248051001e00241f184950656486c018865f099e1e4c3c38f41001a206c16e80cc801b166c01f4009801a003c0168051009200ec1f88009005e00ac037402f80760fc401b8009005a0124028800f005600c43c387930f4200ec0c7859b243614440a3802f0cae19842268041000200fe0c183ff2bc100be01f802f1fd63fb41f98fe8807f020c003402b82ba))) (q (ReplayFast.packedGroup 3 0x52ec014400f8066000c00e800b0036395c4b1914d10ae001400c896b0022063c0098e530d02004c1ae856f000a059c05391710922005a005c033001600ac00780291c8a005e00b8024801f05d400c800b001e00cc0028003033252e406c8024803300dc0198018805700cc015880b006100ae0078005002200ac0ae818f0062060c01a8027050a0094115924d03be1b9c071806a8057006400780050332036414280248033003c1488026802f0a14007c033002900360198003801e003400b80250006009414e8018802f009caa6828d004100360078017001a082c7a38030801b001470580110f6a003400e8029004a) (q (ReplayFast.packedGroup 2 0xdc004801f006200544058011000600140068357000200a41b985910016004c0ad832900463bb44a8885d1d761f8c3f280250ea61afc1bb8297000e0c5c681801a801700a4004801502c600d4a5c80272a720092004c02100620e2c004881b0fba0032004c38b00120682001c033003a000c005801b001e) (ReplayFast.packedGroup 0 0x66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36649 : (runProg 6 (evenMask 217) (s36649,get4 s36649 0) p36649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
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
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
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
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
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
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h76 h80 h82 h88 h94 h103 h104 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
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
  have good : Claims4 f s36649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3298,Z6849,(R u1 Z3 1)⟩,⟨(R u24 Z1001 24),Z4186,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1833,(R (R Z5011 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R Z5976 u82 82),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z141,Z3517,(R (R Z7319 u64 64) u82 82),Z141⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4388,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5229,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2734,Z6146,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z452 65),Z3761,Z7736,(R u65 Z452 65)⟩,⟨Z1412,Z4615,Z1412,Z1412⟩,⟨Z2229,Z5402,Z2229,Z2229⟩,⟨(R u104 Z2872 104),Z6406,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z750,(R (R Z4061 u12 12) u76 76),Z750,Z750⟩,⟨(R u93 Z1592 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2365 109),Z5582,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u124 Z3080 124),Z6630,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3321,Z6894,(R u65 Z26 65)⟩,⟨(R Z1040 u88 88),Z4251,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1856 104),(R (R Z5038 u12 12) u76 76),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2586 49),Z6012,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R (R Z7500 u64 64) u82 82),(R u65 Z226 65)⟩,⟨(R u29 Z1266 29),Z4444,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2084 45),Z5313,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2771,Z6200,Z2771,Z2771⟩⟩,⟨⟨(R Z506 u76 76),Z3811,Z7777,(R Z506 u76 76)⟩,⟨(R u124 Z1454 124),Z4679,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R Z2265 u12 12) u60 60),Z5436,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z2946,Z6496,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4078 u12 12) u76 76),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4953 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2424 109),Z5638,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 Z3096 124),Z6664,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,(R Z7086 u82 82),(R u1 Z43 1)⟩,⟨(R u24 Z1107 24),Z4298,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5084,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2626,Z6050,Z2626,Z2626⟩⟩,⟨⟨Z292,Z3647,(R (R Z7551 u64 64) u82 82),Z292⟩,⟨Z1337,Z4491,Z1337,Z1337⟩,⟨Z2158,Z5335,Z2158,Z2158⟩,⟨Z2789,Z6252,Z2789,Z2789⟩⟩,⟨⟨Z554,Z3850,Z7846,Z554⟩,⟨(R u93 Z1495 93),Z4719,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z5477,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z2984 124),Z6534,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z954,(R (R Z4101 u12 12) u76 76),Z954,Z954⟩,⟨Z1755,(R (R Z4972 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u49 Z2491 49),Z5748,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3158,Z6724,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,Z7185,(R u1 Z100 1)⟩,⟨Z1161,Z4343,Z1161,Z1161⟩,⟨(R u104 Z1962 104),Z5158,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u124 Z2669 124),(R Z6098 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u103 Z344 103),Z3716,Z7625,(R u103 Z344 103)⟩,⟨Z1381,Z4551,Z1381,Z1381⟩,⟨Z2189,Z5361,Z2189,Z2189⟩,⟨(R u103 Z2829 103),(R Z6362 u82 82),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3881,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R (R Z4916 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2332 45),Z5538,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3023 u60 60),(R Z6567 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z984,Z4124,Z984,Z984⟩,⟨(R Z1791 u39 39),(R (R Z4991 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2513 113),Z5848,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3233 u64 64),Z6811,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3302 124),(R Z6855 u64 64),(R u1 Z9 1)⟩,⟨Z1005,Z4199,Z1005,Z1005⟩,⟨(R Z1843 u40 40),(R (R Z5016 u12 12) u76 76),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2549 113),Z5988,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z183,Z3564,Z7355,Z183⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4407,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R u103 Z2022 103),Z5253,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2745,Z6156,Z2745,Z2745⟩⟩,⟨⟨Z466,Z3765,Z7748,Z466⟩,⟨Z1418,Z4651,Z1418,Z1418⟩,⟨Z2235,Z5410,Z2235,Z2235⟩,⟨(R u104 Z2880 104),Z6416,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4065 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1604,(R (R Z4939 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u45 Z2385 45),Z5592,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u124 Z3084 124),Z6638,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3328,(R Z6931 u64 64),(R u65 Z30 65)⟩,⟨Z1065,Z4258,Z1065,Z1065⟩,⟨Z1860,(R (R Z5043 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u49 Z2590 49),Z6020,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3618,(R Z7517 u82 82),(R u8 Z249 8)⟩,⟨(R u93 Z1287 93),Z4451,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z5320,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2776,Z6212,Z2776,Z2776⟩⟩,⟨⟨Z510,Z3818,(R Z7786 u64 64),Z510⟩,⟨(R u29 Z1472 29),Z4691,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u124 Z2271 124),Z5442,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2965,Z6510,Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4083 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4957 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5649,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u124 Z3100 124),Z6676,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3395,Z7101,(R u65 Z63 65)⟩,⟨Z1131,Z4310,Z1131,Z1131⟩,⟨Z1943,Z5096,Z1943,Z1943⟩,⟨Z2651,Z6062,Z2651,Z2651⟩⟩,⟨⟨(R Z296 u72 72),Z3661,(R (R Z7563 u64 64) u82 82),(R Z296 u72 72)⟩,⟨(R (R Z1355 u82 82) u94 94),Z4500,(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2171,Z5340,Z2171,Z2171⟩,⟨Z2805,Z6270,Z2805,Z2805⟩⟩,⟨⟨Z558,Z3856,Z558,Z558⟩,⟨(R (R u93 Z1499 93) u94 94),Z4732,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2319 109),Z5499,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z2988 124),Z6544,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z962,(R (R Z4105 u12 12) u76 76),Z962,Z962⟩,⟨Z1759,(R (R Z4977 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u49 Z2496 49),Z5774,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3180 u64 64),Z6742,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,Z7224,(R u1 Z104 1)⟩,⟨Z1193,Z4352,Z1193,Z1193⟩,⟨(R u104 Z1966 104),Z5176,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2673,Z6106,Z2673,Z2673⟩⟩,⟨⟨(R u8 Z354 8),Z3726,Z7690,(R u8 Z354 8)⟩,⟨Z1394,Z4576,Z1394,Z1394⟩,⟨Z2205,Z5368,Z2205,Z2205⟩,⟨(R u103 Z2833 103),(R Z6374 u82 82),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z696,Z3886,Z696,Z696⟩,⟨(R u29 Z1564 29),(R (R Z4921 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2336 45),Z5547,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3030 124),Z6578,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z989,Z4136,Z989,Z989⟩,⟨(R u103 Z1809 103),(R (R Z4996 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2517 113),Z5858,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3242,Z6829,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3306,Z6866,(R u1 Z18 1)⟩,⟨Z1023,Z4228,Z1023,Z1023⟩,⟨Z1848,(R (R Z5022 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u113 Z2554 113),Z5996,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3575,(R Z7382 u64 64),(R Z191 u76 76)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4416,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5297,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2752,Z6170,Z2752,Z2752⟩⟩,⟨⟨Z479,Z3773,Z7752,Z479⟩,⟨(R (R Z1439 u12 12) u60 60),Z4659,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2239,Z5420,Z2239,Z2239⟩,⟨(R u49 Z2895 49),Z6428,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4069 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4943 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2398 45),Z5610,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u124 Z3088 124),(R Z6649 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨Z35,Z3337,Z7003,Z35⟩,⟨(R u93 Z1082 93),Z4266,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,(R (R Z5049 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R Z6026 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3633,(R Z7524 u82 82),(R u8 Z263 8)⟩,⟨Z1307,Z4467,Z1307,Z1307⟩,⟨Z2144,Z5325,Z2144,Z2144⟩,⟨Z2780,Z6226,Z2780,Z2780⟩⟩,⟨⟨Z530,Z3824,(R Z7795 u64 64),Z530⟩,⟨(R u29 Z1477 29),Z4696,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2290 u76 76),Z5454,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z2970 u60 60),Z6520,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z894,(R (R Z4088 u12 12) u76 76),Z894,Z894⟩,⟨Z1727,(R (R Z4962 u12 12) u76 76),Z1727,Z1727⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5698,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R u124 Z3104 124),(R Z6688 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3427,(R Z7136 u64 64),(R u65 Z70 65)⟩,⟨(R (R Z1146 u82 82) u94 94),Z4318,(R (R Z1146 u82 82) u94 94),(R (R Z1146 u82 82) u94 94)⟩,⟨(R Z1948 u40 40),Z5113,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u124 Z2659 124),Z6076,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u8 Z302 8),Z3672,Z7585,(R u8 Z302 8)⟩,⟨Z1360,Z4531,Z1360,Z1360⟩,⟨Z2180,Z5347,Z2180,Z2180⟩,⟨Z2817,Z6284,Z2817,Z2817⟩⟩,⟨⟨(R Z562 u76 76),Z3873,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1504 29),(R (R Z4907 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2323 109),Z5517,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2997,Z6550,Z2997,Z2997⟩⟩,⟨⟨Z970,(R (R Z4114 u12 12) u76 76),Z970,Z970⟩,⟨Z1763,(R (R Z4981 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u49 Z2505 49),Z5779,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3195,(R Z6778 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,(R Z7247 u64 64),(R u65 Z118 65)⟩,⟨(R Z1198 u88 88),Z4364,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5192,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R u49 Z2687 49),Z6120,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3735,(R Z7717 u64 64),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1402,Z4596,Z1402,Z1402⟩,⟨Z2211,Z5376,Z2211,Z2211⟩,⟨(R u24 Z2844 24),(R Z6382 u82 82),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z715,(R (R Z4051 u12 12) u76 76),Z715,Z715⟩,⟨(R u29 Z1568 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2356 109),Z5558,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3034 124),Z6586,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z993,Z4155,Z993,Z993⟩,⟨Z1818,(R (R Z5001 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2521 113),Z5956,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3261,Z6834,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3310,Z6876,(R u65 Z22 65)⟩,⟨(R (R Z1036 u82 82) u88 88),Z4239,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨Z1852,(R (R Z5027 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u49 Z2576 49),Z6004,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,(R Z7494 u82 82),(R u1 Z195 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4430,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨(R u104 Z2068 104),Z5302,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2764,Z6184,Z2764,Z2764⟩⟩,⟨⟨Z502,Z3797,(R Z7762 u64 64),Z502⟩,⟨(R u124 Z1446 124),Z4671,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2243,Z5430,Z2243,Z2243⟩,⟨(R u113 Z2933 113),Z6440,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4073 u12 12) u76 76),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z4948 u12 12) u76 76),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u109 Z2420 109),Z5616,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u124 Z3092 124),Z6654,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3352,(R Z7030 u64 64),(R u1 Z39 1)⟩,⟨(R u24 Z1096 24),Z4280,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1894 u39 39),(R (R Z5056 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2614 113),Z6034,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z282,Z3641,(R Z7533 u82 82),Z282⟩,⟨Z1323,Z4478,Z1323,Z1323⟩,⟨Z2152,Z5329,Z2152,Z2152⟩,⟨Z2784,(R Z6240 u82 82),Z2784,Z2784⟩⟩,⟨⟨(R Z536 u12 12),Z3842,(R Z7829 u64 64),(R Z536 u12 12)⟩,⟨(R u93 Z1491 93),Z4708,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z5460,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2976 124),Z6528,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z908,(R (R Z4096 u12 12) u76 76),Z908,Z908⟩,⟨Z1736,(R (R Z4967 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u104 (R u80 Z2479 80) 104),Z5713,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6704,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3454,(R Z7171 u64 64),(R u1 Z90 1)⟩,⟨(R u24 Z1152 24),Z4326,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1956,Z5125,Z1956,Z1956⟩,⟨Z2664,Z6084,Z2664,Z2664⟩⟩,⟨⟨Z340,Z3679,Z7598,Z340⟩,⟨Z1370,Z4538,Z1370,Z1370⟩,⟨Z2185,Z5353,Z2185,Z2185⟩,⟨(R u103 Z2821 103),(R Z6350 u82 82),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3877,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),(R (R Z4911 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2328 109),Z5531,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3017,Z6560,Z3017,Z3017⟩⟩,⟨⟨Z980,(R (R Z4118 u12 12) u76 76),Z980,Z980⟩,⟨(R Z1786 u39 39),(R (R Z4986 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2509 113),Z5800,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3208 u94 94),(R Z6801 u82 82),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,(R Z7291 u64 64),(R u65 Z128 65)⟩,⟨(R u24 Z1203 24),Z4375,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5204,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u113 Z2714 113),Z6134,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3756,Z7730,(R u65 Z434 65)⟩,⟨Z1408,Z4603,Z1408,Z1408⟩,⟨Z2222,Z5381,Z2222,Z2222⟩,⟨Z2867,(R Z6392 u82 82),Z2867,Z2867⟩⟩,⟨⟨Z742,(R (R Z4056 u12 12) u76 76),Z742,Z742⟩,⟨(R u93 Z1582 93),(R (R Z4930 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2361 109),Z5573,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3042,(R Z6597 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z997,Z4175,Z997,Z997⟩,⟨Z1826,(R (R Z5006 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u49 Z2525 49),Z5964,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3294,Z6841,Z3294,Z3294⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3299,Z6850,(R u1 Z5 1)⟩,⟨(R u24 Z1002 24),Z4187,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1834,(R (R Z5012 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2530 49),Z5978,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z160 8),Z3525,Z7321,(R u8 Z160 8)⟩,⟨(R u24 Z1210 24),Z4396,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 Z2015 103),Z5237,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2736,Z6148,Z2736,Z2736⟩⟩,⟨⟨Z455,Z3762,Z7738,Z455⟩,⟨Z1413,Z4616,Z1413,Z1413⟩,⟨Z2230,Z5403,Z2230,Z2230⟩,⟨(R u104 Z2874 104),Z6408,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4062 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1593 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2381,Z5583,Z2381,Z2381⟩,⟨(R u124 Z3081 124),Z6632,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3323,(R Z6900 u64 64),(R u65 Z27 65)⟩,⟨(R (R Z1041 u82 82) u88 88),Z4252,(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨(R u104 Z1857 104),(R (R Z5040 u12 12) u76 76),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2587 49),Z6014,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3614,(R Z7512 u82 82),(R u65 Z232 65)⟩,⟨Z1278,Z4447,Z1278,Z1278⟩,⟨(R u109 Z2110 109),Z5314,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2773,Z6206,Z2773,Z2773⟩⟩,⟨⟨(R Z507 u76 76),Z3813,Z7779,(R Z507 u76 76)⟩,⟨(R u124 Z1457 124),Z4680,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5438,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2952,Z6500,Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4079 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4954 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,Z5643,Z2435,Z2435⟩,⟨(R u124 Z3097 124),Z6668,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,(R Z7089 u82 82),(R u1 Z44 1)⟩,⟨(R u24 Z1108 24),Z4300,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5088,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2628,Z6052,Z2628,Z2628⟩⟩,⟨⟨Z293,Z3649,(R (R Z7556 u64 64) u82 82),Z293⟩,⟨Z1343,Z4494,Z1343,Z1343⟩,⟨Z2159,Z5336,Z2159,Z2159⟩,⟨Z2792,Z6254,Z2792,Z2792⟩⟩,⟨⟨Z555,Z3852,(R Z7847 u64 64),Z555⟩,⟨(R u93 Z1496 93),Z4720,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),Z5490,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z2985 124),Z6536,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z958,(R (R Z4102 u12 12) u76 76),Z958,Z958⟩,⟨Z1756,(R (R Z4973 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u49 Z2492 49),Z5768,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3175,(R Z6730 u64 64),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3462,Z7186,(R u1 Z101 1)⟩,⟨Z1167,Z4344,Z1167,Z1167⟩,⟨(R u104 Z1963 104),Z5159,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2670,(R Z6099 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u103 Z345 103),Z3718,(R Z7626 u64 64),(R u103 Z345 103)⟩,⟨Z1382,Z4552,Z1382,Z1382⟩,⟨Z2197,Z5362,Z2197,Z2197⟩,⟨(R u103 Z2830 103),(R Z6364 u82 82),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z671,Z3882,Z671,Z671⟩,⟨(R u29 Z1555 29),(R (R Z4917 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2333 45),Z5540,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3026 124),(R Z6568 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z985,Z4128,Z985,Z985⟩,⟨(R u103 Z1796 103),(R (R Z4992 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2514 113),Z5852,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3234 u64 64),Z6812,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3303 124),Z6863,(R u1 Z11 1)⟩,⟨(R u24 Z1006 24),Z4208,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 Z1845 104),(R (R Z5017 u12 12) u76 76),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2550 113),Z5990,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3566,(R Z7361 u64 64),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1214 24),Z4408,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u103 Z2029 103),Z5256,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2748,Z6164,Z2748,Z2748⟩⟩,⟨⟨Z469,Z3767,Z7749,Z469⟩,⟨Z1424,Z4652,Z1424,Z1424⟩,⟨Z2236,Z5413,Z2236,Z2236⟩,⟨(R u104 Z2883 104),Z6422,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4066 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1606,(R (R Z4940 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u45 Z2386 45),Z5593,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3085 124),Z6640,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3331,(R (R Z6958 u64 64) u82 82),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),Z4259,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1861 104),(R (R Z5045 u12 12) u76 76),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2591 49),Z6022,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3619,(R Z7520 u82 82),(R u8 Z258 8)⟩,⟨(R u93 Z1292 93),Z4452,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z5321,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2777,Z6214,Z2777,Z2777⟩⟩,⟨⟨(R Z511 u76 76),Z3820,Z7789,(R Z511 u76 76)⟩,⟨(R u29 Z1473 29),Z4692,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2274 124),Z5444,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z2967 u60 60),Z6512,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4084 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4959 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5652,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u124 Z3101 124),Z6678,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3413,(R Z7106 u64 64),(R u65 Z65 65)⟩,⟨(R (R (R Z1142 u82 82) u88 88) u94 94),Z4312,(R (R (R Z1142 u82 82) u88 88) u94 94),(R (R (R Z1142 u82 82) u88 88) u94 94)⟩,⟨(R Z1945 u40 40),Z5101,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2652 u60 60),Z6066,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z297 u72 72),Z3665,(R (R Z7565 u64 64) u82 82),(R Z297 u72 72)⟩,⟨(R Z1356 u94 94),Z4508,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2176,Z5341,Z2176,Z2176⟩,⟨(R Z2810 u39 39),Z6272,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z559 u76 76),Z3861,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1501 29),(R (R Z4904 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2320 109),Z5510,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2989,Z6545,Z2989,Z2989⟩⟩,⟨⟨Z967,(R (R Z4106 u12 12) u76 76),Z967,Z967⟩,⟨Z1760,(R (R Z4978 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u49 Z2497 49),Z5775,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3181 u64 64),(R Z6747 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,Z7225,(R u65 Z115 65)⟩,⟨(R Z1195 u88 88),Z4354,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1967,Z5177,Z1967,Z1967⟩,⟨(R u124 Z2674 124),(R Z6114 u82 82),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3729,(R Z7696 u64 64),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1395,Z4584,Z1395,Z1395⟩,⟨Z2206,Z5369,Z2206,Z2206⟩,⟨Z2835,(R Z6376 u82 82),Z2835,Z2835⟩⟩,⟨⟨(R u80 Z708 80),Z3946,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1565 29),(R (R Z4922 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2337 45),Z5552,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3031 124),Z6580,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u24 Z990 24),Z4140,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u103 Z1810 103),(R (R Z4997 u12 12) u76 76),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2518 113),Z5926,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3258,Z6830,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3307 124),Z6867,(R u65 Z19 65)⟩,⟨Z1024,Z4231,Z1024,Z1024⟩,⟨(R u104 Z1849 104),(R (R Z5023 u12 12) u76 76),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2556 113),Z6001,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3581,Z7390,(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4418,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5298,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2754,Z6172,Z2754,Z2754⟩⟩,⟨⟨(R Z483 u12 12),Z3774,(R Z7753 u64 64),(R Z483 u12 12)⟩,⟨Z1440,Z4660,Z1440,Z1440⟩,⟨Z2240,Z5422,Z2240,Z2240⟩,⟨(R u113 Z2921 113),Z6430,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4070 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1638 80),(R (R Z4945 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2409 109),Z5611,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3089 124),(R Z6650 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3339,(R Z7008 u64 64),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),Z4270,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1868,(R (R Z5050 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u113 Z2605 113),(R Z6027 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z3635,(R Z7525 u82 82),Z267⟩,⟨Z1317,Z4468,Z1317,Z1317⟩,⟨Z2147,Z5326,Z2147,Z2147⟩,⟨Z2781,Z6228,Z2781,Z2781⟩⟩,⟨⟨Z531,Z3825,(R Z7822 u64 64),Z531⟩,⟨(R u29 Z1483 29),Z4702,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2297 45),Z5455,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2972 u60 60),Z6522,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z905,(R (R Z4093 u12 12) u76 76),Z905,Z905⟩,⟨Z1729,(R (R Z4964 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u80 Z2471 80),Z5701,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3105,Z6692,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3428,(R Z7144 u64 64),(R Z87 u82 82)⟩,⟨(R (R (R Z1147 u82 82) u88 88) u94 94),Z4319,(R (R (R Z1147 u82 82) u88 88) u94 94),(R (R (R Z1147 u82 82) u88 88) u94 94)⟩,⟨Z1949,Z5114,Z1949,Z1949⟩,⟨Z2660,Z6078,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z305 8),Z3674,Z7586,(R u8 Z305 8)⟩,⟨Z1363,Z4534,Z1363,Z1363⟩,⟨Z2182,Z5348,Z2182,Z2182⟩,⟨Z2818,Z6288,Z2818,Z2818⟩⟩,⟨⟨(R Z563 u76 76),Z3874,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1505 29),(R (R Z4908 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2324 109),Z5522,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2999,Z6552,Z2999,Z2999⟩⟩,⟨⟨Z971,(R (R Z4115 u12 12) u76 76),Z971,Z971⟩,⟨Z1765,(R (R Z4982 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u113 Z2506 113),Z5784,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3205,(R Z6795 u82 82),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,(R Z7256 u64 64),(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),Z4367,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5195,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R u49 Z2693 49),Z6128,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3738,Z7725,(R u1 Z408 1)⟩,⟨Z1403,Z4599,Z1403,Z1403⟩,⟨Z2217,Z5377,Z2217,Z2217⟩,⟨(R u24 Z2847 24),(R Z6384 u82 82),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4052 u12 12) u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1569 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2358 109),Z5568,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3035 124),Z6588,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u24 Z994 24),Z4156,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1820,(R (R Z5002 u12 12) u76 76),Z1820,Z1820⟩,⟨Z2522,Z5958,Z2522,Z2522⟩,⟨Z3263,Z6836,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3314,(R Z6877 u64 64),(R u65 Z23 65)⟩,⟨(R (R Z1037 u82 82) u88 88),Z4240,(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨Z1853,(R (R Z5028 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u49 Z2577 49),Z6006,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3591,(R Z7495 u82 82),(R u1 Z206 1)⟩,⟨(R u24 Z1223 24),Z4436,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R u104 Z2070 104),Z5303,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2768,Z6190,Z2768,Z2768⟩⟩,⟨⟨Z503,Z3799,(R Z7765 u64 64),Z503⟩,⟨(R u124 Z1448 124),Z4672,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2244,Z5431,Z2244,Z2244⟩,⟨(R u113 Z2934 113),Z6444,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4074 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1659,(R (R Z4950 u12 12) u76 76),Z1659,Z1659⟩,⟨(R u109 Z2421 109),Z5620,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 Z3093 124),Z6656,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,(R Z7035 u64 64),(R u1 Z40 1)⟩,⟨(R u24 Z1099 24),Z4288,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5059,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2615 113),Z6038,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z283,Z3642,(R Z7536 u82 82),Z283⟩,⟨Z1327,Z4480,Z1327,Z1327⟩,⟨Z2153,Z5330,Z2153,Z2153⟩,⟨Z2785,Z6242,Z2785,Z2785⟩⟩,⟨⟨(R Z537 u12 12),Z3843,(R Z7831 u64 64),(R Z537 u12 12)⟩,⟨(R u93 Z1492 93),Z4714,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2312 45),Z5464,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2978,(R Z6530 u64 64),Z2978,Z2978⟩⟩,⟨⟨Z936,(R (R Z4098 u12 12) u76 76),Z936,Z936⟩,⟨Z1737,(R (R Z4968 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u80 Z2480 80),Z5721,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6706 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3455,(R Z7174 u82 82),(R u1 Z91 1)⟩,⟨(R u24 Z1154 24),Z4332,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1957,Z5133,Z1957,Z1957⟩,⟨(R u124 Z2665 124),Z6086,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u103 Z341 103),Z3707,(R Z7604 u64 64),(R u103 Z341 103)⟩,⟨Z1376,Z4539,Z1376,Z1376⟩,⟨Z2186,Z5357,Z2186,Z2186⟩,⟨Z2822,(R Z6352 u82 82),Z2822,Z2822⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3878,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z4912 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2329,Z5532,Z2329,Z2329⟩,⟨Z3018,Z6562,Z3018,Z3018⟩⟩,⟨⟨Z981,(R (R Z4119 u12 12) u76 76),Z981,Z981⟩,⟨(R Z1787 u39 39),(R (R Z4987 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2510 113),Z5801,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3209 u94 94),(R Z6803 u82 82),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3503,(R Z7307 u82 82),(R u65 Z129 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4379,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5207,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u113 Z2719 113),Z6136,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3758,(R Z7731 u64 64),(R u65 Z440 65)⟩,⟨Z1409,Z4604,Z1409,Z1409⟩,⟨Z2223,Z5385,Z2223,Z2223⟩,⟨Z2868,(R Z6396 u82 82),Z2868,Z2868⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4058 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2362 109),Z5575,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3044,(R Z6598 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z998,Z4176,Z998,Z998⟩,⟨Z1827,(R (R Z5007 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u49 Z2526 49),Z5966,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u124 Z3295 124),Z6842,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3300,Z6851,(R u1 Z7 1)⟩,⟨Z1003,Z4188,Z1003,Z1003⟩,⟨Z1838,(R (R Z5014 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u49 Z2531 49),Z5980,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3547,(R Z7331 u64 64),(R Z165 u12 12)⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4399,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u103 Z2016 103),Z5243,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2742,Z6150,Z2742,Z2742⟩⟩,⟨⟨Z459,Z3763,Z7739,Z459⟩,⟨Z1414,Z4618,Z1414,Z1414⟩,⟨Z2231,Z5404,Z2231,Z2231⟩,⟨Z2877,Z6410,Z2877,Z2877⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4063 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1594 93),(R (R Z4937 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2382,Z5586,Z2382,Z2382⟩,⟨(R u124 Z3082 124),Z6634,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3324,Z6907,(R u65 Z28 65)⟩,⟨Z1042,Z4254,Z1042,Z1042⟩,⟨Z1858,(R (R Z5041 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u49 Z2588 49),Z6016,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z3615,(R Z7515 u82 82),Z244⟩,⟨(R u93 Z1281 93),Z4448,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z5316,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2774,Z6208,Z2774,Z2774⟩⟩,⟨⟨(R Z508 u76 76),Z3816,Z7780,(R Z508 u76 76)⟩,⟨(R u29 Z1468 29),Z4687,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2269,Z5439,Z2269,Z2269⟩,⟨Z2953,Z6506,Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4080 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4955 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5645,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u124 Z3098 124),(R Z6672 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,(R (R Z7094 u64 64) u82 82),(R u1 Z45 1)⟩,⟨(R u24 Z1111 24),Z4306,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1924,Z5092,Z1924,Z1924⟩,⟨Z2647,Z6058,Z2647,Z2647⟩⟩,⟨⟨(R Z294 u72 72),Z3651,(R Z7559 u82 82),(R Z294 u72 72)⟩,⟨Z1349,Z4496,Z1349,Z1349⟩,⟨Z2164,Z5338,Z2164,Z2164⟩,⟨Z2796,Z6256,Z2796,Z2796⟩⟩,⟨⟨Z556,Z3854,(R Z7848 u64 64),Z556⟩,⟨(R u93 Z1497 93),Z4730,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),Z5493,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z2986 124),Z6541,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z959,(R (R Z4103 u12 12) u76 76),Z959,Z959⟩,⟨Z1757,(R (R Z4974 u12 12) u76 76),Z1757,Z1757⟩,⟨(R u49 Z2493 49),Z5770,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3176,Z6735,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3463,(R Z7202 u82 82),(R u1 Z102 1)⟩,⟨Z1186,Z4347,Z1186,Z1186⟩,⟨(R u104 Z1964 104),Z5163,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u124 Z2671 124),(R Z6100 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u103 Z346 103),Z3719,(R Z7631 u64 64),(R u103 Z346 103)⟩,⟨Z1383,Z4556,Z1383,Z1383⟩,⟨Z2198,Z5363,Z2198,Z2198⟩,⟨Z2831,(R Z6366 u82 82),Z2831,Z2831⟩⟩,⟨⟨(R Z694 u16 16),Z3883,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z4919 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2334 45),Z5544,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3028 124),Z6574,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z986,Z4130,Z986,Z986⟩,⟨Z1799,(R (R Z4993 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u113 Z2515 113),Z5853,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3235 u64 64),Z6815,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3304,Z6864,(R u1 Z12 1)⟩,⟨(R u24 Z1007 24),Z4216,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1846,(R (R Z5019 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u113 Z2551 113),Z5992,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3572,Z7363,(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4414,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5279,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2749,(R Z6166 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z476,Z3769,Z7750,Z476⟩,⟨(R (R Z1437 u12 12) u60 60),Z4655,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2237,Z5414,Z2237,Z2237⟩,⟨(R Z2888 u88 88),Z6424,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z776,(R (R Z4067 u12 12) u76 76),Z776,Z776⟩,⟨(R u24 Z1611 24),(R (R Z4941 u12 12) u76 76),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u45 Z2394 45),Z5594,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3086 124),Z6644,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3333,(R Z6970 u64 64),(R u65 Z32 65)⟩,⟨(R u93 Z1076 93),Z4260,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1862 104),(R (R Z5046 u12 12) u76 76),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2602 113),Z6024,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3620,(R (R Z7521 u64 64) u82 82),(R u8 Z261 8)⟩,⟨(R u93 Z1293 93),Z4456,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2133,Z5322,Z2133,Z2133⟩,⟨Z2778,Z6216,Z2778,Z2778⟩⟩,⟨⟨Z512,Z3821,(R Z7790 u64 64),Z512⟩,⟨(R u29 Z1475 29),Z4694,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2276 124),Z5448,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z2968 u60 60),Z6514,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4086 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R (R Z4960 u12 12) u76 76),Z1712,Z1712⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5666,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u124 Z3102 124),Z6680,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3417,(R Z7127 u64 64),(R u65 Z66 65)⟩,⟨(R (R (R Z1143 u82 82) u88 88) u94 94),Z4314,(R (R (R Z1143 u82 82) u88 88) u94 94),(R (R (R Z1143 u82 82) u88 88) u94 94)⟩,⟨(R Z1946 u40 40),Z5109,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2653 u60 60),Z6068,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z299 u72 72),Z3668,Z7578,(R Z299 u72 72)⟩,⟨(R (R Z1358 u82 82) u94 94),Z4510,(R (R Z1358 u82 82) u94 94),(R (R Z1358 u82 82) u94 94)⟩,⟨Z2177,Z5342,Z2177,Z2177⟩,⟨(R Z2813 u39 39),Z6274,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z560 u76 76),Z3866,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1502 29),(R (R Z4905 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2321 109),Z5511,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2990,Z6546,Z2990,Z2990⟩⟩,⟨⟨Z968,(R (R Z4107 u12 12) u76 76),Z968,Z968⟩,⟨Z1761,(R (R Z4979 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u49 Z2499 49),Z5777,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3182 u64 64),Z6757,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R Z7226 u64 64),(R u65 Z116 65)⟩,⟨(R Z1196 u88 88),Z4355,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1969,Z5186,Z1969,Z1969⟩,⟨Z2677,(R Z6116 u82 82),Z2677,Z2677⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3730,Z7698,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1396,Z4588,Z1396,Z1396⟩,⟨Z2209,Z5371,Z2209,Z2209⟩,⟨Z2840,(R Z6378 u82 82),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z710 80),Z3950,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1566 29),(R (R Z4923 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2338 45),Z5555,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3032 124),Z6582,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z991,Z4144,Z991,Z991⟩,⟨Z1811,(R (R Z4998 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u113 Z2519 113),(R Z5950 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3259,Z6832,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3308 124),(R Z6868 u64 64),(R u65 Z20 65)⟩,⟨Z1025,Z4232,Z1025,Z1025⟩,⟨(R u104 Z1850 104),(R (R Z5024 u12 12) u76 76),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2574 u82 82),Z6002,(R Z2574 u82 82),(R Z2574 u82 82)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3582,(R Z7396 u64 64),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1219 24),Z4420,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5299,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2757,(R Z6180 u82 82),Z2757,Z2757⟩⟩,⟨⟨Z491,Z3793,(R Z7758 u64 64),Z491⟩,⟨(R u124 Z1443 124),Z4667,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2241,Z5425,Z2241,Z2241⟩,⟨(R u113 Z2927 113),Z6432,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4071 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1642 80),(R (R Z4946 u12 12) u76 76),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2411 109),Z5613,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3090 124),(R Z6651 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3341,(R Z7021 u64 64),(R u1 Z37 1)⟩,⟨Z1091,Z4272,Z1091,Z1091⟩,⟨Z1871,(R (R Z5052 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u113 Z2612 113),(R Z6028 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z272,Z3637,(R (R Z7530 u64 64) u82 82),Z272⟩,⟨Z1321,Z4470,Z1321,Z1321⟩,⟨Z2150,Z5327,Z2150,Z2150⟩,⟨Z2782,(R Z6232 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R Z533 u12 12),Z3829,Z7825,(R Z533 u12 12)⟩,⟨(R u93 Z1489 93),Z4704,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),Z5457,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2973 124),Z6524,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z906,(R (R Z4094 u12 12) u76 76),Z906,Z906⟩,⟨Z1730,(R (R Z4965 u12 12) u76 76),Z1730,Z1730⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5703,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6696,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3451,(R Z7157 u64 64),Z88⟩,⟨Z1148,Z4320,Z1148,Z1148⟩,⟨(R Z1950 u40 40),Z5122,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u124 Z2662 124),Z6080,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z308 8),Z3675,(R Z7587 u64 64),(R u8 Z308 8)⟩,⟨Z1368,Z4535,Z1368,Z1368⟩,⟨Z2183,Z5350,Z2183,Z2183⟩,⟨(R u103 Z2819 103),(R Z6291 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z564,Z3875,Z564,Z564⟩,⟨(R u29 Z1506 29),(R (R Z4909 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2325 109),Z5526,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3011,Z6554,Z3011,Z3011⟩⟩,⟨⟨Z972,(R (R Z4116 u12 12) u76 76),Z972,Z972⟩,⟨Z1773,(R (R Z4984 u12 12) u76 76),Z1773,Z1773⟩,⟨(R u113 Z2507 113),Z5788,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3206 u94 94),(R Z6799 u82 82),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,Z7285,(R u65 Z126 65)⟩,⟨Z1200,Z4368,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5198,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u113 Z2708 113),Z6130,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3739,(R Z7726 u64 64),(R u1 Z420 1)⟩,⟨Z1406,Z4600,Z1406,Z1406⟩,⟨Z2219,Z5378,Z2219,Z2219⟩,⟨(R u24 Z2853 24),(R Z6386 u82 82),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z724,(R (R Z4054 u12 12) u76 76),Z724,Z724⟩,⟨(R u93 Z1580 93),(R (R Z4927 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2359 109),Z5570,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3037,Z6592,Z3037,Z3037⟩⟩,⟨⟨(R u24 Z995 24),Z4168,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1821,(R (R Z5003 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2523 49),Z5960,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 Z3291 124),(R Z6838 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,(R Z6880 u64 64),(R u65 Z24 65)⟩,⟨(R (R Z1038 u82 82) u88 88),Z4247,(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨Z1854,(R (R Z5036 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u49 Z2578 49),Z6008,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3595,(R Z7498 u82 82),(R u1 Z207 1)⟩,⟨Z1254,Z4442,Z1254,Z1254⟩,⟨(R u104 (R Z2082 u72 72) 104),Z5306,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2769,Z6192,Z2769,Z2769⟩⟩,⟨⟨Z504,Z3800,(R Z7767 u64 64),Z504⟩,⟨Z1450,Z4675,Z1450,Z1450⟩,⟨Z2247,Z5432,Z2247,Z2247⟩,⟨(R u113 Z2939 113),(R Z6448 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4075 u12 12) u76 76),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4951 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5634,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u124 Z3094 124),Z6658,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,Z7057,(R u1 Z41 1)⟩,⟨Z1102,Z4292,Z1102,Z1102⟩,⟨(R u109 Z1905 109),Z5073,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),(R Z6046 u82 82),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,Z3644,(R (R Z7538 u64 64) u82 82),Z290⟩,⟨Z1330,Z4487,Z1330,Z1330⟩,⟨Z2156,Z5333,Z2156,Z2156⟩,⟨Z2786,Z6244,Z2786,Z2786⟩⟩,⟨⟨Z550,Z3847,Z7835,Z550⟩,⟨(R u93 Z1493 93),Z4715,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z5466,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2979,(R Z6532 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z941,(R (R Z4099 u12 12) u76 76),Z941,Z941⟩,⟨Z1749,(R (R Z4969 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u104 (R u80 Z2481 80) 104),Z5734,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6708 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,Z7175,(R u1 Z92 1)⟩,⟨(R u24 Z1155 24),Z4334,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1960,Z5137,Z1960,Z1960⟩,⟨Z2667,Z6090,Z2667,Z2667⟩⟩,⟨⟨(R u103 Z342 103),Z3708,Z7612,(R u103 Z342 103)⟩,⟨Z1378,Z4547,Z1378,Z1378⟩,⟨Z2187,Z5358,Z2187,Z2187⟩,⟨(R u103 Z2823 103),(R Z6358 u82 82),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3879,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1510 29),(R (R Z4914 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2330 45),Z5535,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3020 u60 60),(R Z6565 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z982,(R (R Z4120 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1788 u39 39),(R (R Z4989 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2511 113),Z5805,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3211,(R (R Z6805 u64 64) u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,(R Z7317 u82 82),(R u65 Z130 65)⟩,⟨(R u24 Z1205 24),Z4384,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5208,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u113 Z2720 113),Z6142,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3759,Z7734,(R u65 Z441 65)⟩,⟨Z1410,Z4608,Z1410,Z1410⟩,⟨Z2224,Z5386,Z2224,Z2224⟩,⟨(R u104 Z2869 104),(R (R Z6398 u64 64) u82 82),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4059 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z4932 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2363 109),Z5577,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3051,(R Z6599 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z999,Z4183,Z999,Z999⟩,⟨Z1828,(R (R Z5008 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u49 Z2527 49),Z5968,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u124 Z3296 124),Z6845,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3301 124),Z6853,(R u1 Z8 1)⟩,⟨Z1004,Z4196,Z1004,Z1004⟩,⟨(R Z1839 u40 40),(R (R Z5015 u12 12) u76 76),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u49 Z2532 49),Z5986,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z177,Z3555,(R Z7352 u64 64),Z177⟩,⟨(R u24 Z1212 24),Z4404,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 Z2021 103),Z5249,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2743,Z6154,Z2743,Z2743⟩⟩,⟨⟨Z465,Z3764,(R Z7740 u64 64),Z465⟩,⟨Z1415,Z4620,Z1415,Z1415⟩,⟨Z2232,Z5408,Z2232,Z2232⟩,⟨(R u104 Z2878 104),Z6414,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4064 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1595 93),(R (R Z4938 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2383 45),Z5588,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3083 124),Z6636,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,Z6913,(R u65 Z29 65)⟩,⟨(R u29 Z1044 29),Z4256,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,(R (R Z5042 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u49 Z2589 49),Z6018,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z3616,(R Z7516 u82 82),Z247⟩,⟨(R u93 Z1286 93),Z4450,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z5317,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2775,Z6210,Z2775,Z2775⟩⟩,⟨⟨(R Z509 u76 76),Z3817,(R Z7781 u64 64),(R Z509 u76 76)⟩,⟨(R u29 Z1471 29),Z4688,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2270,Z5441,Z2270,Z2270⟩,⟨Z2964,Z6508,Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4082 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4956 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5648,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u124 Z3099 124),Z6674,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3388,Z7096,(R u65 Z62 65)⟩,⟨Z1114,Z4308,Z1114,Z1114⟩,⟨Z1931,Z5093,Z1931,Z1931⟩,⟨(R Z2650 u60 60),Z6060,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z295 u72 72),Z3656,(R (R Z7560 u64 64) u82 82),(R Z295 u72 72)⟩,⟨(R (R Z1354 u82 82) u94 94),Z4498,(R (R Z1354 u82 82) u94 94),(R (R Z1354 u82 82) u94 94)⟩,⟨Z2170,Z5339,Z2170,Z2170⟩,⟨Z2802,Z6268,Z2802,Z2802⟩⟩,⟨⟨Z557,Z3855,Z557,Z557⟩,⟨(R u93 Z1498 93),Z4731,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),Z5495,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z2987 124),Z6542,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z960,(R (R Z4104 u12 12) u76 76),Z960,Z960⟩,⟨Z1758,(R (R Z4975 u12 12) u76 76),Z1758,Z1758⟩,⟨(R u49 Z2494 49),Z5772,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R Z3179 u64 64),Z6741,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3465,Z7216,(R u1 Z103 1)⟩,⟨Z1190,Z4348,Z1190,Z1190⟩,⟨(R u104 Z1965 104),Z5164,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u124 Z2672 124),Z6102,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z347 u72 72),Z3724,Z7688,(R Z347 u72 72)⟩,⟨Z1386,Z4566,Z1386,Z1386⟩,⟨Z2199,Z5366,Z2199,Z2199⟩,⟨(R u103 Z2832 103),(R Z6368 u82 82),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z695 u16 16),Z3885,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z4920 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2335 45),Z5545,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3029 124),Z6576,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z988,Z4132,Z988,Z988⟩,⟨(R u103 Z1808 103),(R (R Z4995 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2516 113),Z5856,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3237,(R Z6817 u64 64),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3305,Z6865,(R u1 Z16 1)⟩,⟨(R u24 Z1008 24),Z4220,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1847,(R (R Z5020 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z5994,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3574,(R Z7369 u64 64),(R Z190 u72 72)⟩,⟨(R u24 Z1216 24),Z4415,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5294,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2750,(R Z6168 u64 64),Z2750,Z2750⟩⟩,⟨⟨Z478,Z3771,Z7751,Z478⟩,⟨(R (R Z1438 u12 12) u60 60),Z4656,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2238,Z5418,Z2238,Z2238⟩,⟨Z2893,Z6426,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4068 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u24 Z1617 24),(R (R Z4942 u12 12) u76 76),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u45 Z2395 45),Z5608,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u124 Z3087 124),Z6648,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3335,(R Z6991 u64 64),(R u65 Z34 65)⟩,⟨(R u93 Z1077 93),Z4262,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1863 104),(R (R Z5047 u12 12) u76 76),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2603 113),(R Z6025 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3632,(R Z7522 u82 82),(R u8 Z262 8)⟩,⟨Z1304,Z4464,Z1304,Z1304⟩,⟨Z2136,Z5323,Z2136,Z2136⟩,⟨Z2779,Z6224,Z2779,Z2779⟩⟩,⟨⟨Z525,Z3823,(R Z7793 u64 64),Z525⟩,⟨(R u29 Z1476 29),Z4695,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2282 124),Z5453,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R Z2969 u60 60),Z6516,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4087 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,(R (R Z4961 u12 12) u76 76),Z1723,Z1723⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5668,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R u124 Z3103 124),Z6682,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3422,Z7131,(R u65 Z68 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4316,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z1947 u40 40),Z5111,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2654 u60 60),Z6074,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z300,Z3671,Z7582,Z300⟩,⟨(R (R Z1359 u82 82) u94 94),Z4527,(R (R Z1359 u82 82) u94 94),(R (R Z1359 u82 82) u94 94)⟩,⟨Z2178,Z5345,Z2178,Z2178⟩,⟨(R u103 Z2816 103),Z6276,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z561 u76 76),Z3868,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1503 29),(R (R Z4906 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),Z5514,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2991,Z6548,Z2991,Z2991⟩⟩,⟨⟨Z969,(R (R Z4108 u12 12) u76 76),Z969,Z969⟩,⟨Z1762,(R (R Z4980 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u49 Z2502 49),Z5778,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3183,(R Z6763 u64 64),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,Z7246,(R u65 Z117 65)⟩,⟨(R Z1197 u88 88),Z4356,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1975,Z5188,Z1975,Z1975⟩,⟨(R u49 Z2682 49),Z6118,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3733,(R Z7704 u64 64),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1400,Z4595,Z1400,Z1400⟩,⟨Z2210,Z5375,Z2210,Z2210⟩,⟨Z2841,(R Z6380 u82 82),Z2841,Z2841⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4050 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1567 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2339 45),Z5557,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3033 124),Z6584,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z992,Z4152,Z992,Z992⟩,⟨Z1815,(R (R Z5000 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u113 Z2520 113),Z5954,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3260,Z6833,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3309 124),(R Z6873 u64 64),(R u65 Z21 65)⟩,⟨Z1035,Z4236,Z1035,Z1035⟩,⟨(R u104 Z1851 104),(R (R Z5025 u12 12) u76 76),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2575,Z6003,Z2575,Z2575⟩⟩,⟨⟨Z194,Z3585,(R Z7490 u82 82),Z194⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4422,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5301,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨Z2762,Z6182,Z2762,Z2762⟩⟩,⟨⟨Z492,Z3794,Z7761,Z492⟩,⟨Z1444,Z4668,Z1444,Z1444⟩,⟨Z2242,Z5427,Z2242,Z2242⟩,⟨(R u113 Z2928 113),Z6434,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4072 u12 12) u76 76),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u80 Z1651 80),(R (R Z4947 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5615,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u124 Z3091 124),(R Z6652 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3351,Z7029,(R u1 Z38 1)⟩,⟨Z1095,Z4274,Z1095,Z1095⟩,⟨(R u45 Z1879 45),(R (R Z5053 u12 12) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2613 113),Z6030,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,Z3639,(R Z7532 u82 82),Z281⟩,⟨Z1322,Z4474,Z1322,Z1322⟩,⟨Z2151,Z5328,Z2151,Z2151⟩,⟨Z2783,(R Z6238 u82 82),Z2783,Z2783⟩⟩,⟨⟨(R Z535 u12 12),Z3830,(R Z7826 u64 64),(R Z535 u12 12)⟩,⟨(R u93 Z1490 93),Z4707,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),Z5459,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2975 124),Z6526,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z907,(R (R Z4095 u12 12) u76 76),Z907,Z907⟩,⟨Z1735,(R (R Z4966 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u104 Z2478 104),Z5711,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6700 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3452,Z7165,(R u1 Z89 1)⟩,⟨(R u24 Z1149 24),Z4322,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u104 Z1951 104),Z5123,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u124 Z2663 124),Z6082,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z326 u39 39),Z3677,(R Z7596 u64 64),(R Z326 u39 39)⟩,⟨Z1369,Z4536,Z1369,Z1369⟩,⟨Z2184,Z5351,Z2184,Z2184⟩,⟨Z2820,(R Z6292 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3876,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),(R (R Z4910 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2326 109),Z5527,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3016,Z6556,Z3016,Z3016⟩⟩,⟨⟨Z979,(R (R Z4117 u12 12) u76 76),Z979,Z979⟩,⟨Z1785,(R (R Z4985 u12 12) u76 76),Z1785,Z1785⟩,⟨(R u113 Z2508 113),Z5796,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3207 u94 94),(R Z6800 u82 82),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R Z7286 u64 64),(R u65 Z127 65)⟩,⟨(R u24 Z1202 24),Z4372,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5203,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u113 Z2713 113),Z6132,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3741,(R Z7729 u64 64),(R u1 Z421 1)⟩,⟨Z1407,Z4602,Z1407,Z1407⟩,⟨Z2220,Z5380,Z2220,Z2220⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z6388 u82 82),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z741,(R (R Z4055 u12 12) u76 76),Z741,Z741⟩,⟨(R u93 Z1581 93),(R (R Z4928 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2360 109),Z5572,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3038,Z6596,Z3038,Z3038⟩⟩,⟨⟨(R u24 Z996 24),Z4172,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1822,(R (R Z5005 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u49 Z2524 49),Z5962,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3292,Z6839,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,(R Z6882 u64 64),(R u65 Z25 65)⟩,⟨(R Z1039 u82 82),Z4248,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u104 Z1855 104),(R (R Z5037 u12 12) u76 76),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2579 49),Z6010,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3596,(R Z7499 u82 82),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),Z4443,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z5308,Z2083,Z2083⟩,⟨Z2770,Z6196,Z2770,Z2770⟩⟩,⟨⟨Z505,Z3810,Z7776,Z505⟩,⟨(R u124 Z1452 124),Z4676,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2253,Z5433,Z2253,Z2253⟩,⟨Z2942,Z6494,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4076 u12 12) u76 76),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4952 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5636,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u124 Z3095 124),Z6660,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,(R Z7067 u64 64),(R u1 Z42 1)⟩,⟨Z1105,Z4294,Z1105,Z1105⟩,⟨(R u109 Z1906 109),Z5083,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),(R Z6048 u82 82),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z291,Z3645,(R Z7546 u82 82),Z291⟩,⟨Z1336,Z4488,Z1336,Z1336⟩,⟨Z2157,Z5334,Z2157,Z2157⟩,⟨Z2787,Z6250,Z2787,Z2787⟩⟩,⟨⟨Z551,Z3849,Z7844,Z551⟩,⟨(R u93 Z1494 93),Z4716,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z5475,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z2983 124),Z6533,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z953,(R (R Z4100 u12 12) u76 76),Z953,Z953⟩,⟨Z1754,(R (R Z4970 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u49 Z2490 49),Z5743,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6712 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3458,Z7177,(R u1 Z99 1)⟩,⟨(R u24 Z1158 24),Z4336,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u104 Z1961 104),Z5153,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u124 Z2668 124),Z6094,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z343,Z3710,(R Z7617 u64 64),Z343⟩,⟨Z1380,Z4548,Z1380,Z1380⟩,⟨Z2188,Z5359,Z2188,Z2188⟩,⟨(R u103 Z2827 103),(R Z6360 u82 82),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3880,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R (R Z4915 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2331 45),Z5537,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3021 u60 60),(R Z6566 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z983,Z4122,Z983,Z983⟩,⟨Z1789,(R (R Z4990 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2512 113),Z5806,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3232 u64 64),Z6807,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3506,(R Z7318 u82 82),Z139⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4386,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5223,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2731,Z6144,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),Z3760,Z7735,(R u65 Z446 65)⟩,⟨Z1411,Z4614,Z1411,Z1411⟩,⟨Z2225,Z5399,Z2225,Z2225⟩,⟨Z2871,(R (R Z6400 u64 64) u82 82),Z2871,Z2871⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4060 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z4933 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2364 109),Z5580,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3079 124),(R Z6600 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u24 Z1000 24),Z4184,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1832,(R (R Z5010 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u49 Z2528 49),(R Z5974 u82 82),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u124 Z3297 124),(R Z6847 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36649 ok36649)
