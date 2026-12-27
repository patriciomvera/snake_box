import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s26784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 129756868477016) (lf 57349)) (node (lf 103916265447573) (lf 123155906297886) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973401673) (lf 8265105215404137693238) (lf 5973401673) (lf 5973401673)) (node (lf 13724936103172250681396) (lf 1130537662727225452) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1215997189164187654) (lf 1144008874291871788) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1466523) (lf 131952670539816) (lf 1466523) (lf 1466523)) (node (lf 12986944728738600517712) (lf 9372062992111659581512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 66528440295513) (lf 1044953867785797640) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 417827) (lf 13690830883) (lf 417827) (lf 417827)) (node (lf 11953940561512599404548) (lf 8855401020266358947884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577798375) (lf 108862053597192) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 1044953867785797646) (lf 3211529) (lf 3211529))) (node (node (lf 1417261) (lf 9371702681051725103134) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 9298276001523035996206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 972868789379727398) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195205) (lf 118758396592166) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 136350381572163) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503578662) (lf 9298275992726942973982) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454570696) (lf 7896125303430559924288) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104664461493) (lf 127550328242184) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080563219) (lf 1080962874132160564) (lf 2080563219) (lf 2080563219)) (node (lf 1024061) (lf 6715398563727063498796) (lf 1024061) (lf 1024061)) (node (lf 1892581) (lf 9371954907919625748556) (lf 1892581) (lf 1892581)) (node (lf 1121531563521933496) (lf 1044925280483049484) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 99517413499013) (lf 15033172003) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007083520135) (lf 98967723868206) (lf 127007083520135) (lf 127007083520135)) (node (lf 66528037642313) (lf 2056200) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 127553281785876) (lf 3391773) (lf 3391773))) (node (node (lf 1062952877763674276) (lf 7084333437505344225310) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513271052884082760) (lf 8855337974269622157364) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9298240007367613317292) (lf 2056376) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3293523) (lf 1071975470918910040) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13221798021) (lf 963859941058854942) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651826838) (lf 7896017203845363302440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 9371909865326282195008) (lf 1728715) (lf 1728715)) (node (lf 65428660084791) (lf 101166075904008) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 819742003734659206) (lf 918839882200645667) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341871) (lf 100067101294636) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 138554572243056) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050138345532) (lf 15972810764) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127005875314855) (lf 17047249022) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 8265006131814288850990) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835670185) (lf 1269774) (lf 136904835670185) (lf 136904835670185)) (node (lf 3162407) (lf 9003074039953478221846) (lf 3162407) (lf 3162407))) (node (node (lf 16174817455) (lf 8855247890182446678046) (lf 16174817455) (lf 16174817455)) (node (lf 16443285653) (lf 9150548929844295155764) (lf 16443285653) (lf 16443285653)) (node (lf 1080995317913796782) (lf 138001997496390) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3539297) (lf 8560181070686570725444) (lf 3539297) (lf 3539297)))) (node (node (node (lf 108862792450183) (lf 1144006675268616232) (lf 108862792450183) (lf 108862792450183)) (node (lf 1007677) (lf 7527172394363048755240) (lf 1007677) (lf 1007677)) (node (lf 2072797) (lf 123158724870216) (lf 2072797) (lf 2072797)) (node (lf 140204310421719) (lf 130854232637448) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269899) (lf 918844288233209928) (lf 1269899) (lf 1269899)) (node (lf 21475369022) (lf 8265042159511796252716) (lf 21475369022) (lf 21475369022)) (node (lf 15906676901) (lf 9372063005305799114848) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 11140382734) (lf 3162371) (lf 3162371))) (node (node (lf 1333122667058085896) (lf 1135043453861691459) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1044953874296258756) (lf 117659421818926) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68727060930667) (lf 1130533258909286422) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506485) (lf 118758262374436) (lf 3506485) (lf 3506485))) (node (node (lf 12148170899) (lf 9371810767442782191646) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 8265042165009354391606) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175177961) (lf 138005084799056) (lf 16175177961) (lf 16175177961)) (node (lf 3375473) (lf 8781695123058330501190) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 9076870068527682142312) (lf 77978150488493595035746308)) (node (lf 103915996881045) (lf 139648580960286) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120967257) (lf 9150593966940080570422) (lf 8120967257) (lf 8120967257)) (node (lf 16712114419) (lf 1108016360619688046) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013707411) (lf 11677491246) (lf 12013707411) (lf 12013707411)) (node (lf 2056347) (lf 8265105207707556298792) (lf 2056347) (lf 2056347)) (node (lf 1585320401323098192) (lf 131955086458956) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1693419988264484952) (lf 1071984262045827080) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1466531) (lf 963882476215304227) (lf 1466531) (lf 1466531)) (node (lf 15369576645) (lf 8855446056262632734764) (lf 15369576645) (lf 15369576645)) (node (lf 16040911047) (lf 118757658394632) (lf 16040911047) (lf 16040911047)) (node (lf 3195149) (lf 1108013059601661966) (lf 3195149) (lf 3195149))) (node (node (lf 11068316684945203691532) (lf 7084324430306089467934) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1062970472097464516) (lf 100067638165556) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091597) (lf 1071947981182058534) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342661) (lf 129753513033766) (lf 3342661) (lf 3342661)))) (node (node (node (lf 872488965) (lf 783715955963707422) (lf 872488965) (lf 872488965)) (node (lf 101717107957927) (lf 7379472340983537303592) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007709) (lf 9298077853035035983936) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 12348145672) (lf 2023543) (lf 2023543))) (node (node (lf 5838725143) (lf 1144013269854871604) (lf 5838725143) (lf 5838725143)) (node (lf 16980091061) (lf 8264925065921484406828) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 9372062994310682837068) (lf 1876131) (lf 1876131)) (node (lf 1121530463204868280) (lf 11140382732) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8412526040113757855906) (lf 16107044899) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486466154191170060422) (lf 7379517380278345973806) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751488355205487820872) (lf 16845832204) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522845) (lf 972878684648833046) (lf 3522845) (lf 3522845))) (node (node (lf 11142328850567594852390) (lf 7895990176750040891422) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7718232147) (lf 8265060178308352278580) (lf 7718232147) (lf 7718232147)) (node (lf 69826572574823) (lf 138001863278660) (lf 69826572574823) (lf 69826572574823)) (node (lf 3277145) (lf 1062977067757174888) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1543577607) (lf 1135014319085289502) (lf 1543577607) (lf 1543577607)) (node (lf 136901614297269) (lf 7084369471799921393704) (lf 136901614297269) (lf 136901614297269)) (node (lf 1663131) (lf 9150666030031676768320) (lf 1663131) (lf 1663131)) (node (lf 65427854778423) (lf 1071946878649925640) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 963870386419851398) (lf 12886237248) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12819292335) (lf 9371765739143089799212) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 139654889193596) (lf 7852630117) (lf 7852630117)) (node (lf 1139548160517701820) (lf 1071939182068416526) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 6715398561535624495238) (lf 1117010366271782998) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333745221) (lf 9371810776238875213870) (lf 57730333745221) (lf 57730333745221)) (node (lf 9150634525732254580904) (lf 747682760227078164) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326247) (lf 91270471270436) (lf 3326247) (lf 3326247))) (node (node (lf 1581229) (lf 7527091324072197799966) (lf 1581229) (lf 1581229)) (node (lf 1098997070428668052) (lf 9298167918430513791028) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1974385) (lf 1130531063107223622) (lf 1974385) (lf 1974385)) (node (lf 3309923) (lf 1062957271447371844) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9740205152082650513412) (lf 900827139401121836) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 417835) (lf 8855337967672552390696) (lf 417835) (lf 417835)) (node (lf 8523620447) (lf 139651399532616) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323383) (lf 972885277557686280) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302559) (lf 963880277192015907) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 112161729380396) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 10401972232) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227907) (lf 107757508788238) (lf 3227907) (lf 3227907))) (node (node (lf 12416524453) (lf 1144052852273938499) (lf 12416524453) (lf 12416524453)) (node (lf 127557845983430) (lf 138550143057966) (lf 127557845983430) (lf 127557845983430)) (node (lf 62129722662957) (lf 747687708499165220) (lf 62129722662957) (lf 62129722662957)) (node (lf 3391803) (lf 129753378816036) (lf 3391803) (lf 3391803))) (node (node (lf 8929043885775664726162) (lf 8855337962174994251806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804116066455) (lf 112162400469046) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896691) (lf 1044953871208480856) (lf 16577896691) (lf 16577896691)) (node (lf 3178869) (lf 1071975465952673872) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 9002857885867424759956) (lf 9298122870339612098590) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 9372080996614564446262) (lf 14564384969) (lf 14564384969)) (node (lf 16443662517) (lf 16375832692) (lf 16443662517) (lf 16443662517))) (node (node (lf 1220629) (lf 918833285130903604) (lf 1220629) (lf 1220629)) (node (lf 4362575917) (lf 8855446054063609479208) (lf 4362575917) (lf 4362575917)) (node (lf 843877) (lf 8265105227498765598796) (lf 843877) (lf 843877)) (node (lf 136905775456473) (lf 15838576648) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 29139809902597) (lf 1135019267223158860) (lf 29139809902597) (lf 29139809902597)) (node (lf 8412634141899923931268) (lf 9150666019036560490540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 138004547862536) (lf 15503777959) (lf 15503777959)) (node (lf 3162383) (lf 828744804740546580) (lf 3162383) (lf 3162383))) (node (node (lf 11068532865973856010252) (lf 7895981169550786134046) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1062970472097464516) (lf 105565196386356) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590573) (lf 138001998348358) (lf 139104127590573) (lf 139104127590573)) (node (lf 3293511) (lf 972886383511928902) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 900806791724818462) (lf 1409392645) (lf 1409392645)) (node (lf 135802102669479) (lf 8855211866882985787432) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 131954281152576) (lf 1810643) (lf 1810643)) (node (lf 69827109511271) (lf 118753161494536) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 47832447049751) (lf 12214255651) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592311) (lf 7084360466799689891884) (lf 4362592311) (lf 4362592311)) (node (lf 1892515) (lf 136353804124246) (lf 1892515) (lf 1892515)) (node (lf 2072827) (lf 108857020432396) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 16644333688) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 8264961095818015064110) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803303) (lf 138004547862540) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473695) (lf 972859988790345750) (lf 3473695) (lf 3473695))) (node (node (lf 12819226791) (lf 9297942726354516951070) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 9371864822732938641460) (lf 1728659) (lf 1728659)) (node (lf 13503521126143666995246) (lf 1130533261996294212) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3539291) (lf 15570763880) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617368583) (lf 900827139132686376) (lf 2617368583) (lf 2617368583)) (node (lf 136901614280873) (lf 7527136365566029725736) (lf 136901614280873) (lf 136901614280873)) (node (lf 794717) (lf 9372062987713613070400) (lf 794717) (lf 794717)) (node (lf 136905775538391) (lf 972868784883023880) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5972877321) (lf 963875879145463872) (lf 5972877321) (lf 5972877321)) (node (lf 17114325167) (lf 8265006130714777223212) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 9150666042126304673878) (lf 7852564517) (lf 7852564517)) (node (lf 14093884496544902529086) (lf 1044925280483049486) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8486322024707295297670) (lf 1135024762163740739) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 9298059828740921819182) (lf 48933703852041) (lf 48933703852041)) (node (lf 109412288176133265261412394) (lf 1130533258775068692) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3359023) (lf 12349374500) (lf 3359023) (lf 3359023))) (node (node (lf 1974465) (lf 9297978755151535980574) (lf 1974465) (lf 1974465)) (node (lf 65426915254343) (lf 7527136373262611120182) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129722695761) (lf 13288824902) (lf 62129722695761) (lf 62129722695761)) (node (lf 3309929) (lf 127556503011396) (lf 3309929) (lf 3309929)))) (node (node (node (lf 5167489035) (lf 11543273516) (lf 5167489035) (lf 5167489035)) (node (lf 1548459) (lf 7896125290236420390952) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 9298122893429356281928) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957968363702) (lf 972886377069330440) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1581215) (lf 1117002666804314147) (lf 1581215) (lf 1581215)) (node (lf 1614019) (lf 9371864818334892130348) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 85222217662472) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 1044943972181000206) (lf 3350935) (lf 3350935))) (node (node (lf 3154485291) (lf 7084306415907579953182) (lf 3154485291) (lf 3154485291)) (node (lf 1053954476615417994) (lf 9150548926545760272430) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792429645) (lf 1044925283906158628) (lf 68726792429645) (lf 68726792429645)) (node (lf 3375425) (lf 1062950678270148646) (lf 3375425) (lf 3375425))) (node (node (lf 11363464594523139899412) (lf 112160789856286) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076770979996205891734) (lf 9150503894947532996662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 1130533264412213352) (lf 2007157) (lf 2007157)) (node (lf 3162487) (lf 1099005860212703312) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 1499191) (lf 9371954882630858309662) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 8855337980866691924032) (lf 15101272265) (lf 15101272265)) (node (lf 16712114405) (lf 939622408) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147925139) (lf 12080144436) (lf 12147925139) (lf 12147925139)) (node (lf 499765) (lf 9150666016837537234984) (lf 499765) (lf 499765)) (node (lf 942187) (lf 9371909871923351961676) (lf 942187) (lf 942187)) (node (lf 136905641238713) (lf 5368823820) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 88255274414894044026257412) (lf 1144026468625399884) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736542807803314182) (lf 9372062976718496792620) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129454243881) (lf 138005084798984) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408153) (lf 972878684514615316) (lf 3408153) (lf 3408153))) (node (node (lf 12684992677) (lf 9297933719155262193694) (lf 12684992677) (lf 12684992677)) (node (lf 62128917192781) (lf 9371810779537410097204) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 138004548485228) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3490125) (lf 127555697705040) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630683653) (lf 918841536971112478) (lf 4630683653) (lf 4630683653)) (node (lf 7010591510958326464662) (lf 95668786282536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 8265105220901695832128) (lf 1827027) (lf 1827027)) (node (lf 66528440279095) (lf 101165002031112) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 100615985488007) (lf 1116992774085738550) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309039) (lf 8264952087519248678956) (lf 4228309039) (lf 4228309039)) (node (lf 1990851) (lf 136354475212896) (lf 1990851) (lf 1990851)) (node (lf 2072701) (lf 655372) (lf 2072701) (lf 2072701))) (node (node (lf 88858040197222780681601030) (lf 16912449603) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874311) (lf 7379562416274619760686) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 2056204) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195173) (lf 8781623039076013375510) (lf 3195173) (lf 3195173))) (node (node (lf 12953444525) (lf 7379508364282998194206) (lf 12953444525) (lf 12953444525)) (node (lf 16443449541) (lf 136351522422836) (lf 16443449541) (lf 16443449541)) (node (lf 140203773485231) (lf 13154607172) (lf 140203773485231) (lf 140203773485231)) (node (lf 3440993) (lf 1108019661100728436) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4765048839) (lf 11275624488) (lf 4765048839) (lf 4765048839)) (node (lf 1116998273120764072) (lf 8855301938875533361192) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1843421) (lf 8855355999663247949896) (lf 1843421) (lf 1843421)) (node (lf 140204444672183) (lf 12348686344) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 153937533648904) (lf 1144019869408149568) (lf 153937533648904) (lf 153937533648904)) (node (lf 175926223028284) (lf 9371810775139363586092) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241477) (lf 9372062999808240975958) (lf 15638241477) (lf 15638241477)) (node (lf 1148555360443678910) (lf 91264834125838) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 57727112241161) (lf 1080987068958376032) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 8265060175009817395246) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 101165472858134) (lf 16040943819) (lf 16040943819)) (node (lf 3375413) (lf 8781541981979301953572) (lf 3375413) (lf 3375413))) (node (node (lf 3557187603) (lf 8265006123018195828766) (lf 3557187603) (lf 3557187603)) (node (lf 103366625961301253300994070) (lf 8855301946572114755638) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1657386792527921232) (lf 127553751547984) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3244397) (lf 13288210502) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9887797121270128132100) (lf 1008900885470511148) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564843) (lf 9298077839840896450600) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 9371954905720602493000) (lf 14967038111) (lf 14967038111)) (node (lf 9372058511608756486326) (lf 118753162035208) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1335331) (lf 1135017070347386952) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 136350985551916) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 12349300744) (lf 7986798663) (lf 7986798663)) (node (lf 3514795) (lf 118753162035214) (lf 3514795) (lf 3514795))) (node (node (lf 15772000427) (lf 8264898036627138740254) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 9298167915131978907694) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824868412175078228012) (lf 101166211096614) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3506497) (lf 1044926379995037734) (lf 3506497) (lf 3506497))) (node (node (lf 101716973740197) (lf 9150503881753393463326) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 131953610063926) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727597867109) (lf 1130538761970434152) (lf 68727597867109) (lf 68727597867109)) (node (lf 3449251) (lf 15972810832) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3391869) (lf 130856380121176) (lf 90119)) (node (lf 101716973625493) (lf 131951999451166) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901719) (lf 8855401025763917086774) (lf 8120901719) (lf 8120901719)) (node (lf 13724918087124272316468) (lf 15838961772) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1543675923) (lf 1144008871808360492) (lf 1543675923) (lf 1543675923)) (node (lf 2056371) (lf 136350717116456) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348696) (lf 9372081006510169096264) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528306077785) (lf 1071975465952673800) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1351843) (lf 13691543628) (lf 1351843) (lf 1351843)) (node (lf 13758963909) (lf 9150548925446248644652) (lf 13758963909) (lf 13758963909)) (node (lf 15638257863) (lf 138001997414408) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 1108004263508508686) (lf 3293449) (lf 3293449))) (node (node (lf 24741897609229) (lf 6420241643651337650206) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939107644646129676) (lf 9372062977818008420398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307900154029) (lf 1044926383417786406) (lf 130307900154029) (lf 130307900154029)) (node (lf 3227973) (lf 8707908129171172032550) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 756694358199435294) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578646) (lf 9372062969021915398174) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778333) (lf 8265060184905422045248) (lf 778333) (lf 778333)) (node (lf 16980549813) (lf 98312) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838659603) (lf 1135006073083625524) (lf 5838659603) (lf 5838659603)) (node (lf 12953559221) (lf 7084333445201925619756) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 9298239989218691383372) (lf 1925349) (lf 1925349)) (node (lf 1121531563521802424) (lf 11006148620) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 125906229502117) (lf 15033720928) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789314) (lf 7896017207143898185774) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66528037642281) (lf 16844439564) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440925) (lf 828752501456273430) (lf 3440925) (lf 3440925))) (node (node (lf 1433647) (lf 7379481342685233922078) (lf 1433647) (lf 1433647)) (node (lf 1513271053890756684) (lf 9371846808334429126708) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1957999) (lf 891820488761327684) (lf 1957999) (lf 1957999)) (node (lf 3359063) (lf 1098997068683182168) (lf 3359063) (lf 3359063)))) (node (node (node (lf 107763146588293) (lf 1080953531370700830) (lf 107763146588293) (lf 107763146588293)) (node (lf 9076653868811560468630) (lf 8264952085320225423400) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 9150593972437638709312) (lf 2056403) (lf 2056403)) (node (lf 69826975162455) (lf 891802890870751240) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 963857191810515078) (lf 918839882200670272) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341855) (lf 7896026213243641315372) (lf 8523341855) (lf 8523341855)) (node (lf 7852597349) (lf 139654083887216) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054703836) (lf 891795194289242126) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 100617059360903) (lf 1008923970718318627) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852101) (lf 8855301942174068244526) (lf 48933703852101) (lf 48933703852101)) (node (lf 9150666052579048063176) (lf 2056206) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3211559) (lf 828753601907441700) (lf 3211559) (lf 3211559))) (node (node (lf 1974447) (lf 9150395795362336374814) (lf 1974447) (lf 1974447)) (node (lf 1098999269854691524) (lf 9298122882434240004148) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1144046262788374702) (lf 972886381565771846) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3162467) (lf 108864805060676) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2751537159) (lf 878300894926897196) (lf 2751537159) (lf 2751537159)) (node (lf 516147) (lf 109962437656616) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 131954818023496) (lf 16980353229) (lf 16980353229)) (node (lf 140204310421687) (lf 1507336) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 156134677839884) (lf 13423108168) (lf 156134677839884) (lf 156134677839884)) (node (lf 21475369020) (lf 8855337969871575646252) (lf 21475369020) (lf 21475369020)) (node (lf 16443547845) (lf 9372081019704308629600) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 127555697704974) (lf 3187075) (lf 3187075))) (node (node (lf 1333122667058069512) (lf 1144050655733727352) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 118760746303684) (lf 123156980039726) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129722712109) (lf 1098963531296833558) (lf 62129722712109) (lf 62129722712109)) (node (lf 3359031) (lf 8707908128071660404772) (lf 3359031) (lf 3359031))) (node (node (lf 16308936883) (lf 7527172388865490616350) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 8855337975369133785142) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507124990184) (lf 138005219033168) (lf 132507124990184) (lf 132507124990184)) (node (lf 3408241) (lf 9003056051943247773766) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 130857453863016) (lf 1106053)) (node (lf 134702322458773) (lf 8265105202209998159902) (lf 134702322458773) (lf 134702322458773)) (node (lf 8120901705) (lf 9298167919530025418806) (lf 8120901705) (lf 8120901705)) (node (lf 136905641320629) (lf 1130538762373087342) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013723795) (lf 1144021519413788718) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150015983770) (lf 8855401018067335692328) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321433) (lf 136353133035596) (lf 15101321433) (lf 15101321433)) (node (lf 1693419988130267224) (lf 1099005860212703240) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1351717) (lf 1008918479804039244) (lf 1351717) (lf 1351717)) (node (lf 13490495621) (lf 9150593961442522431532) (lf 13490495621) (lf 13490495621)) (node (lf 16040911015) (lf 138003205521416) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 15570108430) (lf 3244301) (lf 3244301))) (node (node (lf 11068532865973856059428) (lf 7379472335485979164702) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 120960038027460) (lf 8264961099116549947444) (lf 120960038027460) (lf 120960038027460)) (node (lf 139104396091565) (lf 11141341222) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162439) (lf 9076870032243798425638) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 810737553727979550) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091751) (lf 7527046293573482151976) (lf 105015777091751) (lf 105015777091751)) (node (lf 778315) (lf 9371864829330008408128) (lf 778315) (lf 778315)) (node (lf 69827109511283) (lf 107756703039496) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 3691175943) (lf 864791194952532022) (lf 3691175943) (lf 3691175943)) (node (lf 16980091053) (lf 9297942734051098345516) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 9372081008709192351820) (lf 1925351) (lf 1925351)) (node (lf 1024123) (lf 1507340) (lf 1024123) (lf 1024123))) (node (node (lf 8412490009117514285188) (lf 16107462768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 7527091332868290822190) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820840) (lf 138001863180300) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359007) (lf 1062950677196406806) (lf 3359007) (lf 3359007))) (node (node (lf 11142328850567594852366) (lf 8264925058224903012382) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512451469747699730) (lf 8855355988668131672116) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 69826572574767) (lf 1130522266879852612) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359067) (lf 1071984267011932264) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617319431) (lf 1144001175226703902) (lf 2617319431) (lf 2617319431)) (node (lf 136902151184567) (lf 7379517376979811090472) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956932425629850) (lf 9298239982621621616704) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 113039213253971786519593046) (lf 11006148616) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 7896026205551422750854) (lf 12885450816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 7527136367765052981292) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 9150593984532266614870) (lf 7315693637) (lf 7315693637)) (node (lf 9335178535360133824700) (lf 747687700647411726) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8486322024707362447522) (lf 1117010363385823299) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933166948361) (lf 109962840309806) (lf 48933166948361) (lf 48933166948361)) (node (lf 9150666052579047833768) (lf 101165472841748) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457321) (lf 972878685588357156) (lf 3457321) (lf 3457321))) (node (node (lf 1974445) (lf 100066161770526) (lf 1974445) (lf 1974445)) (node (lf 1098999269451923604) (lf 9371954894725486215220) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 62129856946281) (lf 1130533262130511942) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342691) (lf 13153992772) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1006739467) (lf 918841537910636588) (lf 1006739467) (lf 1006739467)) (node (lf 11585104751533025017898) (lf 9298059825442386935848) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6510338079) (lf 8265105225299742343240) (lf 6510338079) (lf 6510338079)) (node (lf 140204310192311) (lf 1044942872669356040) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1288081174635470870) (lf 963880277192015939) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 581699) (lf 7896125292435443646508) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 16844423176) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 1044942872669356046) (lf 3293443) (lf 3293443))) (node (node (lf 15637749925) (lf 6346436652957855711262) (lf 15637749925) (lf 15637749925)) (node (lf 127557845983428) (lf 139649654702126) (lf 127557845983428) (lf 127557845983428)) (node (lf 68727060930637) (lf 101166076878884) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440955) (lf 130852890460196) (lf 3440955) (lf 3440955))) (node (node (lf 1482805) (lf 9150485867354883948574) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571270) (lf 7896125297933001785398) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880275) (lf 1071975468972752984) (lf 16577880275) (lf 16577880275)) (node (lf 3228021) (lf 14496235600) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 9002839869819446395028) (lf 9371909846634584522782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711885015) (lf 7527172407557188288576) (lf 16711885015) (lf 16711885015)) (node (lf 139104933028069) (lf 16846323828) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 172051) (lf 918841538447507508) (lf 172051) (lf 172051)) (node (lf 532541) (lf 9150593959243499175976) (lf 532541) (lf 532541)) (node (lf 942181) (lf 8855401037858544992332) (lf 942181) (lf 942181)) (node (lf 136905775456441) (lf 15972810760) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88253503491431971867082756) (lf 1135019269370642508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 9298239971626505338924) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 130852286480392) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211535) (lf 7969669061156398088212) (lf 3211535) (lf 3211535))) (node (node (lf 11611234469) (lf 8264916051025648255006) (lf 11611234469) (lf 11611234469)) (node (lf 129757137707204) (lf 8265006135112823734324) (lf 129757137707204) (lf 129757137707204)) (node (lf 130307497500845) (lf 118759605100632) (lf 130307497500845) (lf 130307497500845)) (node (lf 3342663) (lf 1044943977549987910) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 900806791725080606) (lf 2483134469) (lf 2483134469)) (node (lf 135802102669463) (lf 7084333443002902364200) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 136352327729216) (lf 1810635) (lf 1810635)) (node (lf 69827109511255) (lf 127550328258568) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 100615985488019) (lf 12215148598) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592303) (lf 7379508371979579588652) (lf 4362592303) (lf 4362592303)) (node (lf 1990891) (lf 138552827412566) (lf 1990891) (lf 1990891)) (node (lf 2089211) (lf 1044943972181000204) (lf 2089211) (lf 2089211))) (node (node (lf 30239724216359) (lf 16643981379) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 8855256906177794457646) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 138004682096652) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490079) (lf 1044917583902015510) (lf 3490079) (lf 3490079))) (node (node (lf 16040452263) (lf 9371729702649489375262) (lf 16040452263) (lf 16040452263)) (node (lf 16309215443) (lf 117659824472116) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735787) (lf 1071964473856475204) (lf 140203907735787) (lf 140203907735787)) (node (lf 3318163) (lf 1071986466035187820) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 918826688060915747) (lf 4764852231) (lf 4764852231)) (node (lf 864792845495992488) (lf 105564391079976) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369933) (lf 9372081002112122585152) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538359) (lf 1062940778772611080) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5972860937) (lf 1135012670153392192) (lf 5972860937) (lf 5972860937)) (node (lf 17114325151) (lf 8855301941074556616748) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 9298239994716249522262) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544902398014) (lf 1071946878649925646) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1384489) (lf 1144031964036055126) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 9371846805035894243374) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 9933119508) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 7305793448880598712356) (lf 3457327) (lf 3457327))) (node (node (lf 1080969475363537064) (lf 9371765731446508404766) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 48934106488855) (lf 105565330604086) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792662171752) (lf 16845946950) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342697) (lf 972886377069412422) (lf 3342697) (lf 3342697)))) (node (node (node (lf 3020005381) (lf 963864884028997667) (lf 3020005381) (lf 3020005381)) (node (lf 1548443) (lf 8265060171711282511912) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 9371909869724328706120) (lf 15101321431) (lf 15101321431)) (node (lf 9372063017957968232630) (lf 1044943972181000200) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1843359) (lf 1117002671837872200) (lf 1843359) (lf 1843359)) (node (lf 1630403) (lf 117659287601196) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 90170355646472) (lf 7047274535) (lf 7047274535)) (node (lf 3416479) (lf 1071965570347876366) (lf 3416479) (lf 3416479))) (node (node (lf 7181033515) (lf 7379454321087469649950) (lf 7181033515) (lf 7181033515)) (node (lf 1679437) (lf 9298122879135705120814) (lf 1679437) (lf 1679437)) (node (lf 68726792429613) (lf 1071946881670430756) (lf 68726792429613) (lf 68726792429613)) (node (lf 3408193) (lf 12349390886) (lf 3408193) (lf 3408193))) (node (node (lf 11363716799950764785700) (lf 7896125284738862252062) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 9076798002144061472918) (lf 9371864823832450269238) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727597867123) (lf 1071984265065775208) (lf 68727597867123) (lf 68727597867123)) (node (lf 3252619) (lf 1108013059601662032) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 65424633258023) (lf 9150666011339979096094) (lf 65424633258023) (lf 65424633258023)) (node (lf 16711950553) (lf 9150485886046581620800) (lf 16711950553) (lf 16711950553)) (node (lf 136905641205941) (lf 108856348868616) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147925125) (lf 963869282075574307) (lf 12147925125) (lf 12147925125)) (node (lf 8389107765) (lf 9298239969427482083368) (lf 8389107765) (lf 8389107765)) (node (lf 876611) (lf 8855446073854818779212) (lf 876611) (lf 876611)) (node (lf 136905641107641) (lf 114700) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 99517413531813) (lf 14362632278) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 9372080991117006307372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 135250333057032) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424537) (lf 12349243412) (lf 3424537) (lf 3424537))) (node (node (lf 15906218149) (lf 9371720695450234617886) (lf 15906218149) (lf 15906218149)) (node (lf 62128917192777) (lf 7527172400960118521908) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 130854233006190) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3178833) (lf 1507408) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 10940039198) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651925158) (lf 8264925063722461151272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 8855401031261475225664) (lf 1827019) (lf 1827019)) (node (lf 66528440148023) (lf 101165136265224) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118208171532423) (lf 1135007169977540662) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309023) (lf 9150395803058917769260) (lf 4228309023) (lf 4228309023)) (node (lf 1990819) (lf 138553498501216) (lf 1990819) (lf 1990819)) (node (lf 68727329366109) (lf 14496235532) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88859811084653856798556166) (lf 16913031292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453641) (lf 7527136368864564609070) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835899561) (lf 90170355646478) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227941) (lf 118757322850326) (lf 3227941) (lf 3227941))) (node (node (lf 1433773) (lf 7527082316872943042590) (lf 1433773) (lf 1433773)) (node (lf 14564237461) (lf 138550545711156) (lf 14564237461) (lf 14564237461)) (node (lf 140203773452463) (lf 13154345028) (lf 140203773452463) (lf 140203773452463)) (node (lf 3473761) (lf 16376070260) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208417415) (lf 963862690173468712) (lf 11208417415) (lf 11208417415)) (node (lf 516157) (lf 9150449844055423057960) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 9298077857433082495048) (lf 15101305037) (lf 15101305037)) (node (lf 136905775440087) (lf 118759604551688) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 153937533632520) (lf 1144019866924638272) (lf 153937533632520) (lf 153937533632520)) (node (lf 175926223028284) (lf 7527172396562072010796) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638241445) (lf 9372081014206750490710) (lf 15638241445) (lf 15638241445)) (node (lf 1148555360443547838) (lf 1044926379994693646) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 57727112224777) (lf 1135039060579942512) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 9150503890549486485550) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 882790749182656534) (lf 16040943787) (lf 16040943787)) (node (lf 3391797) (lf 108862657576996) (lf 3391797) (lf 3391797))) (node (node (lf 7717953587) (lf 8855301933377975222302) (lf 7717953587) (lf 7717953587)) (node (lf 103367511432038939215151126) (lf 9150449851752004452406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107241) (lf 138004279394384) (lf 132507192107241) (lf 132507192107241)) (node (lf 3309933) (lf 8560262136579375169606) (lf 3309933) (lf 3309933)))) (node (node (node (lf 25840603750411) (lf 1008913530458210348) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564827) (lf 9371864816135868874792) (lf 1564827) (lf 1564827)) (node (lf 17114587295) (lf 9298239987019668127816) (lf 17114587295) (lf 17114587295)) (node (lf 2039929) (lf 127550328799240) (lf 2039929) (lf 2039929))) (node (node (lf 303139) (lf 1144024267454660680) (lf 303139) (lf 303139)) (node (lf 11953832472922519257092) (lf 138550008840236) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7986798631) (lf 16845832200) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 127550328799246) (lf 3547567) (lf 3547567))) (node (node (lf 11745452171) (lf 8855193846986918133790) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 9371954891426951331886) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 1130511269750145062) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522881) (lf 1062940778772955174) (lf 3522881) (lf 3522881))) (node (node (lf 101716973740181) (lf 9298077834343338311710) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769431) (lf 136351656640566) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867061) (lf 15570526312) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539321) (lf 8781695132953935151192) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 135254426697816) (lf 548871)) (node (lf 134702591025317) (lf 136350046027806) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769417) (lf 9150548930943806783542) (lf 66526963769417) (lf 66526963769417)) (node (lf 13724936103172250566708) (lf 16846258284) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3422724115) (lf 1144021519279570988) (lf 3422724115) (lf 3422724115)) (node (lf 1400987) (lf 138549740404776) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 117661435084876) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264583272) (lf 14496235528) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1368227) (lf 13690830915) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 9298122878036193493036) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 10402529288) (lf 15638257831) (lf 15638257831)) (node (lf 3326217) (lf 14496235534) (lf 3326217) (lf 3326217))) (node (node (lf 59926403964941) (lf 6641602572536254922782) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871749) (lf 9372080992216517935150) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 1130531060959739942) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260741) (lf 8781695105466144456742) (lf 3260741) (lf 3260741)))) (node (node (node (lf 7158066364012550996100) (lf 774708756708950046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512780695877238806) (lf 9372080983420424912926) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761939) (lf 8855355995265201438784) (lf 761939) (lf 761939)) (node (lf 16443547829) (lf 90162369511432) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080563207) (lf 1135006070465912884) (lf 2080563207) (lf 2080563207)) (node (lf 16980123837) (lf 95669054717996) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 9372026965513663807564) (lf 1990885) (lf 1990885)) (node (lf 9187586568371679461560) (lf 882796790993436684) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 125906229436549) (lf 15033172035) (lf 125906229436549) (lf 125906229436549)) (node (lf 963880284776317062) (lf 8264952088618760306734) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129453998121) (lf 85222083428364) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473693) (lf 8707601875600417259542) (lf 3473693) (lf 3473693))) (node (node (lf 61026049810447) (lf 7527055295275178770462) (lf 61026049810447) (lf 61026049810447)) (node (lf 1513271053890756680) (lf 112162266251316) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 69826572574827) (lf 1130512371275055172) (lf 69826572574827) (lf 69826572574827)) (node (lf 3424599) (lf 1108004267937939544) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1105927) (lf 1116982328389730334) (lf 1105927) (lf 1105927)) (node (lf 106115288719541) (lf 9150395800859894513704) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 9298167925027583557696) (lf 1728667) (lf 1728667)) (node (lf 69826975162423) (lf 1044925280483049480) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 963870386419851410) (lf 918841539252813888) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953575607) (lf 8855256905078282829868) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 138555109113976) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054703804) (lf 82468740972558) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 127005875364007) (lf 1080981569252753494) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 9150449847353957941294) (lf 57729796874309) (lf 57729796874309)) (node (lf 9150666052579048063144) (lf 698140415546802196) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227943) (lf 8707610890496253411364) (lf 3227943) (lf 3227943))) (node (node (lf 1417385) (lf 9297969747952281223198) (lf 1417385) (lf 1417385)) (node (lf 990910679371776148) (lf 8855446060660679245876) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1144046262788341934) (lf 1130522267014070342) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3195235) (lf 972885277557784644) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2751537157) (lf 864785690750451747) (lf 2751537157) (lf 2751537157)) (node (lf 516139) (lf 7896107275837910876200) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 136352864600136) (lf 1826911) (lf 1826911)) (node (lf 135805995245751) (lf 891820483057057800) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 156136825651220) (lf 13422362691) (lf 156136825651220) (lf 156136825651220)) (node (lf 1581247) (lf 9298059827641410191404) (lf 1581247) (lf 1581247)) (node (lf 16443547813) (lf 9372081028500401651824) (lf 16443547813) (lf 16443547813)) (node (lf 3195139) (lf 1507342) (lf 3195139) (lf 3195139))) (node (node (lf 12416524455) (lf 1144050653250650179) (lf 12416524455) (lf 12416524455)) (node (lf 127556839325892) (lf 131953073193006) (lf 127556839325892) (lf 127556839325892)) (node (lf 68726792478797) (lf 1107970730551590934) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424567) (lf 8781695104366632828964) (lf 3424567) (lf 3424567))) (node (node (lf 16308953267) (lf 109961766567966) (lf 16308953267) (lf 16308953267)) (node (lf 118211661586583) (lf 9298059833138968330294) (lf 118211661586583) (lf 118211661586583)) (node (lf 1990771) (lf 1269840) (lf 1990771) (lf 1990771)) (node (lf 3457393) (lf 127556637229126) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 130857722298476) (lf 1138821)) (node (lf 6936804533563976614036) (lf 8855401012569777553438) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691900407449987498056) (lf 9371954895824997842998) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16980549875) (lf 15973179502) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161207443) (lf 864790095440904244) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 9298122875837170237480) (lf 1548349) (lf 1548349)) (node (lf 15101305049) (lf 138552156323916) (lf 15101305049) (lf 15101305049)) (node (lf 136905775554793) (lf 15570108424) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29140078370853) (lf 1080976068271767619) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369609413) (lf 9298167914032467279916) (lf 15369609413) (lf 15369609413)) (node (lf 16577781959) (lf 127553751547912) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 1108016358136594446) (lf 3293453) (lf 3293453))) (node (node (lf 11068532857727317475340) (lf 7527046288075924013086) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 129756131049668) (lf 8855256909476329340980) (lf 129756131049668) (lf 129756131049668)) (node (lf 132507057627309) (lf 16845684774) (lf 132507057627309) (lf 132507057627309)) (node (lf 3211591) (lf 130853024677926) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 819744752982736926) (lf 2483101701) (lf 2483101701)) (node (lf 105015777091735) (lf 7895981175048344272936) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765696389844770111562) (lf 117660629778496) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 66528440377431) (lf 108856348885000) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 5838659591) (lf 900819985864613942) (lf 5838659591) (lf 5838659591)) (node (lf 1135012671898681516) (lf 9371729710346070769708) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990887) (lf 123159664394326) (lf 1990887) (lf 1990887)) (node (lf 1040507) (lf 1044942872669356044) (lf 1040507) (lf 1040507))) (node (node (lf 8412526037914533249156) (lf 16107044931) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 100067235512366) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 16844980236) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408159) (lf 12349259798) (lf 3408159) (lf 3408159))) (node (node (lf 11745452199) (lf 8855220868584682405918) (lf 11745452199) (lf 11745452199)) (node (lf 1761491) (lf 9150503893848021368884) (lf 1761491) (lf 1761491)) (node (lf 69826438324271) (lf 1044942876092203076) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391835) (lf 1099005864776204392) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764803079) (lf 1144003926154002462) (lf 4764803079) (lf 4764803079)) (node (lf 136901614297257) (lf 8264961092519480180776) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321741) (lf 9372026958916594040896) (lf 6510321741) (lf 6510321741)) (node (lf 113038991888536552793096246) (lf 101166210138120) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1543675913) (lf 13087801408) (lf 1543675913) (lf 1543675913)) (node (lf 17114325175) (lf 105564659515436) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 9298167937122211463254) (lf 7315693605) (lf 7315693605)) (node (lf 2089087) (lf 101166075904014) (lf 2089087) (lf 2089087))) (node (node (lf 8486285992611741450374) (lf 1117010368419266646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259970569) (lf 7896107279136445759534) (lf 57729259970569) (lf 57729259970569)) (node (lf 9150666052578913616040) (lf 972862741596012564) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391789) (lf 1044936279626416164) (lf 3391789) (lf 3391789))) (node (node (lf 1581225) (lf 8264961087021922041886) (lf 1581225) (lf 1581225)) (node (lf 1098999269854576788) (lf 9150666023434607001652) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 62129856946257) (lf 1130534361642156102) (lf 62129856946257) (lf 62129856946257)) (node (lf 3178857) (lf 8560262135479863541828) (lf 3178857) (lf 3178857)))) (node (node (node (lf 111062084173963) (lf 11543085091) (lf 111062084173963) (lf 111062084173963)) (node (lf 1564861) (lf 9371846801737359360040) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 8855401035659521736776) (lf 8523604055) (lf 8523604055)) (node (lf 135805189939383) (lf 13153894408) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1288081174635470862) (lf 1080973869248479299) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 614467) (lf 8265060173910305767468) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 10401988616) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 108857020432398) (lf 3318163) (lf 3318163))) (node (node (lf 15637881001) (lf 6420223629252828135454) (lf 15637881001) (lf 15637881001)) (node (lf 15772262603) (lf 8265105211006091182126) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 891802896575283236) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522875) (lf 101166210482214) (lf 3522875) (lf 3522875))) (node (node (lf 64324987412517) (lf 9298059819944828796958) (lf 64324987412517) (lf 64324987412517)) (node (lf 8191327264458147414166) (lf 8265060179407863906358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880243) (lf 14496522328) (lf 16577880243) (lf 16577880243)) (node (lf 3277173) (lf 1062977062656868432) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 9002857884217955877012) (lf 9150593953745941037086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930391) (lf 109964048269376) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980582645) (lf 16510050422) (lf 16980582645) (lf 16980582645))) (node (node (lf 172037) (lf 12080021539) (lf 172037) (lf 172037)) (node (lf 8389140541) (lf 9298167911833444024360) (lf 8389140541) (lf 8389140541)) (node (lf 827459) (lf 9150548943038434689100) (lf 827459) (lf 827459)) (node (lf 136905775325369) (lf 91262015356940) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88255274378863047984037892) (lf 1144026466477916236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 9372026947921477763116) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 138004682096648) (lf 1908841) (lf 1908841)) (node (lf 3244303) (lf 8707538824106122330132) (lf 3244303) (lf 3244303))) (node (node (lf 15906218155) (lf 8855211861385427648542) (lf 15906218155) (lf 15906218155)) (node (lf 53331750395977) (lf 8855301945472603127860) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 138003206307928) (lf 139104127393965) (lf 139104127393965)) (node (lf 3424585) (lf 13289062470) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630618117) (lf 900827138461597726) (lf 4630618117) (lf 4630618117)) (node (lf 135801968418967) (lf 7379481348182792060968) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056413) (lf 138551351017536) (lf 2056413) (lf 2056413)) (node (lf 69827109511223) (lf 130849265795080) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118208171532435) (lf 12214362166) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592287) (lf 7527082324569524437036) (lf 4362592287) (lf 4362592287)) (node (lf 1925315) (lf 139652339056726) (lf 1925315) (lf 1925315)) (node (lf 2056435) (lf 118753162035212) (lf 2056435) (lf 2056435))) (node (node (lf 30239724199943) (lf 16644595832) (lf 30239724199943) (lf 30239724199943)) (node (lf 40136939708425) (lf 9297978763947629002798) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 138005084798988) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522847) (lf 8560262110191096102934) (lf 3522847) (lf 3522847))) (node (node (lf 16040583343) (lf 6715425577628246376478) (lf 16040583343) (lf 16040583343)) (node (lf 14564352197) (lf 123157382692916) (lf 14564352197) (lf 14564352197)) (node (lf 140203907735783) (lf 1130537660042870852) (lf 140203907735783) (lf 140203907735783)) (node (lf 3375457) (lf 15839199340) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617434119) (lf 918841537642201128) (lf 2617434119) (lf 2617434119)) (node (lf 1116998273120780468) (lf 7896071247040891846696) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 761933) (lf 112163608428616) (lf 761933) (lf 761933)) (node (lf 140204444672231) (lf 1071947978161569800) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 153933104447496) (lf 1135012667535679552) (lf 153933104447496) (lf 153933104447496)) (node (lf 9371810785588483047582) (lf 9150449846254446313516) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906709733) (lf 9372026971011221946454) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544365527102) (lf 11006148622) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 22542605918217) (lf 1144031961552699459) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745161) (lf 112161863598126) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 16845537300) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 8560172045895129923620) (lf 3277107) (lf 3277107))) (node (node (lf 1466419) (lf 7527136360068471586846) (lf 1466419) (lf 1466419)) (node (lf 65426915254295) (lf 7896071254737473241142) (lf 65426915254295) (lf 65426915254295)) (node (lf 1657386792662171728) (lf 118757658394704) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3457387) (lf 1044943972181082182) (lf 3457387) (lf 3457387)))) (node (node (node (lf 5167489029) (lf 963864889196724268) (lf 5167489029) (lf 5167489029)) (node (lf 2056381) (lf 8855355982071061905448) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 8855446071655795523656) (lf 17114603743) (lf 17114603743)) (node (lf 9150697582724241866934) (lf 1071965570347876360) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1843393) (lf 1135017068199903304) (lf 1843393) (lf 1843393)) (node (lf 1663171) (lf 123156845821996) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 91269867290632) (lf 7986864231) (lf 7986864231)) (node (lf 3449251) (lf 1107994367903711246) (lf 3449251) (lf 3449251))) (node (node (lf 11745468587) (lf 7527028273677414498334) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710733) (lf 8855446057362144362542) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792233005) (lf 11007123492) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440961) (lf 8781541983078813581350) (lf 3440961) (lf 3440961))) (node (node (lf 11363716799950764785684) (lf 8265060166213724373022) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076798001593970114710) (lf 117659958689846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306159669) (lf 1130534363923857512) (lf 66528306159669) (lf 66528306159669)) (node (lf 3309943) (lf 15570108496) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1204363) (lf 89620801413150) (lf 1204363) (lf 1204363)) (node (lf 65424633159703) (lf 9298239963929923944478) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885001) (lf 9371846814931498893376) (lf 16711885001) (lf 16711885001)) (node (lf 16712114357) (lf 5368807432) (lf 16712114357) (lf 16712114357))) (node (node (lf 98966046916740) (lf 963869287243235380) (lf 98966046916740) (lf 98966046916740)) (node (lf 499757) (lf 9298275998224501112872) (lf 499757) (lf 499757)) (node (lf 942147) (lf 9150593979034708475980) (lf 942147) (lf 942147)) (node (lf 136904835801273) (lf 972859988789870604) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 99517145063557) (lf 14362001475) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 7084360467899201519662) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500738633) (lf 138005219033096) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490073) (lf 9932767252) (lf 3490073) (lf 3490073))) (node (node (lf 15906349229) (lf 6641611579735509680158) (lf 15906349229) (lf 15906349229)) (node (lf 12396716473473078755400) (lf 109963242962996) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 9298240007368015970476) (lf 138005085356148) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3211601) (lf 1044953873154637912) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 10603749406) (lf 11074183301) (lf 11074183301)) (node (lf 9076653869361651925142) (lf 9297942731852075089960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 9150548936441364922432) (lf 2056415) (lf 2056415)) (node (lf 69826975260759) (lf 972859988789870600) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118209782210711) (lf 1144014371850010678) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341879) (lf 9297969755648862617644) (lf 8523341879) (lf 8523341879)) (node (lf 8929278100447367282850) (lf 139653010145376) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050675347516) (lf 15570108428) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88859811120682653817520134) (lf 17046986878) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333745223) (lf 105564793733166) (lf 57730333745223) (lf 57730333745223)) (node (lf 136905372803273) (lf 12349300750) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309861) (lf 127553416003606) (lf 3309861) (lf 3309861))) (node (node (lf 1433769) (lf 98966650126366) (lf 1433769) (lf 1433769)) (node (lf 16443449493) (lf 139650057355316) (lf 16443449493) (lf 16443449493)) (node (lf 1144046262788374758) (lf 16845930564) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3490145) (lf 16510287990) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355901063) (lf 1008913530189774888) (lf 13355901063) (lf 13355901063)) (node (lf 499763) (lf 9298023796645367906344) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 9371864833728054919240) (lf 16980386013) (lf 16980386013)) (node (lf 136905775440055) (lf 127555697704968) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1302683) (lf 1144021520621748288) (lf 1302683) (lf 1302683)) (node (lf 175926223028284) (lf 109962706092076) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443613413) (lf 9150666047623862812768) (lf 16443613413) (lf 16443613413)) (node (lf 1148555359906676926) (lf 1071947978161569806) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1333088032240467976) (lf 1144046255204073539) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 128107668906183) (lf 9298077843139431333934) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224444023324234301610) (lf 972862741730230294) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424565) (lf 11006509092) (lf 3424565) (lf 3424565))) (node (node (lf 92487031301390908245950482) (lf 9150449838557864919070) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215052822) (lf 109963377180726) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16175194349) (lf 138004547862608) (lf 16175194349) (lf 16175194349)) (node (lf 3162479) (lf 118760544075846) (lf 3162479) (lf 3162479)))) (node (node (node (lf 25840603750407) (lf 1080971124496269356) (lf 25840603750407) (lf 25840603750407)) (node (lf 2056383) (lf 117659019165736) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 9372026963314640552008) (lf 1843297) (lf 1843297)) (node (lf 66528440393833) (lf 130849266335752) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 319523) (lf 1144024264971190339) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 139649520484396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 107762541953032) (lf 6912794663) (lf 6912794663)) (node (lf 3383707) (lf 135247849717774) (lf 3383707) (lf 3383707))) (node (node (lf 15772016811) (lf 9150341752166807830558) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 9298239972726016966702) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 1130512369261789222) (lf 132507057873101) (lf 132507057873101)) (node (lf 3547567) (lf 1071947978161913894) (lf 3547567) (lf 3547567))) (node (node (lf 99517816152213) (lf 9371864810638310735902) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288983) (lf 138550679928886) (lf 6510288983) (lf 6510288983)) (node (lf 66528306044981) (lf 16846225512) (lf 66528306044981) (lf 66528306044981)) (node (lf 3187075) (lf 127557845188696) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548875) (lf 3441021) (lf 129757942218856) (lf 548875)) (node (lf 134702591025301) (lf 138549069316126) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288969) (lf 9298122883533751631926) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028083) (lf 1099009161364930670) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 11678277678) (lf 10134659219) (lf 10134659219)) (node (lf 2056363) (lf 139649252048936) (lf 2056363) (lf 2056363)) (node (lf 1585320401457315920) (lf 123158993305676) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1693419988264583256) (lf 1062977062656868360) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1400995) (lf 13691805772) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 9371909854331165917228) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 16844980232) (lf 16577847527) (lf 16577847527)) (node (lf 3178765) (lf 1071984262045827086) (lf 3178765) (lf 3178765))) (node (node (lf 59926403915789) (lf 6715389548831227346974) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 7527091336166825705524) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 1130533259983028262) (lf 132507057823949) (lf 132507057823949)) (node (lf 3293509) (lf 127554489745446) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1089541) (lf 878296495940796446) (lf 1089541) (lf 1089541)) (node (lf 11437512784544503480342) (lf 7084324435803647606824) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761931) (lf 9150503900445091135552) (lf 761931) (lf 761931)) (node (lf 9298276040563618513076) (lf 91262015356936) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3691241495) (lf 1144013272338382900) (lf 3691241495) (lf 3691241495)) (node (lf 12685058221) (lf 7895990184446622285868) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 9298276018015710412876) (lf 1876163) (lf 1876163)) (node (lf 1121531562716496056) (lf 891803990382395404) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6641602578041397330052) (lf 15033983072) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035937878814244998) (lf 7084369475098456277038) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500509225) (lf 12349300748) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490077) (lf 8707610882799672016918) (lf 3490077) (lf 3490077))) (node (node (lf 61026049777679) (lf 95668115193886) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716473473078755400) (lf 7896125296833490157620) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856929839) (lf 107762542051396) (lf 62129856929839) (lf 62129856929839)) (node (lf 3490135) (lf 14497022040) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1006706695) (lf 1134996726899245086) (lf 1006706695) (lf 1006706695)) (node (lf 101717107974313) (lf 9297969753449839362088) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056395) (lf 9371954901322555981888) (lf 2056395) (lf 2056395)) (node (lf 69826975031351) (lf 1062939679260966920) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870385950048390) (lf 12885426211) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 17114341567) (lf 9297978762848117375020) (lf 17114341567) (lf 17114341567)) (node (lf 7047258149) (lf 139654620758136) (lf 7047258149) (lf 7047258149)) (node (lf 1139548161054572732) (lf 1044917583901540366) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 127005875298439) (lf 1080981565829988419) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120437257) (lf 9298023799943902789678) (lf 44535120437257) (lf 44535120437257)) (node (lf 8855486620552901755048) (lf 738675560972320788) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309863) (lf 8781397866791225835556) (lf 3309863) (lf 3309863))) (node (node (lf 16174653609) (lf 9371756724247253647390) (lf 16174653609) (lf 16174653609)) (node (lf 1098999269854691476) (lf 9150593965840568942644) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1144045712696983726) (lf 1044943975603830854) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3260771) (lf 1044942872669454404) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4899282953) (lf 878307491996762156) (lf 4899282953) (lf 4899282953)) (node (lf 1007679) (lf 8265042157312772997160) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 138551887888456) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323415) (lf 107757508788232) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 156136825651212) (lf 13423370312) (lf 156136825651212) (lf 156136825651212)) (node (lf 1581241) (lf 9371846803936382615596) (lf 1581241) (lf 1581241)) (node (lf 15369543845) (lf 9372081032898448162936) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 891820483057057806) (lf 3219847) (lf 3219847))) (node (node (lf 15637749927) (lf 1144052854756982908) (lf 15637749927) (lf 15637749927)) (node (lf 1044953874296258756) (lf 136351119769646) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68726792478765) (lf 16845553686) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359035) (lf 127554355527716) (lf 3359035) (lf 3359035))) (node (node (lf 16308920467) (lf 7896107270340352737310) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164759) (lf 9371846809433940754486) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913395) (lf 2056272) (lf 7986913395) (lf 7986913395)) (node (lf 3482023) (lf 1044953867785797712) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 135255768875116) (lf 1204357)) (node (lf 9002857885867424759972) (lf 9150548917749667250206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101272279) (lf 9372062982216054931510) (lf 15101272279) (lf 15101272279)) (node (lf 139104664576181) (lf 16846274670) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 864790088998453300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362575925) (lf 9371909852132142661672) (lf 4362575925) (lf 4362575925)) (node (lf 123709958095064) (lf 139651667968076) (lf 123709958095064) (lf 123709958095064)) (node (lf 136905775554745) (lf 1071986461069115400) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 24741763391493) (lf 1080976073842098252) (lf 24741763391493) (lf 24741763391493)) (node (lf 13758931077) (lf 9371954890327439704108) (lf 13758931077) (lf 13758931077)) (node (lf 16577781927) (lf 138004279394312) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 15972810766) (lf 3326221) (lf 3326221))) (node (node (lf 11068532865973856059404) (lf 94568603549726) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 129757137707210) (lf 7527136372163099492404) (lf 129757137707210) (lf 129757137707210)) (node (lf 139104127590605) (lf 138001864130628) (lf 139104127590605) (lf 139104127590605)) (node (lf 3227975) (lf 13154844740) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 864780749256523806) (lf 4630585349) (lf 4630585349)) (node (lf 101717107859607) (lf 8264916056523206393896) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 123158187999296) (lf 1827037) (lf 1827037)) (node (lf 66528440377399) (lf 5368823816) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 5838921751) (lf 918834384642531382) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 6715425585324827770924) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 131955757547606) (lf 1892547) (lf 1892547)) (node (lf 1007723) (lf 13153894412) (lf 1007723) (lf 1007723))) (node (node (lf 8412526040113556504708) (lf 16107724912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 7896026214343152943150) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751456828358694338600) (lf 138004279394316) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440927) (lf 7969885235038023893014) (lf 3440927) (lf 3440927))) (node (node (lf 16040452267) (lf 9150368773764572102686) (lf 16040452267) (lf 16040452267)) (node (lf 1990867) (lf 9298077846437966217268) (lf 1990867) (lf 1990867)) (node (lf 69826438291503) (lf 1130531062973005892) (lf 69826438291503) (lf 69826438291503)) (node (lf 3490139) (lf 1108013064030961768) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1543626759) (lf 878296496611885096) (lf 1543626759) (lf 1543626759)) (node (lf 136902151184565) (lf 7379562412976084877352) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389402717) (lf 9298276011418640646208) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672243) (lf 91264834125832) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5972877333) (lf 963875884313002048) (lf 5972877333) (lf 5972877333)) (node (lf 12819226783) (lf 7896071249239915102252) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 9371954913417183887446) (lf 7852564549) (lf 7852564549)) (node (lf 69826975227999) (lf 891802890870751246) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 8486322021408760414342) (lf 1135024764781297750) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333810761) (lf 9150485876150976970798) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 1044920335634071572) (lf 7449976939) (lf 7449976939)) (node (lf 3457325) (lf 1062950678135930916) (lf 3457325) (lf 3457325))) (node (node (lf 1974441) (lf 8855256897381701435422) (lf 1974441) (lf 1974441)) (node (lf 1761367) (lf 9372080995515052818484) (lf 1761367) (lf 1761367)) (node (lf 62129856913489) (lf 1130537660177088582) (lf 62129856913489) (lf 62129856913489)) (node (lf 3211625) (lf 118760409858116) (lf 3211625) (lf 3211625)))) (node (node (node (lf 3020005387) (lf 11544059948) (lf 3020005387) (lf 3020005387)) (node (lf 1548467) (lf 112161460944936) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 9150548940839411433544) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957968363734) (lf 108857020432392) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 999903581552459926) (lf 1080973874818842696) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 680003) (lf 9150503889449974857772) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 85222083428360) (lf 7986815079) (lf 7986815079)) (node (lf 3326211) (lf 972886377069330446) (lf 3326211) (lf 3326211))) (node (node (lf 1400875) (lf 6641584558137745408030) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 8855401021365870575662) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 972867689868099620) (lf 62129722466349) (lf 62129722466349)) (node (lf 3350935) (lf 1044936279760633894) (lf 3350935) (lf 3350935))) (node (node (lf 64324987297813) (lf 9371846796239801221150) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061571222) (lf 8855355989767643299894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 16846094424) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3309941) (lf 1071984262045827152) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424645268) (lf 9298167906335885885470) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136903762043081) (lf 7896107289032050409536) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028021) (lf 16846340214) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 434197) (lf 12080930868) (lf 434197) (lf 434197)) (node (lf 4094074925) (lf 9371954888128416448552) (lf 4094074925) (lf 4094074925)) (node (lf 843843) (lf 9298122895628379537484) (lf 843843) (lf 843843)) (node (lf 136905641238745) (lf 108856348885004) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88255274414891845003001860) (lf 1144026463994478659) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504451858498) (lf 9298276000423524368428) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 66528037642343) (lf 134150821412872) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375385) (lf 828752501322055700) (lf 3375385) (lf 3375385))) (node (node (lf 130303739125925) (lf 9150359766565317345310) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418185) (lf 9298023803242437673012) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 127555698122856) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3457357) (lf 118759604551760) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483200005) (lf 918821190502735902) (lf 2483200005) (lf 2483200005)) (node (lf 135801968320663) (lf 7527055300772736909352) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 139650862661696) (lf 1810587) (lf 1810587)) (node (lf 66528440279127) (lf 114696) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 118209782145171) (lf 963870386754863158) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523358271) (lf 98967589650476) (lf 8523358271) (lf 8523358271)) (node (lf 1925283) (lf 131956428636256) (lf 1925283) (lf 1925283)) (node (lf 2056427) (lf 127550328799244) (lf 2056427) (lf 2056427))) (node (node (lf 56628540203047) (lf 16912769148) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852103) (lf 9371765740242601426990) (lf 48933703852103) (lf 48933703852103)) (node (lf 136905372803301) (lf 1269772) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178789) (lf 8707836062781040951318) (lf 3178789) (lf 3178789))) (node (node (lf 1071961176664260774) (lf 7084360459103108497438) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443400389) (lf 131953475846196) (lf 16443400389) (lf 16443400389)) (node (lf 140203907735727) (lf 1130538759554515012) (lf 140203907735727) (lf 140203907735727)) (node (lf 3408225) (lf 15973417070) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764917767) (lf 11274616867) (lf 4764917767) (lf 4764917767)) (node (lf 1116998273120780456) (lf 8265006128515753967656) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1024093) (lf 7896125307828606435400) (lf 1024093) (lf 1024093)) (node (lf 140204444672215) (lf 11140382728) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 153937533648916) (lf 1135014321366990912) (lf 153937533648916) (lf 153937533648916)) (node (lf 1581121) (lf 9298023798844391161900) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 9298276023513268551766) (lf 16443580645) (lf 16443580645)) (node (lf 1148555360443678942) (lf 891803990382395406) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 57727112241189) (lf 1080987066810892384) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 7896125293534955274286) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726059) (lf 738675561106538518) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 8560181053094384680996) (lf 3309875) (lf 3309875))) (node (node (lf 3691421747) (lf 105563719991326) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 8265006136212335362102) (lf 65426780905495) (lf 65426780905495)) (node (lf 1657386792662138960) (lf 138003205521488) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3195245) (lf 1062958370958999622) (lf 3195245) (lf 3195245)))) (node (node (node (lf 5167751181) (lf 1008900880973791267) (lf 5167751181) (lf 5167751181)) (node (lf 1564851) (lf 9150503887250951602216) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 9150593976835685220424) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957162926262) (lf 13288128520) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15033958558) (lf 1135017065582231619) (lf 15033958558) (lf 15033958558)) (node (lf 1728707) (lf 131952938975276) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 137999849668616) (lf 7449927751) (lf 7449927751)) (node (lf 3482023) (lf 13288128526) (lf 3482023) (lf 3482023))) (node (node (lf 11611234443) (lf 92369580261406) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 9150593962542034059310) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 16845668388) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3473729) (lf 972868784883367974) (lf 3473729) (lf 3473729))) (node (node (lf 11363716799950764670996) (lf 8855355976573503766558) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1777753) (lf 123157516910646) (lf 1777753) (lf 1777753)) (node (lf 68727329415221) (lf 1130537662458789992) (lf 68727329415221) (lf 68727329415221)) (node (lf 3424633) (lf 15838576720) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597579) (lf 1335363) (lf 1597579) (lf 1597579)) (node (lf 11437260579116744491030) (lf 9372026940224896368670) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 136904298930377) (lf 112163071557696) (lf 136904298930377) (lf 136904298930377)) (node (lf 16980549861) (lf 118753161478152) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 963869282075697204) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 6641611587432091074604) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 9298167931624653324364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933528) (lf 882795691481792524) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 125906229469349) (lf 14362894422) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 7527082325669036064814) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139051561) (lf 1269768) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375389) (lf 118757188632596) (lf 3375389) (lf 3375389))) (node (node (lf 130304812884133) (lf 6715398556030482104350) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513262256791060552) (lf 7896107282434980642868) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9298226494919463764140) (lf 1507483) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3244369) (lf 1062968271664152664) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 13087522846) (lf 13221666949) (lf 13221666949)) (node (lf 9076626847213796245654) (lf 7527082322370501181480) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 9298122889031309770816) (lf 1826971) (lf 1826971)) (node (lf 69826975260727) (lf 1062931982679457800) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782145159) (lf 1144014369366499382) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228243487) (lf 7084369473998944649260) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 136355548954736) (lf 1876069) (lf 1876069)) (node (lf 14020088513050675216444) (lf 15838576652) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88859811120685952352403462) (lf 17046683715) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 7896071250339426730030) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803241) (lf 127553751547918) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326245) (lf 8781713111068560949270) (lf 3326245) (lf 3326245))) (node (node (lf 1581231) (lf 7896017198347805163550) (lf 1581231) (lf 1581231)) (node (lf 16443482309) (lf 8855401024664405458996) (lf 16443482309) (lf 16443482309)) (node (lf 9372026984762366017710) (lf 108862053679174) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3514795) (lf 891820483728162884) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 1135014319756378152) (lf 13356032135) (lf 13356032135)) (node (lf 499755) (lf 9371810772940340330536) (lf 499755) (lf 499755)) (node (lf 1810637) (lf 117661166649416) (lf 1810637) (lf 1810637)) (node (lf 136905775308983) (lf 129754720993288) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1269907) (lf 918844280247222307) (lf 1269907) (lf 1269907)) (node (lf 175926223028284) (lf 7896107278036934131756) (lf 175926223028284) (lf 175926223028284)) (node (lf 15906676933) (lf 9298240000213807661152) (lf 15906676933) (lf 15906676933)) (node (lf 9408965512754617893054) (lf 1107976775717404686) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1333122667058085924) (lf 1135043456478969976) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 128107668906181) (lf 9371864819434403758126) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 1044920335768289302) (lf 1941613) (lf 1941613)) (node (lf 3473717) (lf 8707836070477622345764) (lf 3473717) (lf 3473717))) (node (node (lf 12282405043) (lf 9298023791147809767454) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 7896107283534492270646) (lf 135804250415303) (lf 135804250415303)) (node (lf 16175194345) (lf 138004682096720) (lf 16175194345) (lf 16175194345)) (node (lf 3285391) (lf 8707908146763358076998) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1215988393071165446) (lf 1135014320024813612) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1466539) (lf 123156577386536) (lf 1466539) (lf 1466539)) (node (lf 53332690018385) (lf 9298276015816687157320) (lf 53332690018385) (lf 53332690018385)) (node (lf 66528440393817) (lf 655368) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 352291) (lf 1144024269602144328) (lf 352291) (lf 352291)) (node (lf 11953940559313576148996) (lf 8265105209906579554348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 138001863180296) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 655374) (lf 3178761) (lf 3178761))) (node (node (lf 8633859947400709554314) (lf 9297915704756752678942) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947140) (lf 9372026949020989390894) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639757) (lf 137999850012710) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178821) (lf 11140726822) (lf 3178821) (lf 3178821))) (node (node (lf 103916265447589) (lf 117658348077086) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882121) (lf 139650191573046) (lf 66526426882121) (lf 66526426882121)) (node (lf 13724936103172250681444) (lf 1130534364192292972) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3219847) (lf 8781713147352444665944) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p26784 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43de28690f6a29f059482f514da0820b6217fc2e905fd452e07e813ca29305941178256a21303f489981a72211451e261868321d9417e082822f20bd445e2879116a28b155422547038fa21ecc3818068a0d7017c83547d38e0a1f4c296435d80ba0d728a1c2f300ba0fa4194514188be0f1a84bc469212d44fe2ef85468faf1ffc3eb513d899e180a388c7fd0e211d9e408876704d544ee2558544a2730a9c10a51378bd219ba894d129226544d62e084b30ce944ce27b8318a26312cc2e0512f820a417a1e6c74501010f261e48431079944b63768602a257197c1f8512981021c543c7512789461702892c5010a891e1e220843b07d519363c887870c99448e1198256a24308040fd828aa1f3153c2bb435d8a060bcc1ae90f8a23f12bc25880248e8f1d1c3c8511d8c9e12f23fac35b0a8d1f163ff87c5093d1e1e3d987f4829f04140a746ed8dda1e1a3f8c7fd0fe1446e281835b09b2152288cc5530b35445e118814ea22b154c2e051138bb613fc2e051118e421cb2887c17d0515443601783f2a21703f427e813ca2131e443a3813aa20f0bac27c83d106351d1e3d98746a20b10ec1c451038966171a880c52f21ff42fc3e643f385d2133c17f43f187e210e41f9507580be41d287ec3ad07dd138e2f484e30979015610e8054a1f713e41eb831a84831ecc381423f847e09dc120405581fa01523a2c7450e2b1fcc38a50f987c20ca2191c00f0016030202ac4f300aa04f210bc2f30645047608e809b0427085c1378212a0bf017c82f50f787be0c8a55ec295051e0a4455e40c9886a10bc16686da818b032400b80c4a1eb19641df45a1856a11ac8584087810e02722cec5a109461672879c27504da1b72878c45b072543be404874f8fce1d3a876c4f10a5d43ae0b881aa825f139c09750e9859208e2873c08701851f4e3b787d28cef137c3f0411581f600cc0c381148ce719cc25686768edb09ac3be876c8ecb1fe43b250e58ce219bc11b83eca1c70ebc2f750e1813a0f1a86fc1fb0139437608381770049433602690cca1b7006425e4fb989fa0c6617583189f4b3ee43418fa4a1b30bac02c831a8fdb1f7c3f650d783be0a2a7cec67f1f394356082850b0979434e03487398e721ffc38050d18e821f32867d0bf0f35433617583190f1701a43c587fd0dfd432e1a983391a0517ae25e86b50bd6112a864c0fb0066131c08c50c789fe1512401c0fb20b20462379c8030de643163db8482a187149c52c47f785660b7237ac6f50fed0bf617482fca1830bac18b47378e6e42fe3fe878aa17b10dc224838aa17703ec08a46bd8d561af285cc2e9098a0d1417e473b8e161cea85bc4c5069214ba85ac6230d8d42ce23d82d30db942c68508482a15f117c181838aa15b1acc23b866b0db542ae15d80a701d542a61599084a14f187c30684bca14b0a7c2ba86c0a1471214850c2df213f1ef43df8778a13b1ac423086150d954096229856b2049426e35982c70db91e963d2872e8d93118c36446e78d621b1c36485e909ba12f2372c0090dce1b92195c05d06554266359864f0db610e42f75097890a1b5484ad01b0f691c6e3fc871a86570bcc1f4850d0655424e16886dea123131c08a43bf859a1b621dbc3b7077e112a847c1050a0a059c0a6508d89ae1512845c45f071d422630e86a4a10f077c11d5085852a0b7a36fc6b30dbd420e1788103008200923f7c3ad08951f763fe87dc8ddb1bb43f750818e7e1f3a83fc4e700820c4283dc7b30f0d1cfe3ff87388de3140c19341b18de21cfa036c0e100d906b60d881ad05151ea63ef87a8864b0bcc192432785e60c9a83ac2f320f51cae83a872aa0fb13842cd41518d660544285850f0dbd41ee2888326a0f3143c0a75077810e030283ac8110f6941ce2598626a0e3117c1e2506f85e60caa836d05b090941ae1798511065541a6082851102a1419e1d683ca8e171fcc38547d98fe61f62832c45b0715418e22e82a920c31ac436447818ffe1e0282fc511029d1e8e40887a2a0bb1c843db474d900a1d3282dd0230f6d1e9e3df87a68f4b1bd43d250598f0e1ecc39e505788c60e4236cc6b30db141562fd829b0d7d1f862a985988bab1f842ea50538a02150a2a6c4a10ce1152e2a584a10a99414625684b30b79413e25084a30b79203e171880a8fcb141c33847e1901e20443f046f78dee1f92819c29d2065413680d8800a0870a64821504b848609fc0db5049820e042414550478d620aac2ca86caa08b148c2eb50298d5640a2821c6ab08ae17ec35f502b856240aa820c7730e432014390503fa05a0b6a81ec29505222b9281dc7730eb720143ad503985ea0bdc22547e38fc6176281bc0910be20f1a81ac2f30a120174193503388ae15b4360503183be05d60ba82a7051540be22b80e4a05b408c3b946fd8dfa1e8c1ed502b83ae088a814c4570d7d1f0e39b87418ffa1d022e2c72705c1170e2e184ab0b891dee3b882da8df71bec3bd46e38dc61f0c24f47538fce1d4a3a8c8110ea1409e1d683c6a04b175436087e38fc6408e4028802a0431dc480fc8110e55407640c87338f7e1cca80dc811101d406616f8727901e20443b846f988d62812171c6f90e4d0b86171825b05c1405e228829301c9405623582b501d540461b683888913404465f44878912108c243501385620b82808c3991915) (q (ReplayFast.packedGroup 6 0x48ee1b583630a0641ba8e6c2bd239948e682e848484bf03b40c8c72b090506360c8825f031948de7e38e7b066a3f527b1c347068a3a327a2cfcb1cda0d4c7e84e479c8e3d8c0ac8f44a46b0b44919c657246311dc36d522f8b120e22915c5b7245548b637d842ca4570b4436e46bd8bf60a7c2b686bd100e20243ae874f03e548a616d92278e4e1b4a912c50f0295488e227877ca4430a94830521f8a46402a90ec171026606a290dc5ab24330b0c23886d4a42f1384095520d88ae15b490686c0a3c302448f0521588a61b02909c4e10251484632c86da83e704340c5826903e5483e2d586d0a41b05c440088090ea21d3c37b81a90316055c2e951cd88d24732905c171031d1ec622987b0a413185c36350e9828643a2903c6eb0f55481615b91e588da4792901c2b70da51e9e3d383daa3bf0aac8ef52018b561b528ffc1df042147be30a91eea3fb10ec1c751fba07e1afa8fcc471239d47de16d91f5a05a1b028f9c3c723e311041c751ef855647b622e86c68edf1dbc1bf51eb8eca1cba8efc45d23bd47a6285814aa3cf406c36a47fb8df61fea8f2c6330da5478e08d820ea3c317c41084221826608822eac5ab0ba9477e2c59060a0ef017483b45d58baa1b52828c50720a143be2b687ad21de062a8eed01d01d9476e2868216a3b3025c07251d7875a0f0a1c0c42b0701475637a8814a3a7191c36951d1815e088a8e7c2bd239b18d436951cba09e472627f8546a38f14140a547a78f4e20628e2c6290da51dbe3b7880aa3871394094437186e2112a8e0c3c3062300fc18851bf813e18a411e51bd89b604a28ddcaf700ee32228dcc527197d46de02e83248feb13643fa413b89fa04ea8dac4750db546ce85f8fb8a26312b489851b180560d2c17f51af80b608bc0a7420b807a1394105812ca35b1dcc16e51ab848246928d4c029008e01a28d3c169040a04b28d2c02900d1468e01484ed0b9e1f4e3e98068a2a713b42e79152a343080c096519f80ba1bc28cec4d305f9466e27b8029219946661b6855ca32f140c2a3519583be08f28c9c7890e0a01a28c8c4f72199463e288814ca31b064c145518b8dc21c1c03c5153a2a60c628c4c42f07dd461e26d812aa30b134c85d905905fd460e273812c8727139c095438d871a10cc1c95181859608f28bfc607097945f607480f69eab00d41bc8f54a2f7120c3ab87b69eab0e843ce879b0f0242fc7aa517983be08328bbc3c1041d45d60f290e2a2e7433c18c517188120ff4668516f88fa03da8b6c377217145ae81983a0a2d33ee4867839ea2cf177c863516589ae14043468544a28f0b3414551378d36095a828d0510cf1442622e86c2a1f71c8480b50e5840e0f0a86fc76b0e3d42d686783a0a14b026404747fd806a1ff2004c00901011c56280868d226d002638a8008a123117c82ac3c5209711041c550338f3e1e0a812c47b01dd01b61b7806c9f3b0b248254f5585fa124418c4f538d2e0f2a3f9c7f31eae0d147a94805900a131401c87cf0f020bfa408c4f106312016262852c8653142419447ffa19e0e923a3c74722151ff61bc90b88ff31aa42f486a68fe70ce41978f548623137c18847e7a0461eb21e6c1b30a16053209fc06b034e0f3409f47df8a220ca23eac50f21c91f2e35590248f9313dc8844151820a05423e3c33d228d138e17884e28f7f0bac87d40898112437a3dec67d1f391ece07d90908f631aac85247af8d6242d208cc0fb0231044e07d8112822f03ec08b42fb85d20bea180c2e9060104fe07e813e827303f409c431b85d60c6a09dc0fd02751b4635686d08da71ab436947ad8d5640ca3bec6ab20a91afe35586be863b0bac18e46c18d561b0236ac6ad0da91cd63be87348e531df439447698f7e1da23ccc7bf0f791dbe3df87988e3b1efc38e46ef8ede1bba387c76f0e1d1c163b7870487571ecc1d546eb8f661baa3c8c7b30f211c363d9870c8aa31f9c2a847978fce1e5a3a5c7e70e951e563fc87948ebb1fe43ae4757900a1d5a3aac8050ea91dae408876a8ec720443b146e98fbe1ba23cfc7f30f3d1c263ff87088dc31ff437045518faa154224fc7cb093d1eae3e4849e8f431f1c24f442d8f6210b23b5c7ab08591da63d7842c8eaf1eb421643ab8f420eaa135c76b04d51d563b4826a83bb1d5c0ee46e98eaa0772004c6e900111b8637080088dd71bac00446ef8dde00228b1c4b30b3145862848216a267014c899510b80b2442a097c103025d438e35a90e2822b133408a4fb980b23ee2879c47521e51b2635886c8811f037c04745ef8d6a17ba0bfc10702fd1b5e35986d68db71acc36d46dd8d661b720a6c1050299052e082814a86e30bd41b8412d820604b2094c103025104ae081812a829304140a4455d8d6e1572363c6b10d8d1b1635886c48d871ac4361432985e60ca20f4c10903d1049e081812681df037407746cb8d621b2a814c2a120510c461788310846f016c11b51438a1a450a856c2cd215942ce35990b2a0d3017c834507f85e241fa823c463208d457e02980591d95457601284af02990c5e27882eb22020c5a83cc3ad07d504f627980fd20f204f28adc5cb0a5145662848326a2af154c2cb5031859240c23a4c76f0e9145561b7838ea1a308a41455079a1a214ba11bc105046e41e28a9d0ff0a59454608282310a1e052a88bc105222d) (ReplayFast.packedGroup 6 0x178426a83ec87a713540cd83a50bc20f4c1f6c4ab217a166a1e9c4d5033604a41d285e10a8a185c85e859c80870c8c2f084d502a61404892854500921a3490b803d0195009e2f0843f04f6009c2a984ff24c5009e1918d1f09aa010c0a98cf51bd6382490b819b074a366c01381291b66496c0f5834b1c0e499c2f3867f1a7d0c8e26a81530bc2347c1918237224a010c1e94323887e1414021844501ba0fb4179805f20de49f41f783231b3d0fb602180df087e111406e83eb07da016c06143ed8086347c21f843701ba0f4c173848f01ed0f4e6ac80d11b250e9602092168197054c1398281009208440cd91bc8183380c021815301be03741d283d30216138490b819b007a496c0058027025207ac06583ed19fa34346848cef1a2e13141a482ff0d061e143f680cf227a33c42f380c11a350fb61f6878f01a6353a3c7c15901a635221f6cde902b23602065ce0307a613840a9819b025207ac1d2925b0086485c020803d0016032c88b83ed0f1e357c6ad8d451aba35946b18681098a46c42f3912c8f1f03440668d4c87db342467780cf19e10f4e1d2804302a610fc2228cf301961e3c6788d0d1a120f4c88b83cd1a360fbc68983d505ce34dc68285cf195d0f4e1d28cf30f1e34340a980431a12032c678843f088a017c680926f07da0f4c1b48c5e99d317746c1478f82a6010c1d28cf3019635e43c780d11bd1032e06f843f088a037402d8237045e417c1f580ca8f1f010c0ad8d6f19e60e94674926105e235bc08280df01c200fc012805b0f1d33a60ad8d6f19e6034c6a38d6f01ba4394191878f81a2355a1d2c3a51ad233e21d2c04302a6485c01e8cf91a96034c6c940438086367a024cd7119f1010e0a98ce902a6010c00592170092135434e85450a0a050c68f4049809207240a980430016485c06e8cf300be360c07b8d1f08fa37cc69d8d6d1b120cec899878f0f3e35cc1d2404982a6010c005921700920dcc6928cf300be360c6768df31a7635b46ba8d899eba056c6ec4d75867644cc3c7879f074235ce2e78dfa99db34146768d0d1a26340493791330b9e42d2692c04902a6112421b869d0a960d7c1c54cf59b1205546b941439aea05546c5404982a6010c00592170b3a050c67984d50091050e139843705ce074c3638143226d010e0a980df04e610dc0708cf50086066c841925b217a33a4363859c99d3074469b40498bc21a7489d9286808733d40a98273086e01242f0869d0a9615141af84ab1baa42f402185968093054c67983cd009205340a48dd519e608bc0a98e1101ba0b9c07b8d3703a60604674825903d64a141968365007e347c6f98d791a7635b489980cd0f1a34946a78d470e7e4322674c41f250901260a98cf319ea09cc21b81bf0376070c02484ab028a16649388256809333cc0a991af038606ec0d183cd020a037c070928305e2453c012803f250a0cb41838ce91be635e46b68d3b009244a403580cd1a4933a66828ce91a1a344c2e791baa50b347c6f98d6d1bf6056c1a08f5d0b9e318a941c1c3037633d42248437250a4a0c1c5859aa50b070c0dd8273086e42f42ce80438d8e0ef40214cf582a6128425184df09aa138485e8cf3029a070c0dd928499e733d46798d0c9a7f1bb489e4d3b9a7e056c69d4d838a1606cc88a4d799abe056c6ab4d6d9b8e056c6b64d719af205546b54d699b2e056c6b54cf599ea360c0aa8d7099eb05640ad8d6899e733d40ab8cf29b5b36b46ec52898bc214149354dad9b5a371a892c69322494a1e2f084d50b35465e2f084d5232d4a1613984370b3a166c26e86c6a507037c07084b5096e0092940c5070b81485e0cd9216a34f13948d3527f8f8642ea93ec0df01c2041402f8024a1a7434c85d527b82aa01a293cc05b045e0522096d1a7025a080c1e3527788e203b2819d03305f949ce26081590a59463e0ab8f5c9c2b115c15086c09c1b408416e4d378396070c69b8e0d1a81384602f918e9c1b37942ee827b087e1b7493b85e1089210dc68f8dfb1c1a011c0d38d8b22a238548d18d7509c2496c094812b1c22002c020867d02920e2c93982491915468e1a984c702b6468a93bc55f01ba2a944d38b3d16d60a7403b82c305b22d543b9858920462da422b86c0a4eb1d3c3bb514f887e111402f8511229e41bc1938359222e0fba6f9cd7302b637ca939cde506f236e2938c69b0d8d47e623891f9203a42aa8cdc33b233549be68083391a0949b62849114a4d713542a352698cae0faa6d1c339068a368a889c553222536b61978dac8e731ce408952679b66366c1f9925b1c0d499630385eea0e741cc2cc473b8e7601e2931c6db0b79021e01f8086818308cc060526181a6351a92fc04d06350d9e17882f306cd439606f8437088a439404e511f89de1a042974dd581be038488f480390060bf26e1cdd51b7e0d446e14dd586760cfc6ea5193a3260bf267eccfd008233ca191c22f0645097e235825ea4bb0ad416e47af88c20aa43d7525b840a04a292cc07701cd15f62be85870979495e26f84dd0785495622791f6a4a711e432f80bd07dd494635b924f8ab2112a926c45123b1492e30e83c8a49302d405d8024a48f11a435684510ead0fd61d683f4a48b0eb420883c4a4870bc417a8388a48316142bd84bc8c1f183c31084bca47f11a48e69095090548f623384691881))) (q (q (ReplayFast.packedGroup 6 0x186630c84bc8c0b18146008c0c8c0b1814670863b199d181631a8647199518069568770892718142498600a5ef0a440c54e098b72382297ac0b9070d4ace15492b30d954bce108803d041d4bc623882c301d54bbe15486230d8949de1619276a0e30c3c04d9070a5db117c1c8844107954bae16e902120d14ba621c80eea5cf15d464d52e582f601b2971c0af014e282a970c4b3095619d296fc411075a4b761819070a1d302e487452db89ba166296cd0190da94b5e37b85d2a5ab11dc36f421fa3d6087a8eed219058611c48ee52b7841a4adc09552d389c21662887c6b7221d4b461d68411259f117c18183c2a59b13542a292cb89561662964c0b901660092963c45f2555432635a90c8a58b0aa490447ef88be1fba961c4630d9215fc94b52c1813e0e1a95fc5f30dc5474631d91d0a57b0a4416f52bb8e5e4ae638d80d6a4c30b2c93051bf88e20b0c80f901b237d48461669210a56f0834272821084770b2c11d4dbf83be36fa95ac20f051605be085816f03154ace10784e122494ac6397871b01a94abe40c87331a2d4ab680d86d2831f46140c7520789c21f828d8c2c10ea246c209bc2b705bd04d609b8135240d4aae2099026a55311e4077423d8cb208f2953c53d0d514a968169028a547117c1c452a188f202f4077529f813e04c4945529d85c620620c4d18503114a6e221843507890636392874f03194a6623d9038a51313fc944528582164a1294bc6b11a1242cc23d850723f9483e15c920ea52b12bc25a85bc8b7f142c2df52938a0a1512872d0e50e5d4a46150902e8c170ecc328860b03c54a3e11b8fa2a03b0b0c238901d24313006604863318014a361998e6ea517077c11c50ef854243ba8e9c2a108ae474a863d0c70a8a4a2628086dea4b7496c72b52878a8a431c28086d8a50b024410652018b464802941c46f0586351c058901ca4fb0b048f241fd83fa0a2a939c1df0cb208ea938c765044949be8f492250db149b60488214a4cf19646845263859e05d2930c65f017a08f2834c47121550fc6229837b0d81052691290690292016c1f8525b9c96055c74650efa05e40a404890eea3e7117c8f9415188f60b4c0a85259852a1afa92ac66b0dbd49168a680e2a41f18d490752158cb20324363411f8c36047c1094cf3a16616cc67952018c521b7a8fed0390dcd478e13c81a0a3c3162436451d98a821aa280ed01d01d546fe36991bf01d5474e360880f19f946f621791fca3771adc0bc828a82470a9c091861b041d46c610d81a8a35f15b40b8818aa33b4534817518f83aa1d9a8c6c457054203944079028a30b1d3c3925181860649120a6c05b0299409622f9024a2b70ad48a9ce0d1a2d453e181838ca27b084c1c983c8a2770acc15a89aaa24f1284893415182a2016c0775137815e035a896c27f04e2083a894cc01015227320f1c1e30bdd44961078211007a04aa43dc2b105bd21e643c887b0979256638e877892af255c4ac84bca23b15b4576511783c6182c84c510d8c361a8287bc45f0606368e6d183c2a1df17c410a50e58e3603626fdc6691bf52cc61598b30a1b741041704b3185622cc2864c1e30515425e25284a10ce941b6145904902f212f27bdd18f1ef5417e15381f92319007600e80c68f871f0c08b505984d206a2812c30307113e96684928121653e8e23d82d30dbd3d5630187ed0f4138262dd84bc9c0f07e40d04dfb8cc612f26f9c3af078537ae0bc91989b3710746cd4de9856240fa6ecc2b501d937562dc91989b7f0b2c1454db3859e06da6d6c0b11b4f11bc0754da388820e226cfc56b2429366e18183c89b2709fc0d0465d8ca6197425e4d8b83be46022eac2c10ba9362615090ee9b070cbc7aa4d818d5a425a3e4c3390f9135e627992729aeb0a5492a4d7380a644a26b8c33922a535be160920099e313b46784ced898633b20f7c4d103dd0fb61f68dac9adb0a648ec4d69854e478a357c03b23090eae17783aa83bb04040ee45518d5e1542374c1010dd1359614e8d4c8da711c43694d47857a351a680c2a91a0133f61508cfc9ac700ec8ce4d5f82ce4a2209dc05902751fd628187f49abb0d2c8864d5b85e643da3dfc0570f7d35667d2867d0d023e8a1c9c04107251f7e02f87de825f01040974d578586407c80d84710da603ac314809f07dd353e22683990909353622a92589a97114414c84090906417492646d385861b4a6a4c2a108ae1c8481180e523c240a26a3c46d23a5351623682b70c66489c1704d3f88ea0b3436d4d3b88d2120a69bc61d078d34962338d1b88a2120a2dbc5b72165086e80d86d104361d9a68bc46f015203aa689c4831a1b42543694d0988f60b4c36d4d058f4e1b4a680c6170d8933f622b80e699f316543644cf58caa4472679c2d308f642cc36d85b522390e1e1699024844f0e141c3844a844b089c131822499e313048ad45498a021a442a44c6b881610242018c6a99df17749364ced89de19f429741ef83de045a3e4c05922a51e3e181836a887f1854363414389a6050a1f6cda31b7e0ccc6d341438076050a1e9c0590f910c8e00d90da82870bf482c90ba825310fc13d86dc819742043d940c1a0da1b02021c2490189009e70180c11a3e0c8c0a1827b0086009c2d183230bc213540a98285242e066c01e83a502520f4c06583ed0a8a093c0db81d287db) (ReplayFast.packedGroup 6 0x19c73c4a2b945a28ac26c84d50a6e14e4349868d0d2207249d68da323ae03d488e51d7879202446868fa723ae3e3c9d792a3a5460d0c97353af889e12143db87212521475e2348467080e441663e865718d93436220843307852c2622c83c3151710e42474a319cbe3d3c0aa8f70945713543498fb50d2228c4346853909aa13645458a2a95c311a46864a8b8ada07248828a8b15c20ff49d78ade95b7117c1e14a8b880e10049d78afe946328ac29b8539145a03d42b6856b146207242038ada946307245844a2d89aa1a4c7da4a2b8d261a447d34a298a76136426a85370a721a4c34893b114564414348868d0d2614e429b84d509b214ec9d88a2b14623e9c7da856d1516072451483f908be475c5164a8b839228ba518c6910d1a1a4c29c853709aa136429d93b1145629a45488fa707f24ebc5454a2b81ea4ed45348a91080e4ed451590010aea072451853b5945615ac7da4a2b94c229cc2038a75200215b40e48a2aa76711648eb53b18a761a3426a93b09b47117c6d153b1a75a2a12882c45b220a123a9d7c45f23ad4eb615286c4a757029c15d8190a04f116420790269c0f0a9c13f8e06a6031edc81193011c29451692b85970d6e4512888d291222203aa9d4cd6d2222345a9d3c295214234ea8fac2950ada47d495e53738c2e4dca9d2c58925414c369508d090afe4c329d1c409090d4e862c486c2a73b4e7416e539f854a47829ced3450ef14e6e16886d8a733140c10b51998afe46629cbc58f0c3e1b2a9cac28f05b90fee23383fb09054ade1608d12a4e709249394dd585264ada309c2ab0c2507be0be8dd4806f00dc0f7524d8532493210dc2bd043507ce14b81f28183113c060538585264e120f3c0df03cd4e4e1588d74a3cf11a48f38482a723297c524928312e12cde15b82b305622cda734ce69068a3a029c7c40907fa2c0a9c6c20f078208329c5c29d01cd4ade14e92b6a71342a44d953878a1a19e28aec10522b92afe6b28abea70b4534073538388d211ac2338a12a703203c3d8537f856a345a9bec05b21cd1cae3958484a6f7144425e5379880e2b9a640c409080e32027bcc15b02aa3de29bbc44108660f1a9bac29d01c94dce15486caa6934d2440c4d0d9a1a12129b8c4691a760adc8f3d1e70f694dbe2349202a6db11a415b90a2a6d7121c9b4d09f05c14d9e20e8368860b0d94178830509794d9615b8d80a56f0a8456b41e1801e078404c92b6a14b0ec48524fc5869a3f126dfc0dd1b7d4d8e2c592eea6c30a4c073535f852a04da9aec4d709b6083a9adc2b721614d66154860f0d95344e2348d12a6af0afc0c853559b5a233a852c1e1214928ce15f8a32a6a710241fe840718dd4d461538210a0db0a9c836534f984e359456a51478e4235927b7cfd31fce0d0473c4f4d86fa2b6a395c72b01d50646235819101d53d0e35981df228d39367a68f4302ae056c7264f439c8205647a14f4d9e9a3dbc0aa8e5ca69b0ac499f534b889e11346144b39968a28cc2938b38a6931e642425347a05a0b828fdc29523f54d163cc8486a687102434453418aea35d200ec3fd081230f200ac015003918663048618a67f359482092bca6130adc80c91e483d30b4c0f452a188c24a820c6c0770ade06346b2475d80ee15bc3ae5059857e345a045c0dd011603ba398d2d7102d087e83487310ea616ac0999059043d48362d5829d2419484e1c992130719461621b9309004d40be8d79185205d087e16180a7043d4cf620180a92576345a826cd6f209a367a971c5f10d8d087e10f9068a253148c7d84ee3a5c644a2313c4d50fc108d627286268117022c145411f84a2047a045c23501153b3673f85d11d2138a67668ee302b638a299dc1090042006406182428c27164430986c4a587470c90986c283d3037435990492585022e04585ed03d102c615d80b0a673043454b4221826641641105337a032351a99ad02d0fed47568ea8688a667115c993533182ae39ea997c47921f94ac615e8471014e4ac4075532d854a10fa995c28f03e94ca614a86c0a5cf0ddc62c45eb8a1a17aa957c2c3255e47920f6c74d0eaa07b40c5511d9612327c586856f19bd2c26584856b22392c269738b0899f30aac67c5327a1b635b2992c4e10b2d4c8e2c085911bf54a5e16986b301ba412494b9060a627195c98953218cb21b7a94bc581252d44de201913684d7025c14c822303e210a413542238532025c1118d6ca63f0adc98b52eb85864baa96cc2b725b1079e35a81e705154c7625884b70b794c6e2a0841d0f1d4c661478136a57340bc814809125714c5e8a68d6c887f118421f5315997a2d8c2d58cb6a627104c87e502b8c7640aa988c2b1056e3032987c0a901ad4c2e80d930b24314c3667a925588c64952985c5a3036d4c262af9220a60f0a9436352558b1e45fe30986c28d930b3492a45fd88c61b24363857f0b1e45fa2fac5f50bfa127a97fc50309794a8630a86c29a9b0b2c950475da41646146a6426b8eba09aa95cc5f125551c8e95c87228ec34bfc97d471d8e3a1d82839c4dd20e54c160f2860921c54c0e2e686c0a603157c1c652dda5ba110485752ff8e52203482152fd8be21a8a97dc4571ad94be62ef90b29b5b0aec6d652ad8caa151a8f5c72101c9460e020918284471c8c3ae81f0816302c4237822323d603aa600c1a50ecd)) (q (ReplayFast.packedGroup 6 0x126e63485ab18c50a26196849b20fe29a4196849b20fe0a246818da5068e37022bbc447086a0e2a24dc28914d6126c14483bb0bd6340c6e083511b89126e24d832d02d216342bb854a8bd717ac68383371a1517ae19d833f1bad15de0b48447086a15dc1c9838a8b1b126c1448169086a110c2c691831ea628a22c6c275086a0a0c221861d078e1a741084577888e10d42c6838e8937126c1448d0f1b920cec6ed449b8512432c68383411b810a2624d8a9b17c60cb41448daf0a5741fc28ec169088e10d41d2838e8a37180c3f487eb0dc61c2c003807885132a6c196835306aa146c144851d02b214ac83a8d7a8a57040c2738cdf1afd0a2633d851f051219f43c98c5d1bc10a2621e82f3020610d435b84470512139c2f58de28a3f19ec35a86b31b56147c63e8db68a3f19ec33e8d8f18ba36d228ecda90f0a14246ef878509d605a428f852b0a39147e83f837302d20e4c0c087cf0fae147c2a785cb0aed147e0b4851d874a377228dca9b1b5205a48c1869b040a0ee46ca449b95362f8c19681691a1e33fc1c9918320fe126c28f84c10986146c28e8d111a32163430e8a9889372a6c67f87850a12345421e82f3020610d435b84470512139c2f58d1d065a41fc1b98169230607ac1c9818117c6343c6ce849b093a341c1a785cf1a160ee468c867d0c061fac3ec85771ac536760818a9b19fe139c66f8cf70f0a142468a843d05e610d435b8447051217ac68e8be31a1e341c07e878509d605a48c181eb069e342c1dc8d190cfa179c30187e90dc6153c6b1c3a51a212a6e54d8345069a341a54dcbe31536343a5f1c10309b62f8a54dc3471bb5143635a86b30a1a2a6a6aec02f22d9337e35b86b505e64dea0b4c1691b41328e35a86b30d2a31f262ec6b50d62317263ec50d07be19ba34dc4c31bc108d635a86b1040a1a6c11a4c5d840a08d260cc38f20fd1d1e35a86b30cde19c41e7821909250206025808089271d1c2494be38d6e1ad417992fe97470bcc2f547938cfa1e4c1dc8d9c97430df417e4a9b87be19e2295c4c10b9614aa535cdd314d336f419a8d20945328a46858dc5066a36aa514ca2919fe0cfc6d24a2986620d2c68147938d0236523c2c6b70d6a040c17884e709790e9e1bb84cb20660e9a060c3990ad60302387c4c5066643b2382c4f30a5d0c7602b83d706390006197837709960c6400082fc8ddb17342a781870aed1a4e22f868da0960f2a2ffd09f10f517de15b844f274d14ee2d58d8089330ad423590a2881b0aa422e920882eb0a9c0ba91bb0b810fce206849907e63f7224cc33f06a23f62206ce851cfe0cdc73b435b86b63f647e183431fb90fce19d8fea86b70d6c7e7832f1fd50d6e189833707e5059e0b386930d223e9c1968e63067e3e548a1849882cf1a4c73186910d263e9c0b38498810301ac0d3808082cf103434981671f2a0d6c8a141678d26059c29d8f7282cf059c11b453b881a1a4c29d91b30dfd14ee29d87931f7114ee3878ee51f3614ec7554579805a49ea29dc029235201ac0a981551ea20e4c1d281811f6a0dec03c440d8d261a447d38e63081a12660688f2c881b1a4c7c786911f4e1a347dd8e631aba1e24382877f217e103424c832b06c512668a18f95093208dc7dc8f7289330134017815300d1124e27e90d8881b1a4c20643f39f960cc47ec411199460fcc29d84d50a7204449508a6a82231a4c26d8f510d1a1a4c26d84d907e6124c088810d07e6136426a84bf0d261a3433d8fbb1f1e3ed417f87830f0a1f643f685ff093215e41be8eaa892712fc33d8fbb1f1e3d4401d84930dda0bfa1f9c69309b6135426c83f30bee3e3c7da8f510ad615b40a145f78bee0fcc34984db09aa136429d8f8f1f6a3d442b58d630efe42fc51488031ee528a689792251dca3e540d991331f6d200e0aa8e628bef0fcc348868d0d2614e426a84d90cb217dc7da856b1b4631722fbc6290d1a1a4c25f853909b6135426c83f31452200c60a865f0cb229a414a82b7153623a447582db1f1e3eec7da8f510ee217dc2b585612036358c368877f0b521b8a54dc5391452305431486ba94d32e8c35d8b9e900707ac25f8f8f1f6a3d442b5856d0076200a516c295233928ae8a690168f5347d456f46bb856e11b4913935e87e7328c29c853714520fcc60c440d8d222a6a1f9c69109b20fcc346869309b6135429c8537254228ac7d38f8f052a084c0488a2d081a21ec8209290881b10345f1865f18d9103620686bb0cb210045f146bb880231f2206c62921290fce34884d90a6e14e41f98ba10d262a6a1f9c6910d1a1a4c29c84db0a6e135426c853b14524a845158ca314d230647dd8d0d1f4e0a6c3148f8f1f6a1aec9518f5102220fcc3c287a9081a337c5f1865918fa425615b846d24511036314867b220a10347cbc4692692480a66fc2b105364c5a651c6910d26136454dcfa71f1e28b61a58e62945714ec26c85370a721a4c346869118f62a6c0338e5b080e100466f93b319a528a626c84d50a6e14e4349868d0d2228a45158a2c981711641e14b5188d6121484a86d2945b4eb40e48a2d18f62b940df8b51071a0a743ae8c5a945b4eb45168c0b01ea0e347cb839b072e327a605d3ad01ea03c403384070802333450b865f0cae0f246058ce301224ac2516d3ad01ea337c20393ad01ea337c6d18ca3072a) (ReplayFast.packedGroup 6 0xbcc1788351067e3efa261c5070bba4452260c22b21a112fe25084ab0b350ea6026802d21a50bfe263852c85fb01ac6b942fb853e15b422786c085130e6462a4235872a0e6c64441698a4a149c50d412d825a2a4c66e852518ed04b60968a910a42299a096c5230a4e31d202fd06108ba03da01dc03b05fd010632d83ea800300046f34039854240fc70a403584924222000c1690002010401a8039074a372a01ccda1000214ac1ac8038808300d40008169074a34446cc8035000205a41d28d31005214ac3c284eb051200e41af8df1008237fc2858d8702b24332020c16900020e9401a852b00720d7c6f8841d09ce17ac6a88041234e017c0ac80cd1b0e3584173914880bf01348cd8d71098634d201acd21006a368401cc00109ce01040b48435088604b201ac0010f0a05a401a835f0072142c02f851d05f608d434d8dfc85f717446fe423594ea0dec69c405f800205a4029c1cb072500e6000803506be157c28e80530bc600e2029c5d10b9a37d201ccd3906f6322201ac55f0002111c21a8c1880030a240b481031bce15dc01c800117c600d40298e110a22017c66f84bf09ca0f3483a906f06d60f7c20b83f7046a174417d851f038632fa17dc5d106ee45ac6ae42359b5e37dc6fa8df905d200bc1bb82fd0a9e13d42f3907b12021eaa029c00117c637f401a80391bce0a242e880531af613cc0ac804b1af21f343a0914b0c5608640008be30aee0a240b486b314c229ec1b583f70a1a147c6db8a770c8e105c53840539bce00d42e88039051235743c087cf1af2363201acde7006a0ea46d883791a6100d62bb803509c236c201ac00117c615dc01a84e11be100d601c802f00022f8c6f3805306d615dc0b486b3098a42e43bf87810e821f3c01a8a7b0752131401a800100720a2411a8d8709e6012c382914b043218d4286900e846b131401a80010512040c66f84e51c0233b48078ca31b3100d600080391bce15dc144816902b213846cc8d87006a328c02f83cd1c02403c6ff84ef0cfa173c294405380022f8c01c8577051205a453084e11be2056483a8d86800315dc000805309c2372a029c0011b4a014c6e484c51bce00e41b282e90aee0a240b486b70d621acc1bb8d5d18b6237c530877f0f0205643e78d911afa00d42998dcf1b9a153c27692bf19e100e6000803917c6340a029c00117c6374a01cc0011a0615dc01c84e11a2100e601c82f31bce0a240b486b70d6a040c6878d1519fe142425e84e51a32014c67585d109821ff43c087cf0a5213cc67b805f0799014e33e86831a3a342c6518cfa8073379c1448d0f19fe33ac3fe87830f3e1734387403582d2082c11a929a8003379c35b86b3000200d427f85df0b7900d66de803506ee0de42bb84e11a6100d60008dbd0aee014c01a82fb1be216fc6c284cb05123ee43c68d2f0f021f5a01ac0530aee0c4c14480350002014c2df857705f600e42e88d8702b23442029c0530b920a246fe8d23216a1c2a029c5c91b7a014c6a145338366142c2e343a98aee1382029c0531b0500060008e0e806b0d9462c40018aee36f4189803500020a243c982fb1be2173c1b28c6285f71adc3589324800315dc27085771b7a00d42e48dbd0aee0c4c14486b305f60ddc6478c5512020d841fb90b50001015e3cf83a08003153c26584f705d6000418c90c10efe015c23687dd0dc616c431e83a90582341217dcdbd0aee0c4c1448d3106f20d9462a40358d6e1ad408184db006a12f438a8906806b136c14486b70d62141429985970f26361c7dc878d0f0234c401a837905f51e4e1bb85cd191114ce26d82890d6e1ad408185c90a661c561bc8d388a67322462a89070a6612f2387c37b0741138635b86b109c11c2e029881089c313844024039807236f2315c37b1a5500e62bb82eb051205a435b86b50d621acc081870b00721c54265870f09b6379c1bb8a6114f221544298a7b05fa12f43bf84eb0a6a13fc280853314ee29d42e685611c1618ac371470f8e16024421a84430e1e13941e5470f8e2a132c38580390aee0bac14481690d6e1ad435886b3020628a43878ddb06ee29e442a885314f60bf453a8561097a1dfc2e684eb0e8237d437190d50a0e36146fc863f22151c3e51487150aee05a438783770ba229d2387c4f10e2a132c38580390aee0bac14481690d6e1ad435886b302061e4c69685cb06fa1f5c6ef8a7910aa214c53d877f0f02158425e87cf0dc6141c387862b1bc528a638a870b00720a242e487930e2a15dc189828902d228a46ed4793899613c429687cf0f0245b43eb8d2c8e2b1c2c048929b0e1602442bb8289086a110c1e584e50f2605a41448a6b0e2a2a0c20e8a6294d71044531471582d21c5453e86b30c662a1a534ca870c6629f238ac4e50d6e1ac438a88058336167a38ac6b31be21c5480747938d6e1ac427888050b92165c702470b8aee05a46f3870b06f229ba385cde702d235541058443086a0f0c2bb831305121e4c3858a2986ee0d9453047938f26136c14481690d6e1ad4359810306ee298442a8a7b083a104425e8a7714e214043198e168faf00d45d0479389b60a2435b86b119d634c401785970bb64644699470b9a5205a42f584e11a610d9e29e83668ce31ad4359850f046219c22dfc6b70d6606cc2df469b82b236322f5c03d234116366fe867d1c25)))) (q (q (q (ReplayFast.packedGroup 6 0x4eb434b81cd0a890e2648c8d6511090dde73f81551efd0d9e07a892703a2147a198c6f30d81046e0c3886a822b0ce43c2410f822a043c1b389270bba0cc2087c389021e046c22b83771225046e22a810f919a0d9c49383010c56043c08d437786ce249c180848b091a0454358903904e61774830411b86ce249c07983010b46071c08d841911fe238441a83790526486494e80e6821f0fb408a8367124e129c00d801305e217742ef81cf03960f34262812b09da13ac087837b06ee3ab475281571d3d043e00981150396129c0e7812b00360f342ef82f305e221ac08787f306ca2382087c367022a172417982f1021e061c29481571d4a0e9c753452986ce04542e482f305e23ab475983a7865e0e9a276c367124e0c0470184ec89d7215442f8575109d0fb61b389270c560c021b3c3670713074408a436788a20d9c275846907da12121b3c115071214a42d8836709d6168c07888cd08a24dc2294c3890a5216c6483839511cd14a62758389022a168c1b3883f0586479c226890686cf0fdc1b3852889d7045449d894087db168c3da901b0daa0adc4664389822a1cac3c9411585ea0bc408a879308c60e2a08ac389124e147c08a43898b620c0420c8301252a04541c488e7072e241a1c4c41911de12bc25382f305e2106c22c854307da13aa08aca9b18324a5418081150712131622e8c0b04e6418208ac70f1536316c60c830107ee249c08a88670932209a08ac4870f821bec3db8115098a1c8417a82f11092415c41c484985ea0bc482b88c4898b1314424887f056a4af233ecfbb1f6219f47de44cb89963fda387cc19252a0c041fb80f3124e243c22f890f08c21c3a41cc4870f6e1c846b28838918b219c6b288c49073126441c4a9b9832256c25a84a709c2166a4adc4b5094e2a6c2cd43898d6611d424684b5094e166417a82f12072380c1c484cb8996256c43f856f1225316e25a84af037e170260cc4b5095e06ec2e04c0b88ba13aa5f1c2c323cd2e867b18f4490c712d4253859b25de218a3aec29d0eb92a6e231859895330a546cf4a91851e21ea240c451090112662288293093129ee22782950b4129be17982f114de48dc1998a778682399a53ac6911a1129be17982f11f7e06c47ea490b85ae03da17bc7930046004c17882f708c218544854a6b8f2e1eea533c3fd01520642514d1470f6d243e06e890e927724ec3c94a1b8812255e9b48482927724ec16b847d01ee0374230890e91270b4c91948639126359443144818902253682e924c90930454424493b83a22332497c09701ad243e359929892171ebc04e83ca91f30aac2c586c48e57118c39548df81b61c6c3ba82dc91af4dfc05492ba90fb148c7d5487982e2362242ec7fb0d15203e14a915a8fbb0a8c3ee480588c64b12108c2a9042108f60ef82cd047902c60eb863b01611ff682080e486fb3f2c1be8eb88fbb077c12282108faf0a5443d470f822a244c25a84a705e2167c43f80771aca3abc75f872106ee1c3a3cfc46926b51e4e08a893a8f130b048f344f3838e106427988f88f070adc689477f82b634823b7c2cd24e5165e15a933e8603165c180472b85ea0bc4917471585324c7a34dc45d099f11d424743018602239a265c4cb121e15d443e44cb8ad615b443544c5822a235a25cc473091d0c7627c831c86b711ac15d872a8663116c921411589e604540e3c1c705e60bd417b83010c56122c246832f1ba2374c225430185e60bc41ad41c785e60bc41ad811b85e2122c2468dbd1b7240e208ac4f3022a131417982f10661045627982f30efe04541a38782822b1dfc3b78115023506c61a6928c82371dbc15084b5095e129c25c84cb02361ca440687b11b3e21e40e389568237132c3b784b5095e129c25c8d65038a21e208ac15305e2121c3db872120461a6c9488cfd2052385401884cf0abe0e341808789036204547ae92fb1126046c43581cf0e291dfe178877f1f951e161a98e648eff1dfc17882f31f851dfe27982f1067639b23b7c4f30ede1dfa198c3311cca0cdc733433186860cc4737477f9cfe0bcc3bf8783865e39da3bfc2f11cd91dbe27982f305e21dfc3b787b7098a121c1a3833b1f8513161a584c48edf13cc17890230ede38542af838d00ce21523bfc4f300ce21723b7c2f10a5a1a6c7e5451d8a3a4a423aad3811ac91c5681485f12522024435c84b5094e0bc40c085991aca0bec976890e8e1f1edc24346e381fe04043aa468388ae1dbc70a462b891612346f28de72071171e15185bf83be09146a445778be24632279c4f30aee16fc47344f38aee13cc49345778aee239c22b862b0b8e241c17893008b8f171c34187b70d371c848118cfd06fa3852341c57711ce115c315c487090a14a4232862a8b8f15dc2e3462b85e60bdc2338469123e250420b92688b8f0bc47e5457791ce165c2bb85bf8832249a2bbc59708ae16fc29685768b7f165c22b85bf0aef1edc2bb45bf85e2408c70a855f071a241a2bbc3f7082215da265c4cb121515de2bb84828b63116c270459785e20bcc1b1457788ce247a299c40907fa2532296c2a10a571c8481183f119f914a620489348a3f241c1cc892e8a3b203c70a44f385e20bdc22c84f3078a14362f88091231913ce17882f7181513b624684eb8d6611d481c44e185ea0bc41c544cb85ea0bc422f838a898b) (ReplayFast.packedGroup 6 0xa548fb453385261ff409b452f8e42408c95c4529878e021c1e1437f94d60dfa28fc4770dad144615b84f3851e115c98b44f18e42408c94890370d7d13be23a845d0db60a0c36e419f805a0554025927f2295065e0cb819f051513b622c8b09091e10e404383c689d711d42e144e18d8e10bc21b86db20920de21cec339073a433c408402f805e0d1c02591928997084c1c992ec8507141c83085530505131632c8d3e897b025c86d80e2896b154c284827c895f10fc950826f04da426436c85b5064d129e2399078893f1efc1eb864c893719d47a1866e8027004c9864493802641b2245c01326b1111e00986188887004c991443580264b221e9c0130bf90f460098e08879b004c6794391802637ea1bcc01319e90d76009865c8663004c92443278026490218dc0130af90c5e009860e85ff004c86e428980264352143c013214d0a0e00986e684fb004c25e40258026009213ac4770cae1b5a118c3390ffe1c2a117c44f08d20cc20b2c45723f504f622791fa822f273c2b689d081f7012c2bc4055996a2d842d58cae8077126c5a54037850e00ec01b8dd31a420cec6f3403b807637f46d0816d14c500ee01b8dd3000235dc26380551bde0cf407d8e1707a21a0401d831681f700046bb877f01f6383c01b8dd300aa37bc6d081170ce2363401b8dd301f6383c02a8def067a0f4c6a14117867a13c40008d77098e19ec29787cd217e44cc6a140fb806e374c02a8def067a13c46d080011aee1ad421e86b3088603ec6c6850b022e1f54118868f0cf2348470983cf02b6497c87f87c6822f004c35b80371ba601546f780fb1b1a142c082833d0a2a10f42218e1707d60f443408c6f0c321a7a07dc33d000235dc263815700b203ec70b911f21fe441a07dc059000235dc0ab833d09e2131c28387470cf61c1409e87cd043242fc18d40559a42368402a86950ce2363401d80371ba600046bb84c706821d1c2838e0f0f92379a02ac03b006e374c0008d771c2e3484016804d068201546b3878b0f7d015601b8dd31a420d040008d77005a385c01d84f1098e145417580fb0d621acc02a8d8d04ea43b417f858d022e172410c81652216124c70287430e9218cc316873f093e320c2b387b2822f00dc6e98341000235dc01684f1098e1acc117827d0c76045c92f8737217509f6249863317cd045e0c085150b1a19ec1a080011aee00b427884c705d603ec358863b0c5e497c3c687910e7e1f143e881170ace0bfc0f58e050b9241ca117c6b10d66320c31a8be482cb00046bb86b70d624b6c0c083b90d5e36f202ac0011aee131c01b8dd31b421acc117816500a909d61a080011aee0134016870280ab0d042788a6d1496191c31a910124bd00ee000877f1aed00de143803b1bde015401b8dfd06ba0eec6b38d55019a348201bc0371bce0d4c6904037807637bc02a83cd1c2e00046bb83b90776384c6aa8ced210200da02ac0551a72379c6de80011aee1adc22384350d620de413a838b028629840c081cf0512167a02acdbd1a420d1c6f3403b879a385c21e827d0506110c1fb80551b7a00ec6b383ef07aa1f7c6c68243043a2f7c1a58d20807701541e68e170076467c6fe403b800235dc6de84d309de1a041a490b70f9e1e0401d405580aa140c6fe848b079a01542888503095e385c6fe86811b1a0fdc21e827d0506110c6b383ef04860f5410e8c05019e0e4434f405587ee0f3470b80011aee10f422183271bfa131c253911f0f9a1d0425a8d6707de01543ef8d8c896b0f3419384a7095f34840008d771c2e37f4263911f0f9e1cfc016811703d6034c0438d54894f0c9c6fe848b86aa3482193c6b70d6a13641918326879b34848a18d671b42328c0688dee87230f046aa431b8a0e1ad435987e50cf20f3c18d833d02ce37f2143c013000235dc35b86b51a42056c0aa8dfd1b1a04142828d5f097a13646de8de7068e09d66de8e05000235dc143844704ea10d469c81a10722061c7a643a7875a103c1e14389858e4b52088c54b0a0204442a342898b3a137c1c54235846a0a2462c430186e60e541448c6285ef11440e3cd3b021f427c09b401ba1f61eda009c2f70602071c0798927021e006c06e80130f261ac481c84790a66346c3da87c10712406c37d83a711ba222c14987f6874f004c466891f240a24d21c4c1c706021e4c0dd810f0f6e1f0439086fb0386138400988c507124c64431430188c21e4a087c10f2165071e0e3801301ee0c041e684f2838f071c180840f074d071e41f891f0602122c493841b0832071c47992af11fd122e009916e87db42cc07b43cd821e04a460543a7802603da1bec4750dad04de149813686cf0b3436e40138392004a199c409256d046e162811a85eb091484342f388d235ba178c2c10a75046e122919480470b0c68b401fa4b605540ad8f868027004c0e882f505e20e2c4ad838c803711a44a0401381ea249c1b385b106ce12bc2538013039a07442a34013896a129c00981d10b35004e08d83671fda0bcc7eb82f11f920ccc25380230036004c00f81bf039a45740958f7b10a1046e08d8367021e157c2f18a6f06f9046e2af8367095e129c0e8854702d6046c7ae437d90d223842b788ee86cf0bcc178836505e60bc41b3836282370bc47fb837d02363ae21b3c4b5094e07442cd8367099612d4253859b095e)) (q (ReplayFast.packedGroup 6 0x24f4464931d056e086c2d58931110e06ec437829105b61dc43388107820a041c6d94671a0360414083883b0da618d433888b284374c7425884a91262086c0e28545243e216210dc93111924c7443781031ed604147c68291056e0b7c3b88ec12036060c90c91e5043620ec48d8d4d116522e67558f9b06f63ed245bc06b0e750d367a28ba11fea0d3473f48ab8ad600e2453c08300620022401cf7310063d42451c1050206007a44ec10502063e247b481551d2122367c08f6102aa3a12445c10502063e347b581551d25007e00f925b1e9205647b3488588b210642474881854e3d0a43fc23321250fbe1d6840f07dd1cc63588730807b0e4c01e83c890eb47a491286d690d718cc8f2840323a91b86041804f0dc10026027806b001117ae27385ea8fb31f643f548698c3a1a8a433c43b215d14c62308615254216142bd86c70d3e09bc29890e304f9218e35181670d5121861d692528e8b118426bc4d709aa1b0a063c00f0016031a09dc4ff09b605ac89f4081834e02043a2813a90bf0a7c9a386c090ab11a496c423984724932428c46714f912be14990b0886710cc30a84ae909f0a4c3b88773203e1c8480a80cf01c9213678c80cd1cb5212668b8a708c4f0b0490641978002065a180c28f22b508d61808234868b037493141b1868a06c22edc5db0c4d1976230865c894f103c25342f5858a0bd21d3c459074d08f6124823c8e170ce4385484788c64e5a421c5831bd507b614b81ec826b03f409a48418d6247f210fc2b9043d20fe150902e84430ae4110421b8d5a086a41cc00120bd20d614f91ae905f0aac94b482d88ee167c36d482b88ee20a615282c70b61209e0f285ee8b6316c484d4825858e48ca11fce11047d20862278a84903b0ad4519473b80661cec85d402f89a600ba3ffc455270917162e2921a8ff7075c99547cf88d248e23c6c29314551cc6172918520911c3e1648242897b0a4c25e4011881a0042337cedd02aa3b4a326c29308aa039211dc731243108e639087b70b1907762f8878c80331adc00c4021839e095a00cc02104761934079847504721ff414980191292456c422401988ae1aac14984b1020a03e400c84bb0212040c3b0870f0ff6207441482b30f9e0b749c280390be217cc3b887730e424a44048803101260854337826d104a1b6c0c2818700de41bc33a87671eb6457c375821903b91fee149915b123508e611c870f88ae0a4c3fd880d0d7e1c3c15a915b262e22723fdc2930df61ca492e9291012e20aa11cd0db2522024411c85f1268e40a211cc66f04720ad442188250d6b4d1c3d6423988ae0a4c16e8773204608e48ad884323ea2092337c109020644e2326c57d004117ee23a83c48afb11d435743c588b2123a11dc94f0526456c0798846847321d43d6894480430f1400884b1020a006401084bb021208ec33c82490c9a09b411c80f3018508ee1e2801104760a4c2be80f30d6a17ec8a9884c8bf70b743b8901b1a8e456c416457d878a004411d8293116e254c97580f3108108ee082824904750f1614980f90ffe0f1415b857d1042257c4a4846d0a2204dc01c87cf0ee2132480d86d52406153c321863d1ea908ee11d823e8afb0f1415b85fb0afa253a2fdc3c5056e12ec258866f05260414084810308ae35143e785330be217ec048889d042a09b4079933a878b259c4b18457020e040c1e28881104e408c70a877d0abe1fec45348278526209a1e2c293078a209e3b9925d104d0f1622b81030e42408c9488cfd1aca3854814877d0122061c48a85f1114e084c17083c5048e1ddc47d88610e96149c03381628fff1ffc4a988bd20261dc480f8dad104f03cc42647ff856e04dc3b8901b0ffe479448d48118c661aea3ffc9491a8e22e239bc6290e6d1ff623a922a8ff70a9c0d047f3852a37a435f47df8e4249323eac46b21551f4622792588f9f4a9416e47cd881248fa3e4c4030c761a1a3a3c0dd0e8d1f1e23193a08f7f1dc480f937f12921ade20786b68f2711ac2048791889e120a3c6c091204d1e2e80d878588d21b523c0c6ad02e216ac8d8477f8d2a34223a4c6870ff60b823a3c6b305a641223a1c77125791cde16e87fb0d11180630081368e570e6c491470f908a17ec41547038daa1734242423b820a00640108109018608ec0634577896e12c436d85770dad1b9e22b855f0a751ad615a82b710991a0615886548ce30b24985457785a21702008c011012e225a008c0f501e60084008809d0ce215dc35a88d3105e4a4438f901f08361adc34088cf098a345c16188d88d6b0a6407986b5108e1444948884d0e4213143b9887b10591ad615a80f30032008435a841b0d6e253c06180a927523c4c22a840112220f1447a46b788b212e235ac2b509e51abe22c86978836123a2bbc671111a20ac451845925221c7c80f937f113a15dc9554671883619c2340d355115519c622e80110042123c21c861521c1197630a92aa8cab0a6498b464f88ee4c4a326c1090206187410744338caa193c19392a084f315ec13c86dd085e10ec83082710ab909e6136827920c210cc2ae43bf87220efa317c6670a3d18b639192908c57383407543c588b20c0c832841908820f1230cc2b3267d183e0be91988bfb0ff424145b185061b6a2cfc6670cc209f22c6c3fd1a4915f68f28727026d15e62288d3a8a77) (ReplayFast.packedGroup 6 0x227c1338a66906703a4453845107b2228444f883301ed228620488a69067118417493071b760ee46f6458b914e11a422882ef05da1ab48bd84091266229c22882ef05da1ab4234917b080e23ec3948d6d248e1edc2c683f711420b0c15e858b1065218632f811a8b17229c22888fb0e52096c07380e50122162c23482ef05da491c3db84850d5a45ec1fb876910164cb496e886111fe22941f8889090c3229c22888fb0e52096c07382bd08d20bbc17692470f6e12143568769101622ec1f888ae906723ac419886111592286453845105de0bb4356846922f6101c2c592470f6e12143b4880b10261b5448788a111da4cb42e68e1511ed2286487890705de0bb44539247102611a436a84510d5a23ec3948d6d0f6e16342c584850ed2202c45085cd1c2a24349968950921b229c22882ef05da23ec3948d6d0d5a11a48bd8907080e22f430e88989143251c450890d122318749684907920e243e0e8858a920f229c23482ef05da491c3db8d4f1259162e46588a705de0bb49238773026d0e0e453845105d20bb42af858b0705240e230827d0d8523fe30e87dc91f7229c22882ef05da1ab4234842c8daf0cac1c341e58cb2484421c81e5019243d42da85b3064e45fc0d341e583ca49922f7c6b1258a34041548617086210bc2c2857b09c20de413b85ef0dae16d41934383910601dc6b283830e4923d600885850af6194632d8651034d23ce048865c90b70bbc176885a91df12fc88a48e788c21b1c361826f0b1e15fc1c883bf21c60f42254c2cd0cc61b7a094c6b30dba04a413684a90896155483042798b6609e233fc67f0d7d239623c88c886e305e40bb83708ff740ec3fd405380a63932471c3fd1239238625d84e30a3e0b4428485c086ff0ba4176844d07320dfc6a748dd86062366686838a91a70ff44a548cf8b6a18ba466c47705a6232619880ee918b10441e348bd920a4b4447248b392a2209446a48a787b22492451d3350f61227e17782ed08d645ea44ec5b504e91e5624387950f71225e17782ed0906225c3da82610ed5225e17782ed2162099c8bd457788c215da108c2490421222e09982248eaf11643ab43d987b203d4465488786da069a42dd29108ae437a2a1d2890a85077681187212522077481448298b4618a41be43ef88e60fba25cc623208d0f6642d84b90d6e0f6448e44b988b20fdc25c882911ca100448e485f842e476c42f486f88b20c4624784390c2a4a845848311078d219e22a865490bf16d41be47a5913e4b144a543d988de0f643d2937e905320a442dc0f3107921669a3904284bb09748e8484583be4982395c3030e5617c468690ae87071e5c1c1483b8be21b042af90f6905320a420c869b107624fa420c3ad1aad20ee20c882908ba123c41d8867120920ee20c882908ba123c23980f5107611c435682ef05da234409b8455245920ee23882c30d5a02a422a882c905324e420c883b08b2123c21d84751052114c857891690531adc41d841912721164247847512aa02a423286ab105a0ad4414483b8d6e20ec054891c907711c416189390d56115c416c2ef05da10b439a80ea90571dac3b8925c905303d446d48238ad638521ecc2ef05d602a41ec421d8552185c90a419f843a067a40fc40918651efe204936a8eaf105425c421183be08423a3c2ed05de1d5a398c28f012e4912395c45f231a024482a47038afe069a365c45d0d95167e16382a508c6167a343c61d230517860ef93508b631de43cc877120360adc234844f0e0635d2298c0f313dd137626e8555034d0046008853088670044219459f802216c22bbc011105113be008882a89c7004441643bf80220efa25ac011096912ee008859e8507004414144b7802213ba009c0110025122e008848a860b004418244478022111a258c0111745110e0088442886b004421a43d380220f4a1e8c01107a10f3600883cc872300441c844a9802221021bcc01106f10d76008835c86630044198432780220c9a18dc01106350c5e0088316850f0044271427d80220a1a0d3c01104f9009600880248213131c45b41078cae3e8a00cc4092161004600881cf00322162082ce5502b63e1200cc01100321784451401980322272081ce4702063e0c0aa8e868207056c0ab8e5281f3074407b40198022006444585df11450066082810300323d2476a8011038603e200cc011039621bc08281871c4605547544011896e12c42548105020600440df81c90b8224ac08380191116166444e85cd06ee3d72083c011039a216207cc1a7110d006600882a50e61004649588c90022042400c892310760ad4083401181f2042400880f6892742ac8109012802312dc25884a90022124c2e081bd0a8a0a4c451882322b61adc42d4493802243cc17087750dea117436385f108ea15dc314869b07ee1a1c3df8844821303e408484930e8e0aa444b849988a24c9a084c109092703cc4914109926e03e4227810910de086e2b6885e8213113c16980dd0d6612c425484bb0212124c9938896820f0a4c41d893708d603042288a2b012220ec48184990b421cac1fb92dd11c503e649e88c904364c7440f80f9124611a414992d881f316ac49188870526041c07c481f8022006207cc469056e03e416f87710ee6207c41d901f20361c842288a2b202a49dc6b788a701cd19c630a92d08437))) (q (q (ReplayFast.packedGroup 6 0x21c418f8040917b0adc15889d291770adc1598b6a91530ac41598b2c8917118c245465d81224b7a24fc4f9093d1436968850d25bd193e20983ad08c20aac30a865d213a411c8e0451f88260eb423b86570c9e147c81a83ea8cb7104c99783578826196c45440bf85260d5a05bc0bf016e0092422c249108922d621891889167077c12142ff85fe0092191c66d0cca0c8a0fec00103f922be91b81b114ee3efa456c5350a72069a454c3ad088e1944453c30d15b5229605d833105ff0bfc03648a1852a4db2110c63504410e268f492250711227e0668f1a8e1f05143874899860610641b1489788321a6a448c2ab087d0de63098378911f0de49cd488988120bda441c629044921c62c88581034d216e2878678907b49c440a483b894a458a419cc5f0a4a29f2416c49b04fe05d2379c6f315e520ae23589fe8dd71bac3d547f18326066414547ed8ad615b457547e995864bac4c847d989921f2e30187ed0f411b8615b82b51425001600286e08013001400445f5800a17d209ac00502691bbe00286ee8f5700143d547c5800a1f123d0c0050f411bae00286ea8dcb001437247a582ee10d23cac2b5056626a23bec40b0a421a223b5c41f254d1da62928e8c8a8713542a1474796061d5464a473588424dda24dd0c909351c469268bbe8de729f40868bb28c9743e43ec86028c5f20ec35f45ff8e9605822d8c1df1a91162e29e8c56896b027c314811b1645127629185d8892f4b94012449582364df417a447f8f5a40b495e4433855612da216c2b7203235ba202c7730fad0fc6379877c87b316c485443578566428a177c04f00f6049e3909023000a0a8422b929101ce367c0418031231500f609391c300790bb614a91cf0e4e21ea175c5b126bd0ba65148d4e857709b48df42838e5a204c36992f104e718a404f811a84cf148c2e94261852a1f2a094c45f061e4152002c129114e1024002893282530014499812904e6229c22882ef05da0a0c8bd86ab04ce098485888d4850704a417582bb04e6229c22882e91272232c15083d9116a21ec15887730ef235d43f993850e42408c3cc855f0be24a44243809107e22414976908b061e0dbc4664129914e10140948293085a0a0c21982e907b222f445a839906ad10b60948405085a0bac15d892d120a16dc47c88890c3221c2219c129114e114444b442d880a1f1c496440584e6229c202842d0c46352c447442d914e114444b840584e6232c216840505d110b645384510562188c32a8898880b22d41ecc2eb05760dfe05e838686af17fc24342eb8b1624fa002c58b000a24fa094c273119500160948939000a0aec175864f017a09cc46587d711690bae09489390d56229c22882ef05da0ba4471917a85d30d5c453412985760ba417592a10866118400990b31a1220bc2a9859b09be1b5c7e140078e3e1ed44008cfd07e21212002c7730e42229c1bf901701221de43cc867b08a216346b68005000e197449c400792a211843d24005914e1de43cc858d123a125c33d849d114e1de43cc858d0b1612543b9872108a235b481190290c061fa43f8864b0e220bb417787710d561dac0948007000a195c209807f1e0611fc77e437f8ef21e6415d8273114e163444988d086af119c48e42bb825220f2141c8a705d20bac290839b0f2a0d5a139c12901e220f2094c8a708a211ac09482730506227c24186ab04ce1ed43db8191203e1c8404f883311aa02a46b690ab12a2229445d828d8cd6046a141c2830d560a32141c12905da0bbc453845108d61da440582bb050617c481489388577229c23584510e8e1edc17682ef085a1ca413981290122216c80b858d081222cc4b04283914e114423582ed05de10b439a812905060a4c14c82a111aa22943ee90ab11750a0e14182ed05de229c228846b0ed2202c2af8e15051b04a449c4283914e114423582ed05de0fdc9bb8769101604a484582831c2a24e2141c8a708a211ac17682ef085a1ca407387470f6e12141bd828311860a3415d88af0fba4934448428d914e114423582ed05de10b439480e5019e20b2141c2ed05de229c228846b105509ce09488a708d6162c22882ef05da25a435582a110b610b43b48747113e0244394880b0f6e0fdc07390290d8212141f885f10abe47cc48b4129914e11ac2c584510252227c24182610f6a1edc80f872101ca02441398d6d215622a445f88970c461f7446d427381d20a3423084ef07b104a614683ad08c20fdc1bf84770706495c13986c70c1a0a0c28f862f02510a0e14184b507d509ce23b826d04e61b7492884e2870711dc1d684610d621b0c830861f04da09cc271924f0db90dfe230828d114e11ac2c588a112ca101447e88ad0122460448b837f2442418446d82ab0b2e220a1bfc58b114e157c1c1837f12b922b62c587af11520a6423088a708a20ba417782ed01ca1c7c390876b0ee6099c6dd8d5305ba0f0498388da9143162c3d788a905320a34453932d0cba236c04882b5145520ce16b80e907b30f6407b428d914220cc45388d311420fdc453846b0b16114417782ed265a22b421687350e520a3446d937f12a90a3630a8461114e114421f92a104da0a34072809107920f1c26f84390db61b742a98378915b229c228826714ce2472450c833114e11ac22884830f6e1c8423088a1249a1e92450c8a708a2) (ReplayFast.packedGroup 6 0x11341788d6515ed1ffe1738f9a8e6f359455246ed8eba2bf231cc4770aee02aa315c45f11b900be0aa802e8b5f0f841c34209853222fa0fec20903f913361bd84cc8b430ad445e452f854214ba271c2b50c55133626686ec891327e444489fc882f0acc15a89a4872b0acc15a89ae87070acc15b82b5136504d615982b5135902fe1588bf881570e5405f80ab046a138c62a8407026a0e0c4f888ed14f632321c1c135072a02ac62a840709c6224c64783830bee32321c1c5af026b0e542718c8b026a27c4235841713e242b448d4135872a138c64580ab18aa101c5aa82b3017e08d41c18c8d089e0a542fb8d7505ba323c3b8877306fe1d443b1872120462fa492c84c90be6072c5749385252205c42b3806f00e6024c09a81a90b460e1c7d1809f11050e0e1ca8c8b017e02ac11a84e30706105a1cac4e3017e0e540558b4b046a122463389150b4110162968404891312242d7c0bf015623b411a45a183962b72244c4e3017e0e540558b4b056612246338d7506f61ffa244c0bf072a02ac2718c650812113424489e508d6255a244c0bf072a02ac204823509c6231c4448c68882f222464741e384f2078a1d0c5a1109e0b82055c0ab22dd078e154861b062e10c43628585064e12ec0f140ab925a122427180bf0156105c196889311762d544808c8d191e113c14a83d908d20e843ce83ad24a62fa43eb87f325b235d43b884c90b5e16b480d87c50c7e4dba055c48909c602ac45d84510526322c6478469003102ae4968489065a138c05f8c8b16aa240464684090566113c14a8d7505ba1dc43b9837f0ec61c848118be924b217cc2fc9385202e025404987370b92072c1d08ae90f3a01bc2b387c50dca04d431c80ab04491cde64682951916322468485d10e6d24b624484e316aa0acc22886550f5e2e9245dc2b3056e2d7a1c1c2d3070522a615984af88a212ba244c489017e138c4548399089a24b444988bb126614b43b987d726be24c44228bfe92672da430c89369153122405f84e3126622a445d8479082224d46628cc70a5a11a4409877324061f5c3148bfb017a43f249ac29308120bdc16e8935199122a649c837f115124e6226933f270a0dec01c893783962bea49ac52d0ee524ce1cc892d96ca3304149852d056646b2244c489017e138c1cc88ed125924c632a8bbc925b224c45d844d08f22d9430c865515ee01045db4489817e138c49688bb089a122449881c708122d9c30c865515f24d8c5dc4931917611345b586190caa2bf49b18bbc89130e642448889198524b616980bf09c60e0c1cc8b650c3223dc57b43339342277419989e08a3f147c13a491f812e4442295c2a10a561eda271c0bf124a138c60f8c350eaa247a271d16f09c6307a493c40923cd186e15483170d8d138e2718927089a23b46a6861a92570e6461844e3a2de0b4c493838384f2138c2c28382918f224c85682d304f2138c2c2862104aa34244638fa6924f02fc492cc310732307a28fc89d0b66147a491cd6515b101c681485e719fa385403a80710aca15c4375491f83962b3248ecd651599246e2498be892331efc5dc49178106002248ac2b32681244e2b58d74817f11f405f80f6921f35b44db490d96321d546544907842a157c6c9490595b21d5461548a188a2121c3da87b720361c849a785d7185648fc5e845d79aca2afc8e68ad884c335946b68ab0817f02fc2eb8261120a323c4508c8c920b09842eb889307d123f6148887a84c3175c05f826111fa241c30c8afd11422bea47ec261089a23f4159844d05262414486848508d200e42b581cb1985243614990a0920b332423490a284c309844828907954a1d545b4490585260acc47d889315f21d5466242619126072c13048fb88124e72130c7bf197e42cc1308cc4817f23ec2eb8479120a2d5405f8451191e243457440bf8566114405f490591f6175c482844d120e23f2486c29126d9241e2268619021e2bf2482c44d11f6175c23c88bb017e23f65b5810f88d2043c24240bf91fa195405f846900822ef247ec7bf198e11a405f48fb9126175c1f488930bae23dc47d87bf16cd23ee3df861915f123de230882e918f0f8c1c345d78bae4d2c47b867b167a231c61a8893186e11a41608d8115c212142d685af0f6e1c848118d6d2052385426485e70f9523de2eb8c1f103e30d43aa848705422b343db90231b3e23d60e58c308baf307c59e85d711da175c449844d18620bc461b45d7967a175c6a6844d0c35175e16985d704f2342427186670b0a240a310c2a90c421b122ebcc331862207c9d1875d0f761ee456686f70dea23d42eb85a31f4618a434448f58a46071452948ed882623d495042618b460982475c2910fed228e14a88a29143113c45048e3962a15ac58d48db967a235661b88d38b5630c230dcc33186e2f4c40f923e87d31efc64543e58c16186c0d3431f88f20c7c1f283e908963e8c2ac85c091a30a8406047898b561e2227dc4c70751067e27d819e913f227c79647e58fca141c88148cb8b864a0491846c988ee1b22332c9fd27562fca2a6c4a50a990ece1d98665104d230e7d88e6302b23dca45ac431116a41dc1f548bf83ae025c0fa434986aa0d24733451f888e147a438c40918a1189631288a68c9f0eb41f5805d21f9147e20986570d3e14f428f40418826182c1d692ef0c9e)) (q (ReplayFast.packedGroup 6 0x1f22ebc7b70e4235943a3457b889a03c42bd8c4118a6163415089050f6e1c848118d6d25221afc5cc80910be209242f0457b81e219ec226852b0b1a0ff43db8721204635b46b281cb15ae37544328aa3045e1afc95b85650ae218f432187ca86674a8400885850af60d7203ec47d01f101c6038844d008201f4078923d003a120c3da87b720361c846b683330bae248c9b18b988baf35942268d6d01e214ac93e8aa326c62c72295c0f118590cce020807d01e230ca03ed383089a01f420484830f6e1c846b283330a5607445a4823513c114ae0e88c40866701f429592af0c660744199452b83960744567407d8cfe01f42c687b5203e008c0e889dc80fb074461e4071808201f422681cb00e214ac204887311760fec3da87b720361c8407885d68a5701c4295890c917b03c4620487388d248fc24187b5203621cc93e80f1164d21ce0788bd48a571134234852b090a1ed480d88731a8e03c45ed487381e230f233fc67f144501f602081cb089a01c403e887311760fec3db872101e2248a45dccdb0eaa2c1a439c409089a11a46a584830f6a1edc80d87211aca1d1c93e8aab153e171c551474781e22b3a03ec44d0e8e16343db87211aca25249a785c7162d01c6226938300e2243420484830f6a1edc80f8721204622ec6b2893b20b22c1a038c44d117a102424187b50f6e406c39090231aca01c4957927d130501c66b28409089a26445828aa710e60b0c12f81910da601f4050863100e122f63a3858d0f6a1edc80f8721004635944cb47478e8e335a3d5c467196914ae22680f1003a313c29584828cff2e0c66c8235857e299a05fc295056e17dc9af877b0ee6406c811867f26dd02ae9a593ab17a10106055894b059e4aa46a68479118a253c11a80bf08a224c43d5923517e60ac432a8bb1008222f23d5cd4d037632243d582b117d11eae22887aa926323144a580ab059e4aa44a78235017e06ec45e82b708a232243d5cc8d23ea2ba21d5c7ab0756491a1d0c29308a20e82462c931017e307a450cd6d171d0fa63ef8812846b114405f89311296253c4b0895111420b843b987211ada405c04880bf07d22e941d68461046a188c46248a18d6211e406e8c27081211441d684610896228439087b7124a121a450c46115960a746b680e5171e024431192ef11420f2a4b0c0ab129e02fc49881bb183e2ba464486b51919122624489d4928f1e4c82d82fa9257148c0af48fd8122188c3ee47cf9ada26ea202cd6d17590e062b7818e817f02fc4a580ab03863534078839917f224ac158933f03762bda185c56f189502fe05f894b11260c2c4a58d4d12a20e043df934d17f50e063df8af88617252c07883810616251c61943819296224c05f430b929603c44a88acc821f11a461b40bf929602ac1678d4d2552253c18583810376043c1cc80bf117a0e6499f8b13080a2b12087c0ab1296253c1c081bb06160b3c9548d4d021e1f3c45ec6b108f203741d6841308c21854225852907864dcc450c4df0aaa166a3e7c7cf1aca1d543908c110ee623f23e7c8e315924e4c58d410f889a043a1c0c94f129603c449580ab1296253c0dd80f1089a1f3c6268ad9124615bc174807707021c923e7c0ab129606ec2268469090a1edc3908d6501e22b32185c94f129602ac0788d4d0f9e25441858399017e228499f8b1491434cfc4448b108f9f11340dd87cf07322f6462487cd18990c2e226830b0522228445e8c0f00ee0ac49c248a1852211349b6430b821e2c64564829306151f3e450840910e21f3c9a7495f88d20adc00c48bd881223ec24382b10f6e1c8445e490d921a339a185c2b111f5063e148933f04ca063a044c30b011125764ca85751439256e15b92bc92ab0b2486b4953837a25fa4a8c1bb0155253e0e180aa929724c48b749499ada359455d49479aca1c843db93a283e71d6c3a681ed03e525162048cbe928335b46b28984927f092c8df4007854211340034931837e02aa376c1331f1119ae15c921c8c7315d4672418f9aca01dc0c7423f9ada2ad2055c63916aa08fc31c80ab0cd6113c376466b847e18e4055866b104a323a335c0ab0c7208fc33580f10c7227c2335c66b0ddb323464784770aed19ae15f8c8b191e10243c993ab03221edc5f4809f204619ac376423f8c722d5449f8639015608fc227932d191908fe31c80ab047e03c44f8423f858224fc4988639015632242d591e7203a0fdc04f80a7047e2fa249fc9310c722d5422882c11912322c3ffc5ab124d1e5e6b68b1e8ddb046c9118ba48c731bb431c89310ffe0e643aa8cc08ddb24c43ff83990dda02aa1c0c797070124f62348a0892772e143d88aac847f073432f824b047e44aa49cc409198d24de20389a2926b101c4f74933880e2792498c1d1015524b666087b115ed246e9d58b348fff1ffc05543a9898e0d041d44901910622ea46ec50b0299231e2b5856f133122fe9d58bf8917b359456448bb9aca266a441c44d08d212143db8721109e0bc41748982909f35944ca473796fe26cc556846b05d118e6055932d0c711bb60e48af68c7302ac31c86ed01e207441cc844d015632fc6618b65140647e42048469058206445fc92b70906027c31487b702361c846b68bb68ddb18e405581d1089a1bb423484850f6e1c840e4884f0e6d1bb60e48b6b0dda330a427c7b70e42) (ReplayFast.packedGroup 6 0x499c1cc858d0f6e1f0439086fb1aca35b443d87af155d0e661498af31aca1c843b9887b17e90d161d0844d13fe16343db87210f5e25020a3c0c10236010400382e9074227fc1a28af31aca1c843db8cb116c210242db8146868b186457942e9a6d2163210ec46700310506060811b0082120410e411b8082030408d848102810976158825d10f5050644881cb02821efc658411b81820104240811a84c30acc9ca411b839606ec6598b61195e0acc4894015802a0e1a060c11b008209840608c2d0f5e10aa060c0f104c2046c17487af03a2167422683fd08ce120c3db8721037e030442788c707323fda060c44d14ce096c11a83fd08ce120c3db8721068a03046b28aaa85d3046c0e8804105d110ae226846707fa120c3db90230bad0d16226846707fa120c3db90231259098608d844d00820d140788c2d08ce0ff424187b70e4209821a2c47d01ee046c02081d105d211341fe846709061edc3908d65128235b411a81bf153d0ba64158af305d232ba10ecaf30eaa32ca08dc11b0a560724003844d008245bc16981cb068a110c10e846707fa120c3db9023037607140a8842b093a34240b388c289c33db40ac8f98893b0b4c06e88391a12121e0b3801e88870a9c35986171a02184c2c084e0885729744118a58868b001c8b78041038a095c16980dd054e342485992e1212e141c0d3849b0bd2064c89642f9a5c24a0210ecc3b05f230fa0a3c48702830e64657411b800e1acc23e852b03be046c0df834501ed046e0e4852b000e01040a082a7000e1acc215811b1b7e04840bb81df0c4615c410a411b800e10ac10e81cb089a0ff423384830f721c6c3dd86f7054e0b34020862325de16442c0844322ea069c492811b23fe421c8ca814721cd046e977855f0c46077c15382470d060854048811b13ba276c24e89708d07066c977442b839611341fe846709061edc81181df054e0b3421580dd23763e9233fd0230e4243ba215c44d0856208c5a1823513b515c604d857082431acc1538dbf02ee04842b8c435070d10ae5a3823513bd05060ef82a7059a072c61d839905f230fc10e801d187a121c8b780dd08f646ec215857114aa35a418b86690282421a215c2cd048e15c452a42f98732208c150856b10160304171879908564a449d184870d06024461e83f705f2492a295c1bb008219fc295867f01e22e44226846707fa1ba64a684828cff113433f81c908ce0ff424187b90e361edc390890f046a046c04b8b1c8cff072461645718f721bd43dd86f70a464114900934282f705ec4aa456587064e52008c3fd2161001e0088007008232d4240c44d0757119c1fe89568023001c240801081cf1ba43d040118756001c02080e708d215c43b987790e421e646a7867f089a15c43bc87991a7610241fb877120364dbc31487730e4215946b28011160515c615b92bd20262b0a073c0e7000e01042b8467f9aca2c022b8c2b7089a15c409b87730ef21c843cc8d3b267e405c9c78091042115c609b87730acb408c33f43ab800e01041d58481039611a42b287790f32353c6574565889a15941cc82f10376404c5974565a026300a1d5c0e7000e01040e583ab05c112d63d28d8a875711a422687710ef2406c3cc936f1a76353c31483f722e2092443440e7800e010407383ab090311341fe81c687572ecc15b8469089a0a3c98c90b10ef20ff43cc8d4f195e4c643b8901b26de18a423482b7089a0a3c85883f700221134234828f056e42c41fe895f1961039e003844d0082039c1fe8d3b0f821bec98c8bbb089a0adc9d34375851e043497b826903e1039e22682b70caa0a4c07382b7178614b48d640e7852611a42268f97090a4d943db87c109ea1c8481186fb2632226c5e1864d01ce3854814809306ea15942b885e70755084630b821086b7191c3d3411b87fa4c3a038c6e50e25001e0388041000e046c91e8c41189a16341fe83990f6e12048118b9910461ebc629411b808203c40df844d2706046c1fe84830f6e1c841ad839903921cdc11a890086b7287c11a8b7e82374e0c66a82e903922c1a003c0710082001c08d844d08d20ff424187b70e4235941ad81bb15990d6e2268c3107320bc459e411b88d2113461d839905e20ba459f81bb159d001e0788007037e113423483fd09061edc03e811b07320724441411b8e420724427400781e211a422680071176102408d839905e206fc4d4886506b5046e506874706b5001e07881bf08d2113400383991a9e0bc43da87b71352407c3908b5125e235b425a4007858a11a4356844d141a2dbc161811b22e21d1c66980070542407c80d893f24ee48640ea8c00823711a42419357256e1edc04f86290e42046c388435b889a21cc05390ab06b6407c1cc800719a522ee22688bb141a0e6417881bf135122ee22693ab18060e6417882e9165e06e45614873980e23446014865a65a2dc23a3d32d22e119fe57987b11965175e61a87b1159915ee2048cd680e3070c038407d8586299a038c071008201f42bd80f10bae31042c687b70e4219fa2ebc07d01e211342eb858d0f6e1c840e587af04c1175e03e80f1247a113459f82c103962b3c2eb8d6509061c7c1fb901b238a00422bdc04100fa15ec45e858d0f6e1c84078867f8396248a2bdc04100e201f42bd85e10b1a1ed480d8d4701e22f4a2f0c0410a56))))) (q (q (q (ReplayFast.packedGroup 6 0x2f42055c3fd0156122412d90150fae272202cc02b0372048400d800700820b1c12780f1039203140e881cd037e49bc02c84891e5901662ce8c9717d629c46498b570fda1bb2015c0070082065c64284fd015e114406087c10df61ee437a871b0f6e408c3da87a30ec60ff423380d701b200ac28d87c904ba18ec61488c107ba4d0c1128e150be617e402c451b8a36309a27ec007024211440cb8041190a119c5e88a1b17e1065e07884510082001c090819701821ee437a871b0f6e408c39087b50f461d8c1fe8467091214ac9d5883713f627e415092910d7e385431d80950be617e411283dd2686036402cc4fd00b20d040ac80690fa61c042b087c48a5711444e48235037e2caa0cbcbeb192a10249d58196837304840038041037203c42ab83fd08ce08e4295455797d611445d38681184114ae5c38b8f0a370ac42574489815e02a44e440ab81562752202c44f26510d6e3cc80c084e709e430d823f894208fa090c1210f5e09ca174c66307220c9c31042738242006c139847b000e01041ad926708a2321423380c10f6e1c8417488a086b715dc00d427382421ebc0dc423f8b6a0efa0dcc007008211440dc827301821ed43db901f0e4235b411f427398420e844f941b988a2001c0208c8501821edc39087cf046a06fc3cb412188a20104003801b0372321406087c10df609cc1ad840509121edc811812126d212d661282fb1595101613984510082001c00d81b9190a119c9338405194e286c614440586b6006c13984510082001c0dc8c8501821f0437d87b708ce04842028a1b24ce2bbc47581c316b510160038c1e8243077c09082a70cfd0d6e2288041000e06e464280c10f6e1c846b687c10df60b845c742e994361012139c1b922dd096e4fd937f185108fe5c7937f0f9d084632c8fa30ede142c0ef80dd059a1acc0ba41b981e211440208007190a06e40ef8245054603043db80071a9227ec11a81bf16b906e62288041000e321406087b720461c843e782350f2e07041088d6d175e0bec0dc823e842311446b68baa832f03c44f9401b800e006c0208c99032e0ba461541978082001c00d8c99032e0ff422880f10cc9071e32086490a35065e00d8007008205bc0e3821113fa037415286b1058a3264228858d0f6e1c846b68bb1048a077c0cb8dbe84233264228858d14ce1edc12d87211ada039447e8bb0838f0104003801b193232ac22780c10f6e1c848119029252235b42f880910fba2ec200dc01b000e01046428147000e2fa20a3c3fd08d20af4323835b084a344a00dc48104e6051c0e386b102de001c00d80dd0596084415481df1b7e09240cb4211800e114406087b70f821c8437d88a126322e9200dc4b504220244228807d0182006c4ea44b588a201f44ea8715137509ce0a381c7000e01043d78451018209cc82e88a08903001c0208c84832f4bbc3118557041e065c83e444d88c2188c959414781e2071c0b78007028e1134228807d01821ed480d82f3037e2692226c9f70757114403e4147800e11a4020845113e6051c9968c94838f1144020800702de0eac22680c10f6a406c6a387c10df61edc1fe84810912071c5e882eb17dd12261708c28838f408c39080dd038e0bcc17d82eb11422cec56581df20620a9c000867e838f071c612448181e20eaa226cc93192e03c41758c20875711440b78007075601f406089f713f61ed43db901b0e42408c6a382f30f9e1eb44e489a5131a06fc153842b09110eae2288469000e010464b89f319260a841d08c21028e32541d583f11ada4a445d38091019e23fc1278443818a3cb21f8c4690e3e1c84394901b0f6e203490c930309090eae1508be3045e16ac3f681b916ad0e66971868a86b7351c057835a84e709cc1fe80c10f061f0431986fb26322eb2139cba7192a0a3c4af418588120fc20b7c4510082001c0c282730d620a4c1d0839907fa03043db87c10e421d3437d90171ada21ec04882f713fa2ec45f982a925de4d8c31181df1b7e157c578816f04290e6664c82b70caa1ebc5d3434587fa17da139c2930756242464c8c9708d20adc444851104e62fac3eb87f325b200e43b884c90a9e406c9b7863f0c8a1f2a139c889192a14445d3861d056e0e844f9811b15d61d0c80d936f0c521e7c1fb84070b1600d20c2c451068a09cc00380c10f6e1c840c287af073106161a280c10f6e408c39087b520361f0422683fd04e6001c24081eb01e223046158c291a8e0a849488cfd1c2a40a45e88093099217c408d8acb030a159c221849d8d5a0b0495b876d0c7a190c0734481868a03043db872104e6001c1cc444d800e09cc1a280c10f6a406c0788c2b184e49f4221c1c316750e6607888a0868b09cc003804101e23082139c5e1000e09cc228839901821ed43db901f0e4235b43d783448733114406087b50f6e407c80d87211ada0d141cc89d513fa27ec151842b1a8e2722215c2490b610e6606087b5203e008c11a8c2b03822d7a1a2c7cf00462ec2139c4510bc2001c0e88c2b00fa12220a3c2c3081248fc6a58d1303222fac1398ba6828343d43b788dd0479048e04b8722802b42cc2d985b71a120b4c06e86b30bd217b447c828b002a05fa08dc2a701ba0b2c12481df23fe4bcc10791bb024607f41ae84b48183119c2fe40078282046c06080070082051c149844d068a) (q (ReplayFast.packedGroup 6 0x321a0fbc867164907965da82b510cd078e64e8bc716ee075e159886681930aa421f401581920052031c7af00c5005615490b303c616d400a418b8b1209e48f0890304da16d436c85010bc5021e8de838d050e1b6a031c06303a22bd45da818b010e018c0e18bd703ae018c5a08171057209ac08681cf14ad062e04380e317ed021e03181d100c6070c6178063010e07940fb8aa9161e0b040c541f7810e0a9403181e503ee2f2c15b933f274a2ea20fbc06303ca07dc9ca88eb0acd07de03193a50ee61d6c3a6872103ee4a842af809706e9062e55c8655274a062a043c2d701ee0a9412c82cb00c609cc54b8b7b161e2f2c08682b3012e4cfc65092130b1246f41c68f17010e03ba139c279047e09ca02cc09701ae016405542d781ee0b2c03182b705ae2c2c99f8c9d0b1246f4845838d06de0c3c21a80ee85af0a4c07b82b705ba1dc480d91e51a9a32b2152c1cf00c7018c65b4297848a077c9ae85452526140417a41f196f630340998a9680c7018c07881f08443148c43542098c2a104c1d6852883b31074315405980b21c5a0c5c45515d9018e57a81f1037e062c4d581d900c64b14231875d13e9018e0ec8063031628644d581f1142a07342d58979041208844e6420983be0914226418b83e206fc0f8932d03160a5c5fb90690e6620648fc921b16ed062e0f8820903be062a14bc063197908260f881bf03b107de6b28a7283b3018c0f88cbd054a076423186c7039a470c5da85c303ee29fc0868f6a83ef16ac5b141db81524072031c7af00c5062e12281cd0899018e57a81db00c6062c5da8463185e0a9427793070be20b5c4e6809704121c74245418b976a076c231829701ee488498381cd0abe17c416b8979012e04340fb875f0e9e062c0b880d513550b5e23193070be248842af81cd09de025c14b8cad14fe04340fb87590ebe407c3a78d1704ca062a0f8c063185d07be05484030155076e0318c2f037e076625a8c8681c70ac4148857081ab07bc473857f0b1e18341e883be80c732dc57a829300c603543d780e28307366c04881f081c74c4495e877303b22fda06ac90b0306018c14982e901c6076c06a41f181ae0fdc31540d587a60e1c04f81f105623024170895901a907c61e98387013e0b643b9877503e21c6c06a81d98b022ed206acb8b125e0fdc20580d517c1038e1498bed0562038a0c1c0630526060c59892bd0ee22d8c65e878117ed060e0ec890b03b6060a0f9c7ef06de07cc47242698c464b420f9c4630c46026c187868c83b70aa40f4418383b2242c00981d900c62cc4485829305b21dcc0f881db08c61ac41c38bb5013e2cc416c87730eea1c6c06e8097125e060c1fb840b03ae2f84181831f06c5076e96081da83e330242c08bc683b72cc416c87710ec6155a0ecc06316620a4c17480e38f5e15da031c7af0526242c1748c8705ae140c0de82e1176a025c3b9875b00c6098c15b933903e1018e5da8d4d195a025c3b9818303b2076c13487211ada10a437180e300de01cc2118cbd25b206f42d485a514fe018c0f980ad0ad1140e1c380b90166118c29581f485af1ebc16b8bb516c60acc14986550846140a16bc90b05d2321c149856105c20aa435880dd25de0b2c2af862303be0b5c3b9874d256a091c0e94561a4ce15841598b77164a0b843ba837f0e362db42c2c403258224ba2b0cd4d176a499c16c87750e3616146658387013e02e449783f70ac231aa2c2d2c1125e0fdc200840318ee035685783030c560db4091827c80c74af43ba871b0ee61d6c3a6809703061cc406a837503b201bc03980630ad315a43754581812e075c0c1457797522fb42b8c097272a075c0c187728acf0adc5bd4561860648ea2abccad17ee32e48158bb483df07bc47389030c3e16ec1df452b87223422254d131095107d61c6838f061e0dbc01241ed8c3e229a0c1c75b0e42039407181f103ea10a40c3818303d9146e1c886c287a70b4492a851b07a609bc29583d10c1e069a295c6072131146e25585bb111d0e462bf858f0721140e2168cbc891727345059137087e2852240c58f09150fbe14883ee864f49b406b42e9996e0e0457a427384f2240c13e858509020c9a0f1c8cf03c5032613c8273019219a417442218442483a27eca3b149a2a4c149920f0e4e1fda041c2b7266d01d614982b70d5a04dc3b986e308e20a4c22a82b7026e4e1427185330ee201d4041901f001203b2278c2cd264112de1669087232a237436f44b595ea1d745b141c78a46071a240c39122e9040634583d50d0903fe07f81010ecd0fbe905927511d50f7615484b68443205c3a988150eca08821a5c459078d097615084f083130e4469f407780ee06246b2425b83be0852112c45526c1071e2e9837b2089032e7e38fe7069639ea019c4c70e0a00cc06541979eba39f40ad8fee82470dac28183628243195c1be411f813e0fba00acd09002a19d2055c1231ad9016621286fc805706e43d780078902114402c802b0242001c06087b50f82407c37d80ab032e047c8098c28823f02bc06087c10df61edc81187210f6a1d8c3a8867b037207ac00d80070fae230467e92911c2a40a404880950992047c61284b50ada15840dd81c5167629440e3888a823f42cc2db83cd0396168c59d811f159619ac5284197800e048402c848108a203043e086fb05c2) (ReplayFast.packedGroup 6 0x2aaa0f9cb37100a0a4c0f9809987ee0ff42038b730e562d32046d0a5013202348a041e9800e07a44228b6683e7428400a41e983d2405c048848b16cd07a639081a98ee605be8098b2c802b15e45b54007802a001a028c47b05a61acc06e81f2802b00ac00a82a903d2014200ac01500a20b4c359867b01ba42cc684850702de0a9c2ab416f80a2005468490b305261144159816f215a06a42b380188353141c94091150a8a1564812416f80a2005433d8d092166141c89a805102c20056028816f005619ec00a829308a20acc00c867b056611f42338cb302ca35d42f8855f0f1a453c84580910e6905be028816f0cce1984174804082df3424028c7af00360a4c22880510566222447d801905ba119c3b98721202e02440d48cc325be0e6c6344051839605bc149805108a20acc16f87790f320fec0d4c1a908d232d2028c29308f219ec15980e90f1a0b7c0488773204606a423485291992014420287d10b46157c2f885e3075a14341c6908b061a4504187836f039e1524198911b07e906a615984510031001e0d4802b000e12e4015800706b60a4c22682b305be1de43cc858d19611136003847b0d66037423182b30f1a024431192ef075a089c833435b827a0aa430b86c5216607a4477413d8bde0052003c00706b60a9c22682d30d66037409e90b31a12141c2abc82d02c342cc23d82d30d6603742b0413d8aae08440e28107056615a4854878d027a1ddc3bc80910be21d2c3cc858d1b3629f45fa883318be04cc03381608ad342a43bc87990b1a32ba2abc10705661e340488545083a4b721adc007089a155c1ad45618fde0db44654557800e0acc22881070aae15842b3c46715e647d4657456188a20acc45483f70e560ff420387a918d9155e159878d012218746cd85458a8a119c659454585660a4c16f87790f321144858858d080e31c2083c0dd0d6611ec32b81070fde2444209864f22b21e1a179d0b30b6a0b4c1e6911705e511360e5800706ae0d6e226852b06b622a2295c467196102ce05990a486b711441fb938f26a623ac395877906b6335a226c45108f60b4c35982b301ba117c3f783ad06de33148fd878d0be202441e5830f119104a623d86b301ba1fbc1b788cd013604a21abc3cd094a1284179c587057106a63d781a8830711a4149842d05662bdc47588550f1a12bc3ba8407019e1c6c0c1803a835300ac17981a91992072c2e1884306ae42a43bc87990b1a32d21abc357198d05de0bb806c86af11e430e84130cb60eb448883570d3e02ec37883ea85e700ac0d4844d08d20a4c21682a70396170c421852b10aa1144179452b88d20a4c2168cbf0916196c04c809b114911360e58469052610b466042f380aa32fc06081470f6e10ac5fc41ab883a18ba0d4c293035200ac0d5852915fa10b457b41ab835623ac3b8901b05e6015c660405188a20acc0b888eb0f1a1dc43b9875101261c84875936100d600c402841a9852600ac0d485290566113458c861d08a21e3485880911b364de2226c3730b920acc57d845f15f2114416f84b50ee614bc57941a9835206ae66388eb0ef21e642c682b30f1a02442458cb4835323ac3bc87990b1a172402b8579196603f66628407089901460d481ab01fa0142294c46915f9015e48a80568a07113c8fa8ab689fb194c98244b5852a119c16f91fb1aea1dc480d84c90d761b5431e864a89171874963444d900a24446334057856623ac3b88779027a35d480d879900ad10a64888b28877f117c29740578992113c234936f1a7612142f384070c06015c3f5401188ce0ac414a844f00210dfe8c791be86f319a433182e986360ae2131c06305d207240df81cd03a2098c1bc8bc9178a2ae45928a430c4e2f2a1bcc2e906f207340df81c900c62bd465d8b6306fe29fa131cbb505d203c417481c9039a0de41df837905d207340df81c900c62de45548a3b13561af413143d1a22a12843f043bf80c632ec53f8af506ff043404b883e84c704345bb882516da018c5bc84572752088e131822286f30ba40e88cb686eb056476542e985d230ba1a4c41d05af0c0c16b90ae867b0ad485487710ee6407c07682ef01d50c7e15a847e85d32ed4031933319750b5e1b6838d25b618aa15cc38d21160c3444341d783ee075a152c1b3251d0a3e2ee90b2850f3ea47a781571ee109ae7a78e5f02b63ea20fbc1f70692032a0fbc343069e0d4473541e582da09620f1ce7b1ede0cf473741d79cd239e2045c05d018501c67a88fb102b6398a00bc0170115018e0318cf90f5e01c204ec293085901c603181c900e1022e005809c80e3018c0dd8c2f01162ed2028c05100e201fa045c06303960a3c0f18b3100c645f4143808b03ae07dc13581e481170aac35882d308f634241bc817901150a3e14781cb00c50a3e0f18b3122fa0a1c230828f105e018a147c1e3166207940fb825500c60aac0eb90610b56066c0e28fb709fa47a440141e380c6072c0f1428790ce27d20f1cc2f03c60adc0f282b703ee2ed4135c2b7051e10b4211865483ef07dc5ac41e59936219c5e241d799422f2c0eb8b7a83c7078c448806283c707940f18c4718862e4c61189d904d6353461c426b88aa100c055d2c10155078e0f181e504d632845d489f505c21dd438d837f0b0a3242135c26b164a1154993426b83ae2ed20f2cc2f03ca))) (q (q (ReplayFast.packedGroup 6 0x32c202bc3ad20e1005625284a10cf1002e00a80130032002c0038013002a074408d802b100a093c30e8451039203040e687b70692015c50e89ed07363e6a08dc019023600ac1e7844f01821edc23e800e82371ebc50340fd85ce3cb2036c0af139500662288234802b002c0e8800b0392001c009800b002a27fc01587af15e60a8c00c83f700da093c07e8cd3080e1cac63640fd88a232cc14e8171057e1aac3d688011012202c3b3874f05c6075441a928501c9006600c8cae80db0fdc9a9872b0af50066228846b09061edc81182fb19650056005806d03a2004c00c801501fa010415f846b080e046c09e80eb2156244404f886117b904761f880e482371cb41fb844f075a117c12e40fd889e11ac24187b70b8e046a00ac1c90082049c00a840901f900561fb8041100a047449c8813075a188c228872122820244072829d0029049e3d78cc1024e332208ec041100a09a4640921b128900660e4801882374eac5fc88b1009d006602084770b3e046c08e8af710da0064027411d8236010441282bf023a04f62048129880e1434632411d889e11ac0c88483013e1edc146902305f622fa08dc451008211dc2cf8825057e331420481912756027c1468bfc820f041c504406d8016004c003811d03a220940208805023611440948a0305e224440364129808204a448889348253117c297893d2189046e22880410236101c48889ec823b002c009800703a204740e4898e823b04745018041140e281417d850d0812202c0369344824f11443c4411d8082118c2778a03008224f413492ef00da157c2ea8a08823728743c48a24820f16ac50140998c16195c44e82750b660f940d385370d3d013e22882bf08d6064412f8483009e01ec3db90230f5a049a042ca0300db0e6c4f2401da73e00aa009cb21000e004c00581d10056201400e89a700da0264203802b100a2da408384070056093c15180850852077c6a48282820f14345a940858faa0efc396406d96d2113c235848300da1edc151842a80db0724042401d80562014412801d00da07240e68141010a0fdc16b816e810b113c23593ab09062a8459987e70f6d01b60158805003a20945b983fd039a11440a0891a803b20944d689b11352113c06087b720460bec00e401380160744003800b16ce269c3d7806d03921e4c3db8409089e4eac15185bf002501b63d78b68803b07244c14013966a2a844a38b32801745bc003c0f10016001c59e400b81e2002c0038b90801b0b043ff400b8026001c015800b054e072c00681610109003600581cb005623dc10881c501e218740838bd3186a30b452980af07fa163431687b901221c6c6cd80d900ce3052005c02b01e211ec16980dd0236002c0ef8d4d003a01b425480b302520aa431192ef108e3d0c1c8857f034e0e1c7d1817f0a16027c08e800d210e1ee4123871b02560c9a094d2f508be42cc1e881f480db01b4015400b823600ac005847b05a61acc06e90b31a12158417c400b82a2046c015813d01e211f4005811d0f6e003c61a411d8b1a30b2007c45f0e42408c948902903e63852005c45f08f60b4c35980dd0fde04a41b7836d0b5e2334007800b01360c3c0fa86930b0e184426e84bb251216d4289411b81e20d6c08d8893186a30b422780c10f6e408c61887ad1599046e179802a817302bc31d83da810b0b4c06e90b31a124a0428381790935015e811872105424a4436080910abe132a009c7af002500561608af70ffe2be2009c01b000e015c04280f108d2187461a8015185a051c0098bd302362b3200ac45f08a214bc48887b7002a3052009c3fd002502160038057010a03c40e58451186630d440f8acd0f9a004c5e98d4d1859021602b845101e20b0461987ff1861015e0788c3680332bec203850d15b9004e16086ad02e20a742288d2523ce4adc11787b50f6e1f042d686470ae61d9c39086e3093a02140724007800e2c8400381b9000e004c14984510566006410e8bb28033001c009801905260acc5db88fb07361e3432e8b9c8033015c00982b3000e06e4149845108f61acc06e801905ba119c3b9845f03162ecc390902317761fbc80b87d106de02442f89067010f0c3c46640578026001c4448bbc8027001c00981b880a342cc684850705a609e43e38589010d004e003805100ae004c5dc4057800e015c5dd90a90ef21e642c68bb280af014400388931771014600d800700a2015c5dc8bbd0c2a411c9d2818280af0dcc22882b317762ef45d983d900ae12d2028c00700a22ee423c86b101ba1fbc1b684630412196a028c00708be11445dd8bb9177a14342978469173a1edc00ac4070905001e0038015005601442049369066101b61bc8d0880a301b4028806d16d2353416986b308f2037422f87ef06de06a43909023202e02443e885f120ce0c3c472406d91122daa00ac02b000e07a400a82e916ce11ec30e80b9047a1dbc32c824909e2142c25b85c1023a156c03684348173004c04c80b9066334945b0416f87fa05ba174c01508fa04f41ab8b710a562e041fe87910f6e1c8481190170fa2101422f81f3812217c42af838f229e1cd20b7c407169902e63e086fb02dd005600a8b8316e211a415b83fd095d005640281f3013200543db87c120461bec059861d0236117c16582e9080a157c8de81f5017203ba174cb8512b6) (ReplayFast.packedGroup 6 0x4c9c11c8235015600644498c2c81571264055827884fb1f7c3b941ed88f6037435983ad0fde07b41b6836f0976021c7d187871a1a142413e40ab846a102422880aa83ff0ad40ff4279803230ca11ad16f003306fc00c404f80822eca00cc04f046a001c009802b0016167c23b8bb3003226f211ac04f265a013c01582390b3e119423b8d4b1961013e0058279000e004c228804f104a0a0c5d981d1046a16344e087b720460bec13f4283938a08d45e1404f97762ee40e88bb7081226f444a804e84ff07244c2427984fe209413c924d0e52203411c81d1195e1eb441281c915e509fe13c8239005603c492687210f6e1d84094c44f0df232c4094848284f308e413c8825196509e60788a0708d6352c6624275859a43d40a0876f222e16cc29f910d0511099677e8ec507ae3bb203bd33f021a099403b423d86120daa0e0c6d71a1101468578303083a0db42238d0c802308e413a8051089e010400881c3002608d41414011847209d41fe846700a2113c24187b70f6a407c13c804100560f3c23e801126fe26d411e800e80a309e4028823904ea01044e2804108a20e8411a8b970382004a13cc23904ea09e4020827f051a07445cc428d847209d4227804100fa0a0e0e889b684ff0ff4233844f09061ed480f804126fe17dc4e34279847209d40208279003a27141d58bce84f308e413a804104f226dc1d58b9884f308e413a804107fa0e8417b89c684eb08e4138c1c3000d0146015939f00a245ba11ed0f52422196411e85b3237a111c8ba831a83d307a46184269935a26c454c89a482e3191c0b840bb805a02ea05cc4030171091e151829680ef0a7403b422fa74a08ba0fbc3f703ed08fe00087f083e70ad40f9423d895608fa005c1eb0015054e21788b480a7054c029422f883621ba083c107134d08760868f50816b11ac05a8482843704347af42118aea0c2a104c7fb10f507fe15989b083eb15b465541f385860afc5a441e9873630520eacb55085a323a0dbc91d183d06461588b8882ff35bc660417b8a2a178a0b8c83d1a8d051e15d842a828b27445128d47142104f64718af0827322b4352412b88d624f2070c0e102f504964918c2a823b051445940e789ea408c81485e720461aac1508e1520521b8c3b384c90a9e039a059c18702b90106020847d0165046e22782a10239031e1dc838c816702cc07b40bb809605543e18138816707ac0df800a813712842518480808307ac00581bb0081015e20e92ce808301040f581c30015010601581eb0016010430e82cf01ba026c02b86b3100a42cc3bf81af22420f249bb86772115015e0f5800b059e010430e80570136092406381bd01e206e4092862b0176461c40280b3037a04ac7828ebb02fe2232059c19101660fe40ea40bb81361ebc0f5800b0082015c30e8249024a18ac078869f23b606f408d80ba8257101c1fe8c5e817706440ea83f901763dba092c1eb0016010402b81b9049206f407883f70d3a107440280b3023706f40928170816720840c88483028e075204dc1eb001601040de805701e21874167809b018e02cc1c382a510c6201430e83f714ea046c1c983bb0425046e1c68693242e0244726882110a2120c6ea80b5a3d61eda059c0410c3a218c0f5800b059e010430e80570136031c0de841d023604f48c380b5042649ac1dd838c813702cc187809b0d25046e0f5800b059e010430e8057018e06f422f87af02361a8400a812b042644b41dd81b70a1e19e441d838c818f117c187809b018e4ba41e541d594aa2a3c20382f68323064453241b988d21eaa059c1df016643a424b411b823606e202bc41300ae05ba0dcd0510d4106a619d8fda828f1f0437d82e11492051c52f41919496051c5364183886247c20bfc1a3225e06cc1f98fdd05fa400a0b8c01f225e05c2092c1bb0726049490b838c82e3068c00f81b302e2388c751815b1d7905c60bf8e8d1c6e39dc73f81711d2505fe0bf8fe51e16402c7fa833b05f905fe0ad8ed51eba3d6c7b5817186720bf2092c1bb059e03740fc81ff072604948878599071905be16792e511c9058644f8e62827b09fc1388127a6ba449208dc4ff0bb6472c82885bd0d460d7c80840bb87362a0205ac535239614140db404183d6002c0e1802b00820f3c0f5800b059e037423e80b5216634241c381af0b76126c15482a3054e06f489180ba816b07ac00581bd00820f3c0f5800b059e037423e80b501de10bc21d843d023640c4972838f07160e943d790a5215e0c3c33b93530842152c01290031d763a147f58f611ffa01148d1411b879e07ac005867303760e3c1c584df0f5e42bc2cc811b0956085a05ac041079e07ac005847d0f5e049c0dd92e5086a026c18780b508424242093c041079e07ac00581bf04ae06ec3d7847d017702d49a984211f4d02d605d80b482370f3c23e935308423cec7ee83d72009010607881eb0016070c3d781270082046a05dc05d060642bc1c6906f06da12842cc40b5860642bc1c6836d1076166425084d5060901060f5800b059e037423c8041255202ec05a92e511ca015c0f5800b008206ec1f081bd027a00dc3f7845f03ea026c187836d25b6419a09ec307071a4b341b241278f5e07ac005812708a206ec6598c2d195e086c5794127870e342485985b900820f8c1f386250975046e6168cb51112)) (q (ReplayFast.packedGroup 6 0xc6c93584d506924a1a18dc07104fd0a7614e81d103b215b4031830a853b0a740e881d8853b072403180f1064e0c2c18d829d0f5a474c28e880100e6024c00443d98fc638521e8c4a125950f1e71d8f2901a63c420fac047009a3bda09ec13d078e15bc0fa43c78c7232921e1c8c7131a15b44fd43ab92ba27da167c2cf0eaa0a5a076c2a1104614748e988010062407c07f80eb122e03b21d2c46f06790e8e0eb813305f50e86238833c873f13dc0268318823b0b24336811c800f001c89d439d800e4c520f8c00703e1098e003826280c7001c031439b800e0e72118c007046104b6003812c8723001c771437f800e44721b7c00726210d6e0038b3086af001c8b44345800e250a198c00710ed0c9e0038aa88637001c4d5430b800e2de2184c007073d0c160038c9e85fb001c64342fb800e2f5a17cc00715fd0bde0038cac85e7001c61c42f1800e3332175c007199d0ba60038c44859f001c61142bb800e310a152c00716190a6e0038992852f001c568428d800e2c2a141c007151109fe0038a3a84fb001c5174279800e295a13ac007152909c60038a9684c3001c539425f800e2a4a125c007074508e60038cba846b001c65b41f7800e24820f6c00714fd07a60038b5883b7001c5b641d9800e2dd20ebc007168106e60038a00834b001c65c4191800e285a0c2c007188d05fe0038ca082cf001c6714139800e3382095c00716f504a60038b0e823f001c63c411b800e318208bc2c308e20774409872d0da603ac087c629023d039e22e848e81970a4c8ad40c182ce4bf492c40bf883e17ea05ac00715e9029e0038bf6810b29a4379892a80fb46f436d4041822e261a015c02b1ab23eb2015c5f10f7a35647d7401d83ae07dc00e80cb068e3f3200ec3531f89006e29090c28033001c6174013800e1812008c56d0ad62b2a006ccbd000f0104006801301e20064003801308a200ac008801b172a02fc22f8bcd068a2efc6a6852f171a1dcc809401b8032001c17580111721001e00980f100222eec00c8011000e2e4415b8889177223cc3c640078022001c1fe8bb2800f006423480070376006c228801109061f0437d895b1721006e0088ab6803300440ed4013803a00444de801107422e42008c00703860044228802b00260fdc003801907fa101c92680970e4246343db85f108be1cac00d83ad078e0f0c01f816f02561214042807d0236318a03ec01918d1006e926829908a200646398c6d0a220fc460b80f113cd0046008924d0e421dcc00d9319000e06fc61a401b80323322008c007037e006c2288715000e00ac228801b08d2004c40f81c30c2a08e492684070e421edc242801125a207a200dc013005611441fe8407264e00644388c1d0ce23102009c01300360064228924d0e421dcc3db848317fe2a4403e80f1025501f600c810e8037006c009c4690025002680f86ad058649dc97880ff001100760df800680370a642288019249a025c39080b50f6e120c00d8d4d1411006e00c81b880271144374401183b2305a006c1c3000d002e20e8138800f004c00580070022006c0068b3c8023029c006c00b01e20074006800b000e004400dc27d263100464a68019003600442348d1b0812101c6168c33182a23b42868c34803b002c078800d0016001c1608451249a195438f88d30f15004e078800a801b002c078800b000e064413e826080170064015807d0016004c4d9846908a249346a58721135e1dcc3db8565090626841fb8937265a1cac4d8400b80fa002c4de807d001a0a84060802b01ce00440c2844f08d24bec39087290f6e20342418129035624ca006c0c108d201f4005802b02fe2714228800d136e222414989c3085a4e944e0400d803a4cb44e0800d138505fe03e801902fe275c13e856482ff01f401580e7273e281a073c0c1058201f400c810707d21e12060c07d0032282203ec02b00fa004c06082c301ce113c14d8a67012e02d45b084070a1a2d2a073c07d002611ac1d08d4b167a2d9c9968b68818301f4053c01916d501f6235800b00560afc0bf844f03da0a8403e80a7176614345ce8407016a479c24193ab256e097c04987b50f6e069407340a783da05fc235844f00fa0e8415086ab057e00ac92680971a961c7c3909111016a407c80d87b7014e0fdc2039277243204a43958bdd034a030460a41ed82fe002c0158019177a0a842278019249a025c39480b5101a0fdc203862f18d1076e00c8bbc82ff002c01581db02fe0e840f681d1186907b61d0846b273e4e945c88d4b186505fe235800b03da05fc1f48bba83db0e8422882bf03da2e445db932d0b56249c5dc41ed874211ac9268d4b0e3e406c90d8cbf265a30c20edc019199211ac0058019074230dc9968019177a352c6634191803230da0c2c44f08d20612060c24b058a0dfa055c5ab03b500660208018809f196413a4019803202ac1388019038602ac11a4019808202ac5db81ed003202ac13f804f032209e2027c01903da02ac228827f051a0a0c6a6804f01821edc81182fb156d0a360558bba85070e844de427f837609fa0f6c0ab176e09fc01583d3003202ac1d08283137a0e6c5dc8b9d08a2286c2338bb3082207b2141c02b07a602ac48c4019803202ac5c8427f8156002c0038235846a26f213cc503177508d61d080ab0032002c5c840ab88a2) (ReplayFast.packedGroup 6 0x7d41cf42159d960d5c76741f78052131c3d9873b0e7a000c8d541f5a19e0c220f1d127226233bc2848887071d06a60d48e331db6055476841a98352389c0ab8e248353056c1ba419f833e38c41a98f00833f0d441a78e3282eb38bc77d83551df1042676c8efb1d8a3bf4263819e81bf00dc19c8e8080f30d9c43a406599d2142c2e08559071d00ae1b9807d01e6072c0e281bb0392060406f854b005638440328a63022a01e40ba810902f338bc19c8e328213042473d8e211c8a0cdc45b8e8109a20ee4745410986723d740848e1c82eb39cc70d8e2d0212390a03cc11500f2037402e835307ca0ee47ab8ef1116e13447f140dd9eba3f5477681091d6101e603c833b06823bea03cc0790676298a03ccf5d07523adc45b84d309a2298c7e38ff1077201fa032ce110a960dcc0c080651eba0374016815b1d6e3e647ea8efb00d6454493c80791fe63ccc38390bf06390376098854b1cf603742938525197d019670881310a9601940ba8e2922a249e425381791c6638b419c80dc82f3056c7848ec71de20f5c19d8c5e82eb05d470881310a960dcc0c08179005a056c0d48eb31b923e4c6e38fe100d6096412b8229045601e4153828b0e1a06543ed84cd1fbd06a62a5833b0282319463184f709f221f48a8900882f305e406e83391d1905e67398e750b9e46e406e4175a26233a428582b881bb319460a8c6305c2148c06e40659c22152c0328e431c4a391419c82310a463192032ce110a960dcc0c08ed51eb60cec0fb814113ca318c5a5879d0a32019403d870900f23a820a0c04722e607da015c1cb038a01f406f854b003e00aa08ccf5d1ef24cc4727403780fe01741a783371ce500ae0e581c500fa037c22d81c9005646f41c68a63006e096412b848f07720eec12d405d86a60d440d440378a9600da015c1cb038a01f406f854b06e607240c0819d14c600ac14090bd1a3e01746e183b90776085412c8118805707240e581c500fa037c531854b0056050412b80368283077c12c80379f363ec41a98e62805707240e58595038a01f406f8037033a06542af80f303760a2c157802b059a294c54082e10ee200e480d897f07ce28f2015c19d0392072c0e2807d01be00dc0ca828b037603cc531854b00560b5408a8475061e0e1411387ef0762031403082fe81bf106418183710c5500ae0ce819500fa03cc0e581c503760724531854b006e0a2c16a802b070a007420783e0805701f40dd81c901e606740ca81cb0b2a00dc14582d508ea0abc0e2854b04ae160c2c9845b20ca4e3425883b708960ed4015840514b628b454e405d8b06164c1b981cb038a07240c0828104f6037c22490bd215e1fd418782ff00ba095c08c405d80ba090c19191da823334f46938d97021235aa06ec5ff0eed01fe0f18f6f06aa0cfc7ea407d80fe098c15381cb03760e7408c8de501ba05040ef82cd110246ec0ca928100f9050673f8eb900523bfc035818106e601e4386873d1bca098c0f581c5037647a47cd81751eba0ddc0894119823238dc74d8d410376072c893807f04c607140e4818107da050476a81751dc9050677b833b03ea00a40f581410e7246920a0c15502b63b8478591e90282459a0bac263039220e416980f68233072c0dd9131224e01fc13182a7038a072406e837307da046473b8235003207b417087770e9605d414485c11cae13fc3b4835682eb05e42a981a11d22042c2e8816281bb06ec0e5912700fe098c1538063039210d48ab80dd05a63e948dd8e0711720bf208cc04704c607ac0e281c903020dcc0ba833b03ee00640f683570f3a1e6c17080650e7e42fc3bb870b06321d2c0af8491023105d60e4807f07da03dc6e8807f0d66098c0e581bb1a120b4c261850702ea381c7ca43ed838203da1cec07f03920fb203fc1c900fe03da0fbc33b061101fe0e4801901d206ec0e580630b860e747878e93008e3b04014806b001b07dc11c800d00fe115c299871301261b9221ac01905ca001c14a82d90ee6408c11a8a9905f910be1fb841f082a00ec02a80670152439468b40bf817e4ab41be442ba24e10a68b380bf2391102692888e0880f13048f4425b854e096a202c09714890ff62708e5887c7095c4408258836309b48f1411587c622bc0d8811487f711c482643f9883241fa1facbeb019627221f8c2b512d90fa641188012036275c59e921b186d0f9e90d8cc8813b29945278a6d12e628d4237809c87b30e5c2b583d887cb388419d8eb2874b23c44f58c7f18de0e945a743e3915e0f8c1a3832f1ce50f8e735833b1f810f866ad916106f90f6e1ce85c320150e2e806900b0ba23fe21b8c123211a0daa142c28506e10c9e4f989f91a8a27f2060c457056e04dc0b287730be2408c06086a886370adc91442e580c608e214ec56d0a3909ae12886a683d303cc08d40ed8ad603b20a3caf7028e07642068b05052607a4079899883d30764206846d085a2aac15b9283158e077c12482c9237e1dea0ecc0630549051e0ec81e9131e0a5415b82df0492077c3b881470ee507a614a87e90d76191c56041d981e602d20c6c52310ba0b820a5c1bf039a0b9417381c9064e0a7409581d104c6018c0ec814b02160e4c0c681e9071a481c96986dd0aaa10bc1c5414b83b20c9c031830b0ada09fc18d826b146214140a58141048d0c6e031859d07a2)))) (q (q (q (ReplayFast.packedGroup 6 0xa4c22c841b0d5e133c2328033885a2892013c027056a0ac41c184c5133d009e17087710ee6407c8118a9904d2345c35b8b728003000451b885314f225d419e84650d5d0006149841702160b643bb874b006600040af803b0266009c26286af08ca075201dc293082e0b643b9902304d2456c35b8b56804f1adc1fa4001800214540ac80270ba2172c7cd8f7f1bca101c1c540278002009c7fb85cf1f123ed4203900c80673b340b1402f800a01f420d807d01e606640e4819b00be30d400181bb08b2133c1f48c1e800b01f407981990392066c02f8003038a06ec002802f0066294461a856b20023a44069851c80670b843b88773203e1c8401981ff12fe29e44338d170c9a22e45238a8d012208148134033a0462a644ba841703ba2122017c00500fa03cc0cc81c90336017c00181cb037600bc0198c350076116435b848f09d6236c80183e90806308201dc07d0392066c0c98003038a11d4247843707c622e460f40338bf6042c29182e10eee1d2c0b18771203e0f142e1838308ca11cc01980eb1a2e034402a90028067170c4ff81070806400a017c07d01e607240dd86b718660b841ca8771203e2814015cd171961001603e800307f2123407981990392066c02f8193039607140dd818108321adc2a5800504b2081410181f904ae0f2c222823f110208b41a6809d004a148c1d28c1a804b3cf474680cd1e4100162a58005069a22e45304005869a001445c8c12800b44a41d24003805e001403e845b0006066c1c7836d089211040e2838d230646f40cc8193000205dc07981cb0376072424786b7005600942f5883903f20f8c12b85c3045a1304047908300c20d6401d838b18c500960cd838f06da11248c18193004a170c03292811102230c06281611506082c33e402586e6089c4618ee51c22398c7cd8fb7004a3e52017c07d08b6000c0cd91bd071a072c0e286970a960d7c24740058006066c1c684e7038a460c03e80f3039606ec0e48181065a12e4002802f0a9602fc089402f88b6066c1c7836d032600ac22d8a81005e3a348038ff5067617347f281e3201500be5408521150500160e2800303360e348c184b900fa116c1c7836d237a064c1b980f3039606ec0e4802f00560014019840f1e1605a429385251892032c6684033833e05d2017c32d0882139c079854b02761fd405f81110d0e106c1f593770122019c017810711b6015420088d6805f3a0c73e83371ce90016224802b000a0f8c0338e62800b170c0338e7f1d263a4474685d1000900ae22484e723061a1c20d9377099e080c0fe86a506ba0b52001c07d08b60dcc07981cb038a06ec0e48181005633e4001802f006601a40268a810b8603ec002810904620d4c73a8e491c22055c0824005820e236c4948b651982330c125829300f6115c23885330f36138c04a800481f7170c08c81971c22041c03f81f3085d01a603480fb0a4a019c74641099eca3a240aa833b020a38447f040fb8212294a034c45b009b106c2674033805e01f401580f3039607140dd81c90066298c631804d08ea131443a801e809b279460a8b4b0b8a31a2019c41f0f1d00be001807d005633e40e581c5037607240c0806901ba0dcc0798111006601341be802f01f6044e5298a81021325dc51c8a85150e215c1d040fb86fa03ec08381f30211012e2a3926b0095042621783f281f703ec7ae8e4906763d6207dc0fb1cea39f419b8e830d3a398207dc1551eea0cec7be402f805e298a06ec42b0b8500be1be803b005d01362828d5f0a8e012e26c838c805f013402581551eea3df40178f8a8097012c73a404d9c9201347ac4069805614d4028404d9eba0d5c0128f46809739541ab8e7c805f13e40a0402589ee0502001c07d0056116c0e581c50376000c01287f50066419420f802d8876123a012c1c9037607140e5807d0056000c22d8181004a0e348328593087602fc0168691091d00b61c69113005e107c6af802d1c5e38b471a8e2b065e00ea016c373005900be1c6911306e60d8c6af804b005b00bc016404b9c5e38d47158e31068600ea012ce370376072c0e2807d00560724079800309b202fc2e1884302ee116c1b9818100d2037420f8535060e22b42f2804b0ca619448e382d5018a123c03091bd004a06540ce81e68097170c33d802d238e423c0a68219008a44ac0258ef51de63bbc76183d500a9012e2e1804b1e1a127c764404b89ee01540258264805b013401682151eb9013676c8edf1dae13e4026804ba2e60c22016c02d02aa03ec02587010dfe294c39f87412176044c24884d10532025c104914a81bb170c53185470076141433740bf885202fa034cef706763bfa017c32d06e60e346af802f06760cd4774402f9d9e3b5c776802f1dcd00ce3fa91970719000e1b9818100663d747178e991df600b40ad84c70e7642ec001873d048201a419681750682105406e91b723b63844084403388b60dcc0c080331c2201940a181791c6638d42e78c63083e0da20bcc179035207d478341a9809a06a40ad8ed30b9e0e6a0d4c4fb1da905e67788ecf1d2e056c0fb414382860d4c19d8ef0828705e47164033806638dc1a98f0a806706a41b981811daa00cc7138edb03ee3a52019c1a90cf606040198373030200b40a180fb0e021cfc3d98eeb044f0c0c53140339c4a38640198e3283eb) (ReplayFast.packedGroup 6 0x46c4f28c671a2e00ec62f407980fa01e403d407d8d6e046a03dc07b00fa006c632811b23be03cc4c5829126121adc4f3407d82361adc03c811b01e601f44f6883113ce144423689b900422f74124841b018101f6632807d13da20444f3407d98ca4abc63888e9006101ee08d807b18ca35146368473026e1dc420783ad1aae03cc4f4407b80fa31ec08d803b00f603cc636830113d101f614a81e913d201f48ad8c6c80fb07a44f48117023500e61c6800f061a0f32010c2b7052a13cc01c816505da0c6c01092d880f710345ce40798526456c62f4071a2b62e7a035c00115cd01966398065183a047c065853080cb03d408f4031852a0adc16e877120364864238901f1bb2138c3b990230e424a4470a902919fa13242f980310c020294050806b0c62153c375404d88360f22017c4311515006e35c806505ca477c20680f30076031403880f5039e094c017812f003600bc35c806505ca103407a81cf04a60f043b5822e8037006c35c806505ca00ec8ef840d009a0f1a017c0710d720194172840d01ea073c129869b007600bc11740718d72106c172406580ca018a036c9e518ce011c631406995664cfc5cd406588360cca023c31f15b900a635a8001131500862f3854f0c8a1f62009c2cf05d10036000823505ca00342a6862900c2004c22b80a70042061409c812906de0b6c8fb87730eea157c2ba86f502fe0eb422f838d04ba0c3c1fb816f0d121f940bd402180c20af400c84570c520b6c8fd91f70ee21dcc2f8855f20361c8436885a3016a15d494882fd01220eb428691410bc6073c2a4400d846a0084023823501d2073c12b8ee51d56398c03580290019011e17d81850c6a0aea006ce63008e0b9435c800c8027004c339802180423ef2030c295053e0a5a02ec45306de47dc0418575025101562388492806f01fc01b805d01be39c2026c6f3009302a4036403f84ea09f43aa8260805f14f41b086a70ff24e1a015c3a7007e409a00dcf4b1e46034472040098012075c160818480130adc159812a800b163c38140038006000405a400380061ad4172400381e20062000c009039201f407989d7001207240158c35005e000c0dd8181000a00240e48003183e00240e4802b005e01f40248001039607140dd845908ea30d42478419009a296c527801b07b101362a5801f80e2007c12b91511a7d012600481c9005630d4017800300fa03cc0dd81810afa0124002c1f3186e001446080271675001615083fb000901264ea84590836133c1f4402b80fa47bc015403b88e61054073402b80fa00240178001000603cc0e581c50376072452989d700562cec5a284550d6e1ebc59f81ef163900ae61989d705561174291802b0f5e096401d85a311aa11d41be86c700f24594726403b8a460afc024803b0abe06c42198c3680932e3c04b933d0d6e308201dcb9108aa35b496b8724805716ac90d823b203a20542af86f50d964bbc2f8861f04b21a2c0688e5d22ce3982004c02f000601f407981cb038a06ec149800908ba0aac024802b00760b648ad87750dea013421f89f90a46100c1cc404d80920a4c16c87750dea1ddc37b87730e42456c1558455044a19543d7843f1386148c1108403038e1a2441489c680770124065897508aa19543d7896e805700ac01d86b714e100ee02484550caa1ebc35b8a40805700ac02686b70075013635b89f280930abc2198382807711543ca86550f5e26fa015c2ab00761adc15a84550caa117421f802b07ee1b1c3d785f1031a2f02015c69b087e0a4c92e87730e4208943bb86f70ee2407c15a802b00aa071a01dc2ab0d6e11745ab843f0b8a325464c869b0d8e0fdc2f8818c80130a4c0178001000601f407981bb0012115c17093270ee61c8481192911046024420b804d137607748ad8ba68013000c6468003039206ec0e281cb00fa03cc000802f001203cc5034009852607fc16c87730e4219340498095044a1dc48ad803b0012171435b8cda801300245c2403b807607fc149915b08aa1954359847500ca018433d845919662eec36483ad054e095c14281a1081e0eb40a480492289018623a806100f2121c1be4065a24e03748ab81b100e2007c8a891b480c31adc66b403b80be2a1422b9327115628fc01d8a2c80bf0acc1f8402f8396072461880030396322422a802f00fa03cc0dd81350caa1ebc5db402f8006072c644800100fa03cc0dd81c9005e276c50e81350526114c2798bb705b21dcc390864d00770244026402f839223d40e581c9037601f40798003005e0afc64484550caa2edc149800105be1dc43b9901f0e4241643268091009a00ec669404d854e47ec29d85f1120d00ee0ee8cc0805f26b45a18b7d056a0a4c16c915b0ee607745b74001800601f407981cb037607240cd8001191200bc4d68b43056a0a4c22a865505b22edc8ad877316de116497783ad081e09745be402f8006072c0008199033601f407981c503760724618805f005e00ec50e402f826a00bc6448453026a0a5416c877308b2123c21c825c805f0fe4501802f00770a4c8ad86b719a500be20d86b70832152c8428771203e41641a68c6c804f16ac90d901d23ba0bbc409400588e21ab407640018332064c0cd800300fa03cc0e581c5037607240c0805f000a00bc0008027056622ac01d85c508b2106c2678cc88077)) (q (ReplayFast.packedGroup 6 0x660648a051a8a1adc4ff400f80d20b24058800f1411004e20c862a801f0a4c00182b524ba1dc480f8d170d620aa407082c9016232d40078623005602da007c11d25de188c1d98004801b2bf414982b705be1dc44c7901b203e345c97886d3021e2bca004c07b0019001e29d91fb0abe17c4265400380c608e400481cd003200240e78235000606f40038001039a11fc001829703b2001c04c400d817e1762004c021000200740e881c3004e003c17e800925f20e1c684800d006a08dc0318257002500d6006823700c608cc009c03f00260b843b9852d07f900360318c35061618641524009803a003c17e81c303a217240318001001a019c0048457006a00e429d8575051a04a46a282f880730aec17991e5030900d603088131036408c37d87b105b60a5a007c01d03a217240318001001e09d413c825f00c200d4006827126120a0a01ac45f25f20a3c1c38d09229e0e348aa832b010e108401b400f803a074400792f9051e0e1c684838d06f208dc12b8052801f00740e181d10b9200340d2800900c60bdc01a8c35030a47940078812806b0bdc004806305260b6c9848773001e059a006c479001a02f416580ee804f008407c801d803a052c036401d8346024c17381a3003a024c11a8003009e009c11a80030346024c00e804f03da230c0a48389082204b41ed4027875a00041318093003a018c8e3854b082200e41638477218e136c31284d5007e0dfc518401d84c6024c1518235000600041238245058a0784013801d006a4a2c0458046806b098c04980010546091401382471c22011a00ec09304c6091c023801d07be384417a402783be0e4c8bb91788043098c0008021012a009c151824f0c3a104c01c81df0cbe049c01a4039829607440df8149007207c47b94039846a000c0dc81ed043e029a013c021012a000407b806900120b94030801905b61dcc17283bf016a1d5417e40218072009c01082350006013e1c880c501f9009e01082350006098c03180010072052c15181df0492187447f820f092a042c32c802705e2059c0558190804f21e41988129004e0a6a01cc06d0043098c00081d10386008407b801900c60b2c124804f001208e414982df0eea1c6c3bb874b0ee61c8430e824908ae14ec948855f0122084c085839307924bb41fb841d007e01940ae929f01b100860e880f7015e074400082e500c2070c0538021013e0e1c01c8283010609c201cc05d05ed008600081d105ca01840e1835b05b61dcc811802104fa09fc14188a30106385413082710abe00e2010c00103a20b9403081c306b60b6c3b887630ea2041402e82f9068a076c175888b0cd61b3c010405d86b60b6c3bb874b0ee6408c39082e50106017409481f102fe115c70a81ab2716019405940af8386074413c82fb05e60e8c0578171030a04160e192f91a1205440e08037008e1a5402940fb8bba19da078cf3101163f4a076c58f09ca1b0a075c4d720a5005600a868f221212fc2cd84b30cf100a6205802881d30d1c01440e7880200a206fc3ff0051037619d8028819f0c5401440cd86a600a2060c527005102fe290802880fb118403e40b187ba018a052c45704b9028634d83f705c21dd437a80a1083200a2050c5210efa1a2c31485f1236a027613691ec812b0254919827b246a048423b86570a3e116425383ad224e102204ac09504c5026623f80b480db01b411a40959126025441280f6812b11dc32b84c5082a224c04a8153091d025632b8825082a48d404c923304ee09b4049825104d605ac10640938002074a047c3c3075501fe1e3884d019e034471c407d8c1a37ca00ec01d06d600a203dc397005101c624783bd0d8d01b600180f680d303cc00181c30469019e0b382e9054a0c1415b933e80cb019c014403786d200dc014404786ca0454014403b86f234fa014c03b0052305201dc0f5023500a6023806918aa019403d807d02361a6c67c829308ea00ec0f485c90052103c03680711316038c5ee84a91a7e0d9c2618507057101c603e811b00f61a6c20783f711ae317a036c1e900e226e2034c097173a01963d7807c808f0a4c03e803b03d200041c0898b056a0b7c3b987210c9a025c3d78ab2807700ec08d804700d21d5c0324069808e15f408d404798ca046c03e807f00da1adc079829305b21dc480f804718da345c4f4404782361ebc8ef818b04e62f7402380e300d101fe08d845d00760194239840f091d01f6000903d00fa046c07986b713ca203c62f407d823603cc35b89ed22b631c2036c2b30052046c15a80f31345011e08d91df01e6262c3d786b7156602c456f402980fa011c014807f063e01ec168811b0ffa00a40748047052206048ad808f17ba038c03683dd1739023e8568c7101aa315a03fc11b00f61ff4631407d80520ad499f804680f700ec634406b800a0ae2014c03b005214c408d4029808e046c23a87fd05a207a44f4802913da11741ee86db137218a41c089e307a6319434d83f70e92038c2f8851b17b9011e01d806b05a2046c023843315b9011e023800115c9011e08d87fd008e0004571404783d20004023898a80f306b47ce403b8076000456e403b83d20adc08d92bd0ee2406c01d8c6523ca01e44f28c5f08e6210203cc2b7257a1dc480d803b18ca479408d840f18bd00ee03c81e9056e11fc95e8771203e) (ReplayFast.packedGroup 6 0xa4c00a806f00e60b843b987211aca1dd438d915b00ba4c2420183cf0006008c9ba80d701b6109c04f80a3015a005c4258a1f13fa271c37780250832226418190650c5601f491d832109ba43c2012c7750dea100c015805d10961ddc03280bf130204040de85f51366169c0b985630aa1005e33d80210006009434d84190066005c23a845d0d3601c47cd83bb21e60794025403388ea117406680e90d3601c41dd83bd04da3f442a186c2804b00840018f1b1e3e079420c8025019a3c72011c05d012e26f200ac2e10ee61c846b287710f46456c02e9309097a4e2c2118425017200542af92ef00f226ea00ac3ef0f5e271c4dd89b501aa2672005c0870006106c01a80330046021c00a800b00ba00840008039019216740f580a908de0f3c701803f1c7e35840698f2b1e2a09441248203040e08040fd80931e4a3d040d681a309a23c9c05d815509264e4201fc043019216747da4035879e021c02e8015001602a40648023006600d402180010b3a3e7c01cc0330046021c00a80c900160f3c0008011027a4dfc0a3901f0ee2256a01ac0010b3a3a747988f3706f604f464485cd203900ce0438015001602a41e7805d0002000c20d861d011a00e418180e700660c4c045939901e238f40668f3480670c0c073841b0c3a023406483cf006a00cc06280430186016c10c84fd008a00fc0208e791fd23ddc7e98ef91d6a019404040419f22033c06e8e311ca23a0c09f8e1e807f03ec27f82b880673cbc79880dd1c79008e04c8086802b008c00580010042021c00a8033101e02a4237809903e6236c80e8037923e00fa011c0010042002c00a80330542456c0438099037a0004010800b002a00cc054846f006e02a4237802100020b0c011872d2046247c5db87ad156100de01f8a5f15b2043422b8223123d005600580870042000401b8041002a0014011872d0e4206da002c1bd0042001400140158006021c20d861500821b3401b83cf001602a4010809311b6170c00a80e709da3ce2020c087013200dc0108c36807f008404c8b98806f032c0054033986a2af48ad400b810e0f3c02e80030016032401e80570066024422c861d013234dc1d88037007e092417085a10ee2406c0a2805d0002115c29d855f0306023a01bc05d04a2084c0b5807f011600da019c0010042375402e804d00820ac416c87730e424a444a980328083013402e8001008206f4028404d800200846ea805d01320b843b987210c9a4a444fd8a25012a0adc073804c8083000402e800300661c843b98040806700040108dd500ba4a440728a1d1362108c04c803280af106c0014041808226644e8895b098a2892020d35f0a3a0104262938880a325fc4bd829d12d500fe00080910c3a44f201ec021005b01744eb400b810e0f3c02e80210002000c20d8099013600f4044800b01ce00b49508dd5007e019402889db131226dc61a856d043501460288097138e2edc4e28985056e11fa028c0db0e321c6c390877525220b6415b8a24807f25c44b7933312fd00b61e7809b0112002c01080930006106c000802d00a20f44002c03f000a094a028d26b042e00da026c06511bd00b6001841b08b20004188859c8017000c20d805d00420004016800b0c2a4a84017855f00ae275c4c7818f13e100b629c823c8017000c20d8001007a01740058609005a111c2cc88ad009a0c0c047936720d6040c4bb404d8006106c091402d8006106c22c84ab00a20084049817d0002000c2ce802c8017000401080030836024c22c804d0606002c2ce817d005b00b42ae404d8006106c02680172475002e001841b0002166487b80210132017405388ad00160d7434f400b915a023c01e82530016216c05540a780020174001841b21ee023c01e8021095a13f41d782530696005c0a780a681570a1c4bb40a7946225da044c003014e026c04c841b0002413c0448615254200bc02b91188113026482780030042024c0d981af036a106c000803d08b2017415687e10692023c701848f087a0a2c4bb841b005e28c40818699161202241a540a7813602641e79161239600d4001409b813606f404c85c3037a0264001841b079e017400080a72636167404781071ffe3a3c7d980d1049a031479f40a781ce029c0de805d020d029e7d08e831fd205b40668ffa813706f404c8003083611641e7805d0c2a0054247802f09d60d2c08380170135005630a80030132106c00085412636476434f824d0029026e1e780e7064a3e840b68034813315f40014087810e017450240958002000c20c82d6810f032c041c021186501e60019109018e018a036c58f061a03b430f874509d101a6579831f1965019e65a921b16c1018e001845b237a123a030ca2715a6099c56a405d81e6000a029d3091965009e70a88090dee009c61940118042000461a801115a615b41088c8880330064743404f817e037c344400f8052003a025c329008d001692a80c9254210fc20d861509da13f42bf826f000a0d74387403f8036106c30a86a30d522c242808303009500e622f88d8806b106c01b402b8a2e18dc3444027817e174a010c0f5000500760488d36803339ec1bd8e20801f0304344400d8002000c03482c90162003404d82a90d62077c007895b0ee2407c80d801925e21b4c90c809f0c52168c38780790c1e069c2228317104d))) (q (q (ReplayFast.packedGroup 5 0x11d422c8885091e039c032885f002a007416c87750e36036402483670bbe011c1fc801e803b0acc20b87551305005623a83cf110a019401d80c504ae012471d40138016004414a915b003200240e181cf00060f3c02e80010706005422b933f23f64e1429d83270be2157c0c38013071a01941c98e4a802f25f498489808023007400c800b0012070c02e8293002e0e0c16c8771004a406c00840258012002c000805d003200540e18383079e4cfc19380238b1201e200bc00b003a006400481c300ba000400b8395132e288499f818b13f1005e011801d00ba281c00582930016002400181c300ba000400b8455004a260c15986550f5e2612012c18f267e01dc2af82b320c6267200bc003001211d40c584030016070c02e841705b21dd438d888504e6122400b4023803a002c00481c3039e0174000805f12fe25ac99f818b12e90076065800a8033002400d800b00ba0a4c8ad8a0700160a4c00180090386017422c86af0836026421c838305b202943b94015932e35144cd4011944a4814510400b807a002c957800b0cf6000c01e846f0012070c0e780210022106400a8475003a345c82c90ab055e20745938b39236a1b7403284c306f2177c00c8b3a803b002400184190016100c01e80a9039e0084397871b002e294a00ac403015207cc52f8da700ca4392008c00308b200842478475186d002e0018459007a02a423780090386008400580110036026420d8c3503e600bc888801d006d0046004803d08de02a4005800308b2070c0e7802114b62d14628905908ea1cbc24788850e360fdc00b400b8586000c22c80210106006c20d8c35005e247c88880911a6e2e42004c00b00123514957803c8013002401e80090022000400a805d140e1ad44c7401180ba280a004c0cb004230c4004802100022b340108015186a1eb4400901f20b22cf2004c015004230d4054846f0016100c00081bd0012004456c8a5f0f5a201c38d8095002f019406c4011802a008461a8001002215b45664011800611d400a8021186a002c33d8e15100e025437a80270b46424c314804e801306f40108c350002000c2ce80111c2a2004405901f05c642ac0928c1f08ea385440582e310121bdc33d875500122afc03084190b463cdc43f8f9e802b008400580150046005c9578c368047005c054846f002a002c02e802100061a6c22e84030cf60f3c3d78419004a34fc31486630cd201640358023176d009612a8442804702fc201867b0c5203ac02c8ff500f62e3a00bc021005a0056005800105264c248ad8403079e017417087750e3600544cd87af130a025c49780db013e005a00ac7af0016) (ReplayFast.packedGroup 4 0x8c0024009800a002400d8007001632cc00b80070016002400687551909003600180050836004c02e800b000e070c3ca86e700c5001600980070016003400280170d6a32ca002c00d0026001404c801700ba001c0058003002a006400f80290039007e50785971929007623a80bf05c21dd437a86890d1618a42f8809d0db5006644b8002802b00143d78003001a004c04c8017000e002c22c806d00f215fc0c480a11782038c6024005800a0036003800b195d0016003800b196a000402e80070016004c00b8005196200544ff805d000e002c009800105261b8416c8771203648642d186d30c52407c978809f00aa005c3bb874b267e2fd40338c851f3a06f40068131010900563708014800b0174003800b002600043708017000a00560348014800b0174003800b13fe32d4064805d000e002c00982930dc20b643b8901b0b8a019c03a80051909005e000800b000e2bca00ac47f1421004e0058007004230b2008c0111cc63e6c06e80cd1f2a446c7d840119cc63e3c0748f9a80130024005c6b70005002665880078012073c02e80210026002c0e1805f00220a5400c80030002456c16c801712fa25ac3b9885908ae1d54390896f01ca25d4048803b04ae001a009c00b00220a5400c80090386073c00183cf00ba0084000915b0026)) (q (ReplayFast.packedGroup 2 0x1dd437a81cf0006005c99f800108ea221433d801104ae00ec69f8a710c52003a000c05d000e002c4ff801300120004005800700ba00140e18795052632d416c87710d5a014c07f80308003002433d805d000e002c0108013000a070c3ca8017267e073c001845900021ebc9618259001a29c410e8ba6801b) (ReplayFast.packedGroup 0 0x2e8007001600840098293000a070c3ca800905b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26784 : (runProg 6 (evenMask 217) (s26784,get4 s26784 0) p26784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h64 h72 h76 h80 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s26784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R (R Z7826 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1345,(R (R Z5287 u39 39) u103 103),Z1345,Z1345⟩,⟨(R u12 Z2251 12),Z5693,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2969 u42 42),Z6680,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4366,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1494 93),(R (R Z5393 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2457 u16 16),Z5787,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3060,(R Z6863 u68 68),Z3060,Z3060⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4589 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1737 u42 42),Z5495,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2603 113),(R Z5994 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3352,(R Z7152 u71 71),Z3352,Z3352⟩⟩,⟨⟨Z1095,Z5207,Z1095,Z1095⟩,⟨Z1948,Z5584,Z1948,Z1948⟩,⟨Z2769,Z6422,Z2769,Z2769⟩,⟨Z3633,(R (R Z7617 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3963,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1382 u28 28),Z5310,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2293 u76 76),Z5719,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2990,(R (R Z6725 u68 68) u70 70),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z513 12),Z4455,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5419,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2506 113),Z5810,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3100 u128 128),(R Z6953 u70 70),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z926,(R (R Z4629 u39 39) u103 103),Z926,Z926⟩,⟨Z1801,(R (R Z5513 u39 39) u103 103),Z1801,Z1801⟩,⟨Z2645,(R (R (R Z6028 u64 64) u68 68) u128 128),Z2645,Z2645⟩,⟨Z3452,(R (R Z7282 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R Z1146 u70 70),Z5224,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5613,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2786,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2786,Z2786⟩,⟨Z3704,(R Z7714 u28 28),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4230,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1411,Z5346,Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z5742,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3015,(R (R Z6795 u28 28) u68 68),Z3015,Z3015⟩⟩,⟨⟨(R Z559 u76 76),Z4517,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1568 29),(R (R Z5446 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2523 49),(R (R Z5833 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3182 u64 64),(R (R (R Z7033 u64 64) u70 70) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z971,(R (R Z4648 u39 39) u103 103),Z971,Z971⟩,⟨Z1828,Z5537,Z1828,Z1828⟩,⟨Z2674,(R (R (R Z6166 u64 64) u71 71) u128 128),Z2674,Z2674⟩,⟨Z3498,Z7389,Z3498,Z3498⟩⟩,⟨⟨(R u88 Z1236 88),Z5243,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u106 Z2182 106),Z5640,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2836 u103 103),(R Z6572 u104 104),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3764,Z7735,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4310,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u29 Z1472 29),Z5373,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z5763 u39 39) u103 103),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3037,(R (R Z6835 u28 28) u68 68),Z3037,Z3037⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4556,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5468,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2555 113),Z5867,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3317,(R (R (R Z7106 u64 64) u71 71) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z4723,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R Z1865 u104 104),(R (R Z5560 u39 39) u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2736,Z6276,Z2736,Z2736⟩,⟨Z3569,(R (R Z7551 u64 64) u128 128),Z3569,Z3569⟩⟩,⟨⟨(R u93 Z1286 93),Z5267,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,Z5667,Z2224,Z2224⟩,⟨(R u88 Z2879 88),(R Z6620 u104 104),(R u88 Z2879 88),(R u88 Z2879 88)⟩,⟨Z3826,Z7783,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,Z7838,(R u1 Z18 1)⟩,⟨Z1350,(R (R Z5291 u39 39) u103 103),Z1350,Z1350⟩,⟨(R u12 Z2261 12),Z5699,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u106 Z2975 106),Z6694,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4391 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1498 93),Z5403,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5792 u39 39) u103 103),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6870 u68 68),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4597,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u106 Z1752 106),Z5499,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2613 113),(R Z6002 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3373,(R Z7161 u71 71),Z3373,Z3373⟩⟩,⟨⟨(R Z1116 u24 24),Z5211,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1971 u104 104),(R (R Z5590 u39 39) u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2774,Z6434,Z2774,Z2774⟩,⟨Z3641,(R (R Z7626 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4198,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1388,Z5317,Z1388,Z1388⟩,⟨(R u45 Z2300 45),Z5723,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,(R (R (R Z6737 u28 28) u68 68) u71 71),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z519 12),Z4467,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1533 93),Z5426,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),Z5815,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3104 u128 128),(R (R (R Z6970 u64 64) u70 70) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z931,(R (R Z4633 u39 39) u103 103),Z931,Z931⟩,⟨Z1815,Z5522,Z1815,Z1815⟩,⟨Z2649,(R (R Z6060 u28 28) u70 70),Z2649,Z2649⟩,⟨Z3458,(R Z7346 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R Z1170 u24 24),Z5229,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z2095 45),Z5620,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2792,(R Z6540 u104 104),Z2792,Z2792⟩,⟨Z3729,(R Z7718 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4248,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1443,Z5352,Z1443,Z1443⟩,⟨(R u109 Z2326 109),Z5747,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3019,(R Z6802 u68 68),Z3019,Z3019⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4522 u39 39) u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1590 93),Z5453,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),(R (R Z5837 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3208 u128 128),(R Z7064 u71 71),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z983,Z4682,Z983,Z983⟩,⟨Z1832,Z5541,Z1832,Z1832⟩,⟨Z2678,Z6182,Z2678,Z2678⟩,⟨Z3506,(R (R Z7500 u64 64) u128 128),Z3506,Z3506⟩⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z5249,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u106 Z2186 106),Z5645,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2840,Z6580,Z2840,Z2840⟩,⟨Z3773,(R Z7743 u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4332,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1477 29),Z5378,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2385 45),(R (R Z5767 u39 39) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3043,(R Z6841 u68 68),Z3043,Z3043⟩⟩,⟨⟨Z724,Z4565,Z724,Z724⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5473 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,(R (R Z5954 u68 68) u70 70),Z2574,Z2574⟩,⟨Z3321,(R (R Z7129 u71 71) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u88 Z1026 88),Z4731,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5564 u39 39) u103 103),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2747,Z6350,Z2747,Z2747⟩,⟨Z3591,(R (R Z7560 u64 64) u128 128),Z3591,Z3591⟩⟩,⟨⟨Z1304,Z5273,Z1304,Z1304⟩,⟨Z2235,(R (R Z5672 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u113 Z2921 113),Z6630,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3842,(R Z7799 u104 104),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1356,Z5301,Z1356,Z1356⟩,⟨(R u106 Z2270 106),Z5707,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u106 Z2982 106),(R (R Z6706 u64 64) u128 128),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z459,Z4435,Z459,Z459⟩,⟨(R u29 Z1502 29),Z5408,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2490 49),Z5802,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3086,(R (R (R Z6877 u64 64) u68 68) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z897,Z4614,Z897,Z897⟩,⟨Z1761,Z5503,Z1761,Z1761⟩,⟨(R u113 Z2617 113),(R Z6012 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3382,(R Z7177 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z1121 u24 24),Z5216,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1975 u70 70),(R (R Z5600 u39 39) u103 103),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2778,(R Z6500 u28 28),Z2778,Z2778⟩,⟨Z3649,(R Z7698 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4213,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1395,Z5323,Z1395,Z1395⟩,⟨(R u109 Z2314 109),(R (R Z5728 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3004,(R (R Z6741 u68 68) u71 71),Z3004,Z3004⟩⟩,⟨⟨Z531,(R (R Z4481 u39 39) u103 103),Z531,Z531⟩,⟨(R u29 Z1554 29),Z5432,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2514 113),(R (R Z5825 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7001 u70 70) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z936,(R (R Z4638 u39 39) u103 103),Z936,Z936⟩,⟨Z1820,Z5527,Z1820,Z1820⟩,⟨Z2659,(R Z6084 u70 70),Z2659,Z2659⟩,⟨Z3464,(R Z7370 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u88 Z1179 88),Z5233,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5624,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2810 u39 39),Z6552,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3741,(R (R (R Z7722 u28 28) u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4276,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1454,Z5364,Z1454,Z1454⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5751,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3028,(R Z6811 u68 68),Z3028,Z3028⟩⟩,⟨⟨(R u12 Z574 12),Z4531,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1594 93),Z5459,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z5857,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3233 u64 64),(R Z7089 u71 71),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z988,Z4687,Z988,Z988⟩,⟨Z1836,Z5549,Z1836,Z1836⟩,⟨Z2705,Z6216,Z2705,Z2705⟩,⟨Z3536,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z5256,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2197,Z5654,Z2197,Z2197⟩,⟨Z2852,(R (R Z6598 u64 64) u128 128),Z2852,Z2852⟩,⟨Z3799,(R (R Z7758 u64 64) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u14 Z256 14),(R (R Z4339 u39 39) u103 103),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1486 93),Z5384,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z5777,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3047,(R Z6849 u68 68),Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4577,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5480,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R Z5966 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3328,(R Z7139 u71 71),Z3328,Z3328⟩⟩,⟨⟨(R u29 Z1044 29),Z5197,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),Z5574,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2751,Z6378,Z2751,Z2751⟩,⟨Z3614,(R Z7583 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z1328 u28 28),(R (R Z5277 u39 39) u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2239,Z5677,Z2239,Z2239⟩,⟨Z2946,Z6656,Z2946,Z2946⟩,⟨Z3850,(R Z7805 u104 104),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1360,Z5306,Z1360,Z1360⟩,⟨(R u106 Z2279 106),Z5713,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u106 Z2986 106),(R (R (R Z6713 u68 68) u70 70) u71 71),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4439 u39 39) u103 103),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5412,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2499 49),Z5806,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3093,(R (R (R Z6893 u70 70) u71 71) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z908,Z4620,Z908,Z908⟩,⟨(R Z1788 u39 39),Z5507,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2635,(R Z6020 u68 68),Z2635,Z2635⟩,⟨Z3433,(R Z7241 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u88 Z1132 88),Z5220,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2044,Z5607,Z2044,Z2044⟩,⟨Z2782,(R Z6516 u28 28),Z2782,Z2782⟩,⟨Z3677,(R (R Z7706 u28 28) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4220,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1407,(R (R Z5332 u39 39) u103 103),Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z5738,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3008,(R (R Z6753 u28 28) u68 68),Z3008,Z3008⟩⟩,⟨⟨Z555,Z4502,Z555,Z555⟩,⟨(R u29 Z1564 29),Z5438,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2518 113),(R (R Z5829 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3158,(R (R (R (R Z7015 u64 64) u70 70) u104 104) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z957,(R (R Z4643 u39 39) u103 103),Z957,Z957⟩,⟨Z1824,Z5532,Z1824,Z1824⟩,⟨Z2668,(R (R (R Z6100 u64 64) u70 70) u128 128),Z2668,Z2668⟩,⟨Z3489,Z7379,Z3489,Z3489⟩⟩,⟨⟨(R u88 Z1229 88),Z5237,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u106 Z2176 106),(R (R Z5629 u39 39) u103 103),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2828,(R (R Z6566 u64 64) u128 128),Z2828,Z2828⟩,⟨Z3760,(R Z7730 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4282 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1465 u76 76),Z5369,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5757,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3032,(R (R (R Z6831 u28 28) u68 68) u104 104),Z3032,Z3032⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4550,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5463,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2551 113),Z5861,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3259 u128 128),(R (R Z7099 u71 71) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z999,Z4696,Z999,Z999⟩,⟨Z1846,Z5554,Z1846,Z1846⟩,⟨(R u113 Z2719 113),(R Z6250 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3563,Z7535,Z3563,Z3563⟩⟩,⟨⟨(R u29 Z1260 29),Z5263,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2211,Z5659,Z2211,Z2211⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6606 u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3813,(R (R (R Z7775 u64 64) u104 104) u128 128),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4350,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1490 93),Z5388,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),Z5782,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3051,(R (R Z6856 u68 68) u104 104),Z3051,Z3051⟩⟩,⟨⟨Z830,Z4584,Z830,Z830⟩,⟨Z1712,(R (R Z5485 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u49 Z2589 49),(R (R Z5986 u28 28) u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3337,(R (R Z7145 u71 71) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u93 Z1077 93),Z5203,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,Z5579,Z1937,Z1937⟩,⟨Z2759,(R Z6406 u28 28),Z2759,Z2759⟩,⟨Z3618,(R Z7606 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z1335,Z5282,Z1335,Z1335⟩,⟨Z2247,(R (R Z5683 u39 39) u103 103),Z2247,Z2247⟩,⟨Z2957,Z6668,Z2957,Z2957⟩,⟨Z3861,(R (R (R Z7814 u64 64) u104 104) u128 128),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R (R Z7829 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1347,(R (R Z5288 u39 39) u103 103),Z1347,Z1347⟩,⟨(R u12 Z2252 12),Z5694,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2970 u42 42),(R (R Z6686 u64 64) u128 128),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),Z4367,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),(R (R Z5394 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5788,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3066,(R Z6865 u68 68),Z3066,Z3066⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4590 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u106 Z1749 106),Z5496,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2604 113),(R Z5996 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3357,(R Z7156 u71 71),Z3357,Z3357⟩⟩,⟨⟨Z1101,Z5208,Z1101,Z1101⟩,⟨Z1949,Z5585,Z1949,Z1949⟩,⟨Z2770,Z6426,Z2770,Z2770⟩,⟨Z3635,Z7618,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4190,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1383 u28 28),Z5311,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2297 45),Z5720,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u106 Z2991 106),(R (R (R (R Z6730 u64 64) u68 68) u70 70) u128 128),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u12 Z516 12),Z4462,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1527 93),Z5420,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),Z5812,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3101 u128 128),(R (R (R Z6958 u64 64) u70 70) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z927,(R (R Z4630 u39 39) u103 103),Z927,Z927⟩,⟨(R Z1812 u103 103),Z5515,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2646,(R (R Z6032 u70 70) u71 71),Z2646,Z2646⟩,⟨Z3454,(R Z7309 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z1148,Z5225,Z1148,Z1148⟩,⟨(R (R Z2054 u8 8) u39 39),Z5616,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2787,Z6534,Z2787,Z2787⟩,⟨Z3716,(R Z7715 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z4238,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1412,Z5347,Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z5744,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3016,(R Z6797 u68 68),Z3016,Z3016⟩⟩,⟨⟨(R Z560 u76 76),Z4519,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1569 29),Z5448,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2524 49),(R (R Z5834 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3205 u128 128),(R Z7059 u71 71),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z979,Z4673,Z979,Z979⟩,⟨Z1829,Z5538,Z1829,Z1829⟩,⟨Z2675,(R (R (R Z6168 u64 64) u71 71) u128 128),Z2675,Z2675⟩,⟨Z3500,(R Z7490 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z5244,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u106 Z2183 106),Z5641,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2837 u103 103),Z6574,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3765,(R (R Z7740 u64 64) u128 128),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4320,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u29 Z1473 29),(R (R Z5374 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),(R (R Z5764 u39 39) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3038,(R (R (R (R Z6838 u28 28) u64 64) u68 68) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4558 u39 39) u103 103),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5469,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2556 113),Z5868,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3318,(R (R Z7122 u28 28) u71 71),Z3318,Z3318⟩⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z4726,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5561 u39 39) u103 103),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2738,Z6282,Z2738,Z2738⟩,⟨Z3572,Z7552,Z3572,Z3572⟩⟩,⟨⟨(R u93 Z1287 93),Z5268,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,Z5668,Z2225,Z2225⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6624 u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,⟨Z3827,Z7784,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R (R Z7839 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1353,Z5298,Z1353,Z1353⟩,⟨(R u12 Z2262 12),Z5700,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2976,Z6696,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z446 65),Z4420,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1499 93),Z5404,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2468 80),(R (R Z5793 u39 39) u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6871 u68 68),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z883,Z4604,Z883,Z883⟩,⟨(R u106 Z1753 106),Z5500,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2614 113),(R Z6004 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3375,(R (R (R Z7162 u64 64) u71 71) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R Z1117 u24 24),Z5212,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5593,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2775,(R (R Z6446 u64 64) u128 128),Z2775,Z2775⟩,⟨Z3642,Z7628,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4202,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1391,Z5318,Z1391,Z1391⟩,⟨(R u45 Z2303 45),Z5724,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3000,(R (R Z6738 u68 68) u71 71),Z3000,Z3000⟩⟩,⟨⟨(R u12 Z520 12),Z4470,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u93 Z1535 93),Z5429,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z5816,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R (R Z6991 u28 28) u64 64) u70 70) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z932,(R (R Z4634 u39 39) u103 103),Z932,Z932⟩,⟨(R Z1817 u103 103),Z5523,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2650,(R Z6064 u70 70),Z2650,Z2650⟩,⟨Z3460,(R Z7348 u28 28),Z3460,Z3460⟩⟩,⟨⟨(R Z1172 u24 24),Z5230,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2107 u42 42),Z5621,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2796,Z6544,Z2796,Z2796⟩,⟨Z3733,(R Z7719 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4249,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1446,Z5353,Z1446,Z1446⟩,⟨(R u109 Z2328 109),Z5748,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3020,(R (R (R Z6805 u64 64) u68 68) u128 128),Z3020,Z3020⟩⟩,⟨⟨Z564,(R (R Z4523 u39 39) u103 103),Z564,Z564⟩,⟨(R u93 Z1591 93),Z5455,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),Z5854,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3209,(R Z7082 u71 71),Z3209,Z3209⟩⟩,⟨⟨Z984,Z4683,Z984,Z984⟩,⟨Z1833,(R (R Z5543 u39 39) u103 103),Z1833,Z1833⟩,⟨Z2679,(R Z6190 u28 28),Z2679,Z2679⟩,⟨Z3512,(R Z7515 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R (R Z5250 u39 39) u103 103),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u106 Z2187 106),Z5646,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2841,Z6584,Z2841,Z2841⟩,⟨Z3774,(R (R (R Z7747 u64 64) u104 104) u128 128),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4336,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5380,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2386 45),Z5774,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3044,(R Z6842 u68 68),Z3044,Z3044⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4567,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5475,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R (R Z5956 u68 68) u70 70),Z2575,Z2575⟩,⟨Z3325,(R Z7131 u71 71),Z3325,Z3325⟩⟩,⟨⟨(R u88 Z1028 88),Z5193,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R Z1870 u68 68) u104 104),(R (R Z5565 u39 39) u103 103),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2748,(R Z6358 u28 28),Z2748,Z2748⟩,⟨Z3593,(R (R Z7563 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z1307,Z5274,Z1307,Z1307⟩,⟨Z2236,Z5674,Z2236,Z2236⟩,⟨(R u113 Z2933 113),Z6638,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3845,(R (R (R Z7802 u64 64) u104 104) u128 128),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1357,Z5302,Z1357,Z1357⟩,⟨(R u106 Z2271 106),Z5708,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2983,(R (R Z6708 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4436,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5409,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u49 Z2492 49),Z5803,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3087,(R (R (R Z6880 u64 64) u68 68) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z904,Z4616,Z904,Z904⟩,⟨Z1765,Z5504,Z1765,Z1765⟩,⟨Z2626,(R Z6014 u68 68),Z2626,Z2626⟩,⟨Z3384,Z7181,Z3384,Z3384⟩⟩,⟨⟨(R u88 Z1122 88),Z5217,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5603,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2779,(R Z6506 u28 28),Z2779,Z2779⟩,⟨Z3651,(R Z7699 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4215,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1396,Z5329,Z1396,Z1396⟩,⟨(R u109 Z2315 109),(R (R Z5729 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3005,(R (R Z6742 u68 68) u71 71),Z3005,Z3005⟩⟩,⟨⟨Z550,(R (R Z4482 u39 39) u103 103),Z550,Z550⟩,⟨(R u29 Z1555 29),Z5433,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2515 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7003 u70 70),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z941,(R (R Z4639 u39 39) u103 103),Z941,Z941⟩,⟨Z1821,Z5528,Z1821,Z1821⟩,⟨Z2660,(R Z6088 u70 70),Z2660,Z2660⟩,⟨Z3465,(R Z7371 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u88 Z1181 88),Z5234,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z2121 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2815,Z6554,Z2815,Z2815⟩,⟨Z3756,(R Z7723 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4277,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1460 u76 76),(R (R Z5365 u39 39) u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2337 45),Z5752,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3029,(R Z6813 u68 68),Z3029,Z3029⟩⟩,⟨⟨(R u12 Z580 12),Z4546,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1595 93),Z5460,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),Z5858,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3234 u64 64),(R Z7091 u71 71),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z989,Z4690,Z989,Z989⟩,⟨Z1837,Z5550,Z1837,Z1837⟩,⟨(R u113 Z2708 113),(R (R Z6231 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3540,Z7522,Z3540,Z3540⟩⟩,⟨⟨(R u88 Z1249 88),Z5257,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2198,(R (R Z5655 u39 39) u103 103),Z2198,Z2198⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6600 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z3800,(R Z7769 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4345,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1487 93),Z5385,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),Z5778,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3048,(R Z6850 u68 68),Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4580,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5482 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R Z5974 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3331,(R Z7141 u71 71),Z3331,Z3331⟩⟩,⟨⟨(R u29 Z1057 29),Z5198,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1924,Z5575,Z1924,Z1924⟩,⟨Z2752,Z6386,Z2752,Z2752⟩,⟨Z3615,(R (R (R Z7587 u28 28) u64 64) u128 128),Z3615,Z3615⟩⟩,⟨⟨(R Z1329 u28 28),Z5279,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2240,Z5679,Z2240,Z2240⟩,⟨Z2947,Z6658,Z2947,Z2947⟩,⟨Z3854,(R Z7806 u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1375,Z5307,Z1375,Z1375⟩,⟨(R u106 Z2280 106),Z5714,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2987,(R (R Z6722 u68 68) u70 70),Z2987,Z2987⟩⟩,⟨⟨(R u106 Z505 106),Z4445,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1507 29),Z5413,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2500 49),Z5807,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3094,(R (R (R (R Z6900 u64 64) u70 70) u71 71) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z920,(R (R Z4626 u39 39) u103 103),Z920,Z920⟩,⟨Z1789,Z5508,Z1789,Z1789⟩,⟨Z2640,(R Z6022 u68 68),Z2640,Z2640⟩,⟨Z3434,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨(R u88 Z1134 88),Z5221,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2047,Z5608,Z2047,Z2047⟩,⟨Z2783,(R Z6518 u28 28),Z2783,Z2783⟩,⟨Z3689,(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4222 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1408,Z5335,Z1408,Z1408⟩,⟨(R u109 Z2319 109),Z5739,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3009,(R (R Z6768 u28 28) u68 68),Z3009,Z3009⟩⟩,⟨⟨Z556,Z4507,Z556,Z556⟩,⟨(R u29 Z1565 29),Z5440,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2519 113),(R (R Z5830 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3175,(R (R (R Z7021 u64 64) u70 70) u128 128),Z3175,Z3175⟩⟩,⟨⟨Z959,(R (R Z4644 u39 39) u103 103),Z959,Z959⟩,⟨Z1825,Z5533,Z1825,Z1825⟩,⟨Z2669,(R Z6114 u71 71),Z2669,Z2669⟩,⟨Z3491,(R (R Z7382 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5238,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u106 Z2177 106),(R (R Z5630 u39 39) u103 103),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2831,(R (R Z6567 u64 64) u128 128),Z2831,Z2831⟩,⟨Z3761,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4290,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1468 29),Z5370,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),Z5759,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3033,(R (R Z6832 u28 28) u68 68),Z3033,Z3033⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4551,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5464,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),Z5862,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3260 u128 128),(R Z7101 u71 71),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1005,Z4716,Z1005,Z1005⟩,⟨Z1847,Z5556,Z1847,Z1847⟩,⟨(R u113 Z2720 113),Z6254,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3564,(R (R Z7538 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨(R u29 Z1261 29),Z5264,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2212,Z5660,Z2212,Z2212⟩,⟨Z2867,(R Z6608 u104 104),Z2867,Z2867⟩,⟨Z3816,Z7776,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z314,Z4352,Z314,Z314⟩,⟨(R u93 Z1491 93),Z5389,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2424 109),Z5784,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3052,(R (R Z6857 u68 68) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4586,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1734 u42 42),(R (R Z5486 u39 39) u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2590 49),(R (R Z5988 u28 28) u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3339,(R (R Z7146 u71 71) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u93 Z1082 93),Z5204,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,Z5580,Z1940,Z1940⟩,⟨Z2762,Z6412,Z2762,Z2762⟩,⟨Z3619,(R Z7607 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z1336,Z5283,Z1336,Z1336⟩,⟨Z2248,(R (R Z5684 u39 39) u103 103),Z2248,Z2248⟩,⟨Z2959,(R (R Z6670 u64 64) u128 128),Z2959,Z2959⟩,⟨Z3864,Z7819,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R (R Z7832 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1348,(R (R Z5289 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2259,Z5695,Z2259,Z2259⟩,⟨(R Z2972 u42 42),(R (R Z6688 u64 64) u128 128),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z4368,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1496 93),(R (R Z5395 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5790 u39 39) u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R (R Z6868 u64 64) u68 68) u128 128),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4591 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,Z5497,Z1750,Z1750⟩,⟨(R u113 Z2605 113),(R (R Z5998 u68 68) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3359,(R (R (R Z7157 u64 64) u71 71) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z1105,Z5209,Z1105,Z1105⟩,⟨Z1956,Z5586,Z1956,Z1956⟩,⟨Z2771,Z6428,Z2771,Z2771⟩,⟨Z3637,Z7619,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4194,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1384 u28 28),Z5312,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2298 45),Z5721,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2992 106),(R (R Z6734 u68 68) u71 71),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u12 Z517 12),Z4463,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1530 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2508 113),Z5813,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3102,(R Z6961 u70 70),Z3102,Z3102⟩⟩,⟨⟨Z929,(R (R Z4631 u39 39) u103 103),Z929,Z929⟩,⟨(R Z1813 u103 103),Z5516,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2647,(R Z6034 u70 70),Z2647,Z2647⟩,⟨Z3455,Z7315,Z3455,Z3455⟩⟩,⟨⟨Z1164,Z5226,Z1164,Z1164⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5617 u39 39) u103 103),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2789,Z6536,Z2789,Z2789⟩,⟨Z3719,(R Z7716 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z88,Z4242,Z88,Z88⟩,⟨Z1440,Z5349,Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z5745,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3017,(R Z6800 u68 68),Z3017,Z3017⟩⟩,⟨⟨(R Z561 u76 76),Z4520,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1580 93),Z5450,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),(R (R Z5835 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3206 u128 128),(R (R Z7060 u71 71) u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z980,Z4678,Z980,Z980⟩,⟨Z1830,Z5539,Z1830,Z1830⟩,⟨Z2676,Z6170,Z2676,Z2676⟩,⟨Z3501,Z7496,Z3501,Z3501⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z5245,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u106 Z2184 106),Z5643,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z2838 u103 103),Z6576,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3767,(R Z7741 u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4325,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u29 Z1474 29),Z5376,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,(R (R Z5765 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3041,(R Z6839 u68 68),Z3041,Z3041⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4559 u39 39) u103 103),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5471,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2557 113),Z5871,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3319,(R (R (R (R Z7127 u28 28) u64 64) u71 71) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u88 Z1020 88),Z4727,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5562 u39 39) u103 103),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2742,Z6286,Z2742,Z2742⟩,⟨Z3575,Z7553,Z3575,Z3575⟩⟩,⟨⟨(R u93 Z1293 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2230,Z5670,Z2230,Z2230⟩,⟨Z2893,(R (R (R Z6626 u64 64) u104 104) u128 128),Z2893,Z2893⟩,⟨Z3829,(R (R Z7786 u64 64) u128 128),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R (R Z7845 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1354,Z5299,Z1354,Z1354⟩,⟨(R Z2263 u42 42),Z5701,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u106 Z2978 106),(R (R Z6698 u64 64) u128 128),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,Z5406,Z1500,Z1500⟩,⟨(R u80 Z2474 80),(R (R Z5794 u39 39) u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3080,(R (R (R Z6873 u64 64) u68 68) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z894,Z4607,Z894,Z894⟩,⟨(R u106 Z1755 106),Z5501,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2615 113),(R Z6006 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3378,(R Z7168 u71 71),Z3378,Z3378⟩⟩,⟨⟨(R Z1118 u24 24),Z5213,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z1973 u70 70) u104 104),Z5594,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2776,(R (R Z6448 u64 64) u128 128),Z2776,Z2776⟩,⟨Z3644,(R (R Z7629 u64 64) u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4206,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1392,Z5321,Z1392,Z1392⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5726 u39 39) u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3002,(R (R Z6739 u68 68) u71 71),Z3002,Z3002⟩⟩,⟨⟨(R u12 Z521 12),Z4475,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R Z1552 u78 78),Z5430,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2512 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6995 u70 70),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z933,(R (R Z4635 u39 39) u103 103),Z933,Z933⟩,⟨Z1818,(R (R Z5524 u39 39) u103 103),Z1818,Z1818⟩,⟨Z2651,(R (R Z6072 u70 70) u104 104),Z2651,Z2651⟩,⟨Z3462,(R (R (R Z7352 u28 28) u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨(R u88 Z1175 88),Z5231,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5622,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2802,Z6546,Z2802,Z2802⟩,⟨Z3735,(R Z7720 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4250,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1448,Z5358,Z1448,Z1448⟩,⟨(R u45 Z2331 45),Z5749,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3023,(R (R Z6807 u28 28) u68 68),Z3023,Z3023⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4524 u39 39) u103 103),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1592 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),Z5855,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3211,(R (R Z7084 u28 28) u71 71),Z3211,Z3211⟩⟩,⟨⟨Z985,Z4684,Z985,Z985⟩,⟨Z1834,Z5545,Z1834,Z1834⟩,⟨Z2680,Z6206,Z2680,Z2680⟩,⟨Z3528,(R Z7516 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z5253,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u106 Z2188 106),Z5647,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2843,Z6588,Z2843,Z2843⟩,⟨Z3793,Z7748,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),(R (R Z4337 u39 39) u103 103),(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u93 Z1484 93),Z5381,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),Z5775,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3045,(R (R (R Z6847 u64 64) u68 68) u128 128),Z3045,Z3045⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4575,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5476,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z5958 u68 68) u71 71),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3326,(R (R Z7137 u71 71) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u88 Z1033 88),Z5194,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u109 Z1905 109),Z5572,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,Z6366,Z2749,Z2749⟩,⟨Z3596,(R (R Z7580 u28 28) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z1316,Z5275,Z1316,Z1316⟩,⟨Z2237,Z5675,Z2237,Z2237⟩,⟨(R u113 Z2934 113),(R (R Z6651 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3847,(R Z7803 u104 104),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1358,Z5304,Z1358,Z1358⟩,⟨Z2274,(R (R Z5709 u39 39) u103 103),Z2274,Z2274⟩,⟨(R u106 Z2984 106),(R (R Z6710 u64 64) u128 128),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R (R Z4437 u39 39) u103 103),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1504 29),Z5410,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2493 49),Z5804,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3088,(R (R Z6888 u70 70) u71 71),Z3088,Z3088⟩⟩,⟨⟨Z906,Z4618,Z906,Z906⟩,⟨Z1773,Z5505,Z1773,Z1773⟩,⟨Z2628,(R Z6016 u68 68),Z2628,Z2628⟩,⟨Z3385,Z7183,Z3385,Z3385⟩⟩,⟨⟨(R u88 Z1125 88),Z5218,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2041,Z5604,Z2041,Z2041⟩,⟨Z2780,(R Z6508 u28 28),Z2780,Z2780⟩,⟨Z3654,(R (R (R Z7704 u28 28) u64 64) u128 128),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4216,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1402,Z5330,Z1402,Z1402⟩,⟨(R u109 Z2316 109),(R (R Z5730 u39 39) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3006,(R (R Z6744 u68 68) u71 71),Z3006,Z3006⟩⟩,⟨⟨Z551,(R (R Z4483 u39 39) u103 103),Z551,Z551⟩,⟨(R u29 Z1556 29),Z5434,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2516 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7009 u70 70) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z953,(R (R Z4640 u39 39) u103 103),Z953,Z953⟩,⟨Z1822,Z5530,Z1822,Z1822⟩,⟨Z2662,(R Z6092 u70 70),Z2662,Z2662⟩,⟨Z3467,Z7377,Z3467,Z3467⟩⟩,⟨⟨(R u88 Z1183 88),Z5235,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u106 Z2164 106),(R (R Z5627 u39 39) u103 103),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2818,Z6560,Z2818,Z2818⟩,⟨Z3758,(R (R (R Z7726 u28 28) u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4280,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1462 u76 76),Z5367,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5753 u39 39) u103 103),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3030,(R Z6814 u68 68),Z3030,Z3030⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4547,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1604,Z5461,Z1604,Z1604⟩,⟨(R u113 Z2549 113),Z5859,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3235 u64 64),(R (R (R Z7094 u64 64) u71 71) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z992,Z4691,Z992,Z992⟩,⟨Z1838,(R (R Z5551 u39 39) u103 103),Z1838,Z1838⟩,⟨(R u113 Z2713 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3559,Z7525,Z3559,Z3559⟩⟩,⟨⟨Z1254,Z5259,Z1254,Z1254⟩,⟨Z2199,Z5657,Z2199,Z2199⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6602 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3806,(R Z7770 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u14 Z265 14),Z4346,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1488 93),Z5386,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),Z5779,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3049,(R Z6852 u68 68),Z3049,Z3049⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4582,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5483 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R Z5978 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3333,(R Z7143 u71 71),Z3333,Z3333⟩⟩,⟨⟨(R u93 Z1070 93),Z5199,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1934,Z5577,Z1934,Z1934⟩,⟨Z2754,(R (R Z6398 u64 64) u128 128),Z2754,Z2754⟩,⟨Z3616,Z7601,Z3616,Z3616⟩⟩,⟨⟨(R Z1330 u28 28),Z5280,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2241,(R (R Z5681 u39 39) u103 103),Z2241,Z2241⟩,⟨Z2950,Z6660,Z2950,Z2950⟩,⟨Z3856,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3907,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1380,Z5308,Z1380,Z1380⟩,⟨(R u106 Z2282 106),Z5716,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u106 Z2988 106),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4446,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5415,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2502 49),Z5808,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3098,(R Z6925 u70 70),Z3098,Z3098⟩⟩,⟨⟨Z923,(R (R Z4627 u39 39) u103 103),Z923,Z923⟩,⟨(R Z1791 u39 39),Z5510,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2642,(R Z6024 u68 68),Z2642,Z2642⟩,⟨Z3437,(R (R (R Z7271 u64 64) u104 104) u128 128),Z3437,Z3437⟩⟩,⟨⟨(R u88 Z1136 88),Z5222,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z2051 u39 39),(R (R Z5609 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2784,(R Z6524 u28 28),Z2784,Z2784⟩,⟨Z3690,(R Z7712 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4223 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1409,Z5338,Z1409,Z1409⟩,⟨(R u109 Z2320 109),Z5740,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3011,(R Z6772 u68 68),Z3011,Z3011⟩⟩,⟨⟨Z557,Z4510,Z557,Z557⟩,⟨(R u29 Z1566 29),Z5441,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2521 113),(R (R Z5831 u39 39) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3180 u64 64),(R (R (R Z7026 u64 64) u70 70) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z960,(R (R Z4646 u39 39) u103 103),Z960,Z960⟩,⟨Z1826,(R (R Z5534 u39 39) u103 103),Z1826,Z1826⟩,⟨Z2671,(R (R Z6126 u28 28) u71 71),Z2671,Z2671⟩,⟨Z3495,(R (R Z7387 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R Z5239 u39 39) u103 103),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u106 Z2178 106),(R (R Z5631 u39 39) u103 103),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2834 u103 103),(R (R Z6568 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3762,(R (R (R Z7732 u28 28) u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4296,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1469 29),Z5371,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),Z5760,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3034,(R (R Z6833 u28 28) u68 68),Z3034,Z3034⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4552,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5465 u39 39) u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),Z5863,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3261 u128 128),(R Z7103 u71 71),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z4719,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1852,Z5557,Z1852,Z1852⟩,⟨Z2731,Z6266,Z2731,Z2731⟩,⟨Z3566,(R (R (R Z7545 u64 64) u104 104) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z1278,Z5265,Z1278,Z1278⟩,⟨Z2214,(R (R Z5664 u39 39) u103 103),Z2214,Z2214⟩,⟨(R u88 Z2870 88),(R Z6612 u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩,⟨Z3818,(R (R Z7781 u64 64) u128 128),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z317,Z4356,Z317,Z317⟩,⟨(R u93 Z1492 93),(R (R Z5391 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,Z5785,Z2435,Z2435⟩,⟨Z3054,(R (R Z6859 u68 68) u104 104),Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4587,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1735,(R (R Z5487 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u49 Z2591 49),(R Z5990 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3341,(R (R Z7150 u71 71) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u93 Z1083 93),Z5205,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,Z5582,Z1943,Z1943⟩,⟨Z2763,Z6416,Z2763,Z2763⟩,⟨Z3620,(R Z7608 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z1341,Z5284,Z1341,Z1341⟩,⟨(R u12 Z2249 12),(R (R Z5685 u39 39) u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2961,(R (R Z6672 u64 64) u128 128),Z2961,Z2961⟩,⟨Z3866,(R (R Z7822 u64 64) u128 128),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R (R Z7836 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z1349,(R (R Z5290 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u12 Z2260 12),Z5696,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2973,Z6690,Z2973,Z2973⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4390 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1497 93),(R (R Z5396 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5791 u39 39) u103 103),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z6869 u68 68),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4592 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,Z5498,Z1751,Z1751⟩,⟨(R u113 Z2612 113),(R (R Z6000 u68 68) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3372,(R Z7159 u71 71),Z3372,Z3372⟩⟩,⟨⟨Z1114,Z5210,Z1114,Z1114⟩,⟨Z1967,Z5589,Z1967,Z1967⟩,⟨Z2772,Z6432,Z2772,Z2772⟩,⟨Z3639,(R (R Z7622 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z35,Z4196,Z35,Z35⟩,⟨(R Z1385 u28 28),Z5316,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2299 45),Z5722,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2994,(R (R Z6735 u68 68) u71 71),Z2994,Z2994⟩⟩,⟨⟨(R u12 Z518 12),Z4466,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1531 93),Z5425,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z5814,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3103 u128 128),(R Z6962 u70 70),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z930,(R (R Z4632 u39 39) u103 103),Z930,Z930⟩,⟨(R Z1814 u103 103),Z5521,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2648,(R (R Z6058 u28 28) u70 70),Z2648,Z2648⟩,⟨Z3456,Z7327,Z3456,Z3456⟩⟩,⟨⟨Z1167,(R (R Z5227 u39 39) u103 103),Z1167,Z1167⟩,⟨(R Z2056 u8 8),Z5619,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2791,(R Z6538 u104 104),Z2791,Z2791⟩,⟨Z3722,(R (R (R Z7717 u28 28) u64 64) u128 128),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4246,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1441,Z5350,Z1441,Z1441⟩,⟨(R u109 Z2325 109),Z5746,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3018,(R Z6801 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4521 u39 39) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1583 93),Z5452,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2526 49),(R (R Z5836 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3207 u128 128),(R Z7062 u71 71),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z982,Z4679,Z982,Z982⟩,⟨Z1831,Z5540,Z1831,Z1831⟩,⟨Z2677,Z6178,Z2677,Z2677⟩,⟨Z3505,Z7497,Z3505,Z3505⟩⟩,⟨⟨(R u88 Z1240 88),Z5246,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u106 Z2185 106),Z5644,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2839 u103 103),Z6578,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3771,(R Z7742 u104 104),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4328,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1476 29),Z5377,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),(R (R Z5766 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3042,(R (R Z6840 u68 68) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4560 u39 39) u103 103),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z5472,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u113 Z2558 113),Z5872,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3320,(R Z7128 u71 71),Z3320,Z3320⟩⟩,⟨⟨(R u88 Z1022 88),Z4730,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1868 u68 68),(R (R Z5563 u39 39) u103 103),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2743,(R (R Z6292 u64 64) u128 128),Z2743,Z2743⟩,⟨Z3589,(R (R Z7556 u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1299 93),Z5271,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2231,Z5671,Z2231,Z2231⟩,⟨(R u49 Z2895 49),(R (R (R Z6628 u64 64) u104 104) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3830,(R Z7797 u104 104),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R (R Z7848 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1355,Z5300,Z1355,Z1355⟩,⟨(R u106 Z2269 106),Z5706,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2979,(R (R Z6700 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z455,Z4427,Z455,Z455⟩,⟨(R u29 Z1501 29),Z5407,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R (R Z5795 u39 39) u103 103),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3082,(R Z6874 u68 68),Z3082,Z3082⟩⟩,⟨⟨Z895,Z4608,Z895,Z895⟩,⟨(R u106 Z1756 106),Z5502,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2616 113),(R Z6008 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3380,(R (R (R Z7169 u64 64) u71 71) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z5214 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5599,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2777,(R Z6496 u28 28),Z2777,Z2777⟩,⟨Z3645,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4210,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1394,Z5322,Z1394,Z1394⟩,⟨(R u109 Z2313 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3003,(R (R (R Z6740 u68 68) u71 71) u104 104),Z3003,Z3003⟩⟩,⟨⟨(R u12 Z522 12),Z4479,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1553,Z5431,Z1553,Z1553⟩,⟨(R u113 Z2513 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z7000 u64 64) u70 70) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z934,(R (R Z4636 u39 39) u103 103),Z934,Z934⟩,⟨Z1819,Z5526,Z1819,Z1819⟩,⟨Z2652,(R Z6080 u70 70),Z2652,Z2652⟩,⟨Z3463,Z7363,Z3463,Z3463⟩⟩,⟨⟨(R u88 Z1178 88),Z5232,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5623,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2805,Z6548,Z2805,Z2805⟩,⟨Z3739,(R Z7721 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4256,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1452,Z5363,Z1452,Z1452⟩,⟨(R u45 Z2332 45),Z5750,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3026,(R (R Z6810 u68 68) u104 104),Z3026,Z3026⟩⟩,⟨⟨(R u12 Z569 12),Z4530,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1593 93),Z5458,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),Z5856,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3228,(R Z7086 u71 71),Z3228,Z3228⟩⟩,⟨⟨Z986,Z4686,Z986,Z986⟩,⟨Z1835,Z5548,Z1835,Z1835⟩,⟨(R u49 Z2682 49),Z6210,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3531,(R Z7517 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z5254,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2189,Z5652,Z2189,Z2189⟩,⟨Z2846,Z6592,Z2846,Z2846⟩,⟨Z3794,(R (R Z7753 u64 64) u128 128),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u14 Z255 14),(R (R Z4338 u39 39) u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1485 93),(R (R Z5382 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),Z5776,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3046,(R (R Z6848 u68 68) u104 104),Z3046,Z3046⟩⟩,⟨⟨(R Z776 u71 71),Z4576,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5478,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R Z5962 u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3327,(R Z7138 u71 71),Z3327,Z3327⟩⟩,⟨⟨Z1042,Z5195,Z1042,Z1042⟩,⟨(R u109 Z1906 109),Z5573,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,Z6374,Z2750,Z2750⟩,⟨Z3613,(R Z7582 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z1327,Z5276,Z1327,Z1327⟩,⟨Z2238,Z5676,Z2238,Z2238⟩,⟨Z2942,(R (R Z6652 u64 64) u128 128),Z2942,Z2942⟩,⟨Z3848,(R Z7804 u104 104),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1359,Z5305,Z1359,Z1359⟩,⟨Z2276,Z5711,Z2276,Z2276⟩,⟨Z2985,(R (R Z6712 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z4438 u39 39) u103 103),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1505 29),Z5411,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2497 49),Z5805,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3092,(R (R Z6892 u70 70) u71 71),Z3092,Z3092⟩⟩,⟨⟨Z907,Z4619,Z907,Z907⟩,⟨(R Z1786 u39 39),Z5506,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2633,(R Z6018 u68 68),Z2633,Z2633⟩,⟨Z3432,(R Z7204 u28 28),Z3432,Z3432⟩⟩,⟨⟨Z1128,Z5219,Z1128,Z1128⟩,⟨Z2042,Z5606,Z2042,Z2042⟩,⟨Z2781,(R Z6510 u28 28),Z2781,Z2781⟩,⟨Z3675,(R (R Z7705 u28 28) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4217,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1406,Z5331,Z1406,Z1406⟩,⟨(R u109 Z2317 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3007,(R (R (R (R Z6747 u64 64) u68 68) u71 71) u128 128),Z3007,Z3007⟩⟩,⟨⟨Z554,Z4490,Z554,Z554⟩,⟨(R u29 Z1557 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2517 113),(R (R Z5828 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7010 u70 70) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z954,(R (R Z4642 u39 39) u103 103),Z954,Z954⟩,⟨Z1823,Z5531,Z1823,Z1823⟩,⟨Z2665,(R (R (R Z6098 u64 64) u70 70) u128 128),Z2665,Z2665⟩,⟨Z3488,Z7378,Z3488,Z3488⟩⟩,⟨⟨(R Z1200 u71 71),Z5236,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u106 Z2170 106),(R (R Z5628 u39 39) u103 103),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2822,Z6564,Z2822,Z2822⟩,⟨Z3759,(R (R (R Z7729 u28 28) u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4281 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1464 u76 76),Z5368,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5755,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3031,(R (R (R Z6817 u64 64) u68 68) u128 128),Z3031,Z3031⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4548,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1606,Z5462,Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z5860,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3258 u128 128),(R Z7098 u71 71),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z993,Z4694,Z993,Z993⟩,⟨Z1839,Z5553,Z1839,Z1839⟩,⟨(R u113 Z2714 113),Z6238,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3560,Z7533,Z3560,Z3560⟩⟩,⟨⟨(R u29 Z1255 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2209,Z5658,Z2209,Z2209⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6604 u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,⟨Z3811,(R Z7771 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4349,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1489 93),Z5387,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),Z5780,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3050,(R (R (R Z6855 u64 64) u68 68) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4583,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5484 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R Z5980 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3335,(R (R (R Z7144 u64 64) u71 71) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5200 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,Z5578,Z1936,Z1936⟩,⟨Z2757,(R (R Z6400 u64 64) u128 128),Z2757,Z2757⟩,⟨Z3617,(R Z7605 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R Z1333 u28 28),Z5281,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2242,(R (R Z5682 u39 39) u103 103),Z2242,Z2242⟩,⟨Z2953,Z6664,Z2953,Z2953⟩,⟨Z3860,(R (R (R Z7811 u64 64) u104 104) u128 128),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z3943 u39 39) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1381 u28 28),Z5309,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2285,(R (R Z5717 u39 39) u103 103),Z2285,Z2285⟩,⟨(R u106 Z2989 106),(R (R Z6724 u68 68) u70 70),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z512,Z4447,Z512,Z512⟩,⟨(R u29 Z1509 29),Z5418,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),Z5809,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3099 u128 128),(R Z6949 u70 70),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z924,(R (R Z4628 u39 39) u103 103),Z924,Z924⟩,⟨Z1799,Z5512,Z1799,Z1799⟩,⟨Z2644,(R (R (R Z6026 u64 64) u68 68) u128 128),Z2644,Z2644⟩,⟨Z3451,(R (R Z7277 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z1139,Z5223,Z1139,Z1139⟩,⟨(R (R Z2052 u8 8) u39 39),Z5611,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2785,(R (R (R Z6530 u28 28) u64 64) u128 128),Z2785,Z2785⟩,⟨Z3691,(R Z7713 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4224 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1410,Z5343,Z1410,Z1410⟩,⟨(R u109 Z2321 109),Z5741,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3012,(R Z6774 u68 68),Z3012,Z3012⟩⟩,⟨⟨Z558,Z4511,Z558,Z558⟩,⟨(R u29 Z1567 29),Z5443,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,(R (R Z5832 u39 39) u103 103),Z2522,Z2522⟩,⟨(R Z3181 u64 64),(R (R (R Z7030 u64 64) u70 70) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z962,(R (R Z4647 u39 39) u103 103),Z962,Z962⟩,⟨Z1827,Z5536,Z1827,Z1827⟩,⟨Z2672,(R Z6146 u71 71),Z2672,Z2672⟩,⟨Z3496,Z7388,Z3496,Z3496⟩⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z5241,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u106 Z2179 106),Z5639,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2835,(R Z6570 u104 104),Z2835,Z2835⟩,⟨Z3763,(R Z7733 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4308,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1470 29),Z5372,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z5762 u39 39) u103 103),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3035,(R (R Z6834 u28 28) u68 68),Z3035,Z3035⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4553,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5467,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),Z5864,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3263,(R Z7105 u71 71),Z3263,Z3263⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4722,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1858,Z5558,Z1858,Z1858⟩,⟨Z2734,Z6270,Z2734,Z2734⟩,⟨Z3568,Z7547,Z3568,Z3568⟩⟩,⟨⟨(R u93 Z1281 93),Z5266,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2223,Z5666,Z2223,Z2223⟩,⟨(R u88 Z2873 88),(R Z6616 u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩,⟨Z3823,Z7782,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z4364,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1493 93),(R (R Z5392 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2440,Z5786,Z2440,Z2440⟩,⟨Z3055,(R (R (R (R Z6862 u64 64) u68 68) u104 104) u128 128),Z3055,Z3055⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4588,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1736 u42 42),Z5494,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2602 113),(R Z5992 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3351,(R (R (R (R Z7151 u64 64) u71 71) u104 104) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z1091,Z5206,Z1091,Z1091⟩,⟨Z1945,Z5583,Z1945,Z1945⟩,⟨Z2768,(R Z6420 u104 104),Z2768,Z2768⟩,⟨Z3632,(R (R (R Z7611 u64 64) u104 104) u128 128),Z3632,Z3632⟩⟩,⟨⟨Z1344,(R (R Z5286 u39 39) u103 103),Z1344,Z1344⟩,⟨Z2250,(R (R Z5686 u39 39) u103 103),Z2250,Z2250⟩,⟨(R Z2967 u42 42),Z6676,(R Z2967 u42 42),(R Z2967 u42 42)⟩,⟨Z3868,Z7823,Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26784 ok26784)
