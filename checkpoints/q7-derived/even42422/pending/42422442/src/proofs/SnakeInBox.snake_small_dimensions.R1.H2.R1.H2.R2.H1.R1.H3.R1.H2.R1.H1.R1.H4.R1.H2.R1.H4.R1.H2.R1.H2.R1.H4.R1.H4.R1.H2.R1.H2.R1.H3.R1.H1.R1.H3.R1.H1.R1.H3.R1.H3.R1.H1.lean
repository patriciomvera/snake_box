import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s33188 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 82472901722126) (lf 57349)) (node (lf 1044936280432230564) (lf 918828892922937388) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1646665) (lf 138550545711156) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 1130534357749841932) (lf 16040911047) (lf 16040911047))) (node (node (lf 4899086345) (lf 3490121) (lf 9002839852772854530070) (lf 4899086345)) (node (lf 35737416622097) (lf 1117002666804314147) (lf 35737416622097) (lf 35737416622097)) (node (lf 132506252353741) (lf 139654083887216) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 891797948437413910) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161207443) (lf 3342711) (lf 134152767569976) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 13690830864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711852233) (lf 9150404814656219037748) (lf 16711852233) (lf 16711852233)) (node (lf 9298276040563618513108) (lf 1130531062167699512) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15033958556) (lf 1116978477548462108) (lf 15033958556) (lf 15033958556)) (node (lf 4094074925) (lf 116558702215196) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 1144050653250650190) (lf 1843297) (lf 1843297)) (node (lf 2056435) (lf 16375832692) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597579) (lf 3457325) (lf 108861181181966) (lf 1597579)) (node (lf 26941055131685) (lf 1080959575597277230) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512009) (lf 116561118134336) (lf 13490512009) (lf 13490512009)) (node (lf 16175145191) (lf 891797947900542990) (lf 16175145191) (lf 16175145191))) (node (node (lf 42333143932939) (lf 3539285) (lf 135249997512726) (lf 42333143932939)) (node (lf 16174686381) (lf 1144026468625399884) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 9150404810258172526636) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171752) (lf 882795697320525860) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 117110136348821) (lf 3359103) (lf 1098992671576195142) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 1135001672419213328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 7379562420672666271798) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113039213253971786519593014) (lf 1130531062973005892) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 88255274414894044026257412) (lf 12215148598) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 7896026204447548293148) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 10402881644) (lf 1892581) (lf 1892581)) (node (lf 14093884496544365527102) (lf 82472499068936) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 9002758786880050085908) (lf 11074084997)) (node (lf 96768634421388) (lf 1116991674574110772) (lf 96768634421388) (lf 96768634421388)) (node (lf 7181295691) (lf 13690847308) (lf 7181295691) (lf 7181295691)) (node (lf 15772246187) (lf 1130485979774369812) (lf 15772246187) (lf 15772246187))) (node (node (lf 774704907278172292) (lf 3514795) (lf 135251071254566) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 1117010368419266646) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295802005) (lf 9372026947921477763116) (lf 14295802005) (lf 14295802005)) (node (lf 16443662547) (lf 138002669289510) (lf 16443662547) (lf 16443662547))) (node (node (lf 117657878806662) (lf 107214061027344) (lf 16376266868) (lf 117657878806662)) (node (lf 16711622839) (lf 1144014369366392848) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 9150666024534118629430) (lf 1810525) (lf 1810525)) (node (lf 9372063017957968363734) (lf 108862053908550) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10847144912192639614982) (lf 14228414548) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 112161729380396) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 891797947497889800) (lf 7315726437) (lf 7315726437)) (node (lf 3482023) (lf 1107999866670202888) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 9003056024455457079316) (lf 4764917767)) (node (lf 131403519221927) (lf 1116999922186387510) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793800333) (lf 123159530176596) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824868412175078228012) (lf 137998642282516) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9346855575561) (lf 3195245) (lf 135251742343216) (lf 9346855575561)) (node (lf 134702591025317) (lf 1144052854756982908) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134423) (lf 963865983540903982) (lf 14430134423) (lf 14430134423)) (node (lf 68727329300533) (lf 138002669371440) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 221195) (lf 774708756574732316) (lf 221195) (lf 221195)) (node (lf 94905178124558540946620442) (lf 139646433083408) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353237) (lf 9298122893429356281928) (lf 16980353237) (lf 16980353237)) (node (lf 16712130805) (lf 1704091) (lf 16712130805) (lf 16712130805))) (node (node (lf 11879637129) (lf 16643981379) (lf 11879637129) (lf 11879637129)) (node (lf 112713432342661) (lf 117659421818926) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 698140415009931276) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 828739304498331660) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 6789194530728616263694) (lf 77978150488493595035746308)) (node (lf 1044936280432214152) (lf 963864889196724268) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 57729259970569) (lf 112162400469046) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 10403020812) (lf 15503777959) (lf 15503777959))) (node (node (lf 109960357789828) (lf 3457357) (lf 8560172038198548529174) (lf 109960357789828)) (node (lf 62126769446957) (lf 1135017065582231619) (lf 62126769446957) (lf 62126769446957)) (node (lf 131956429430988) (lf 6641611587432091074604) (lf 131956429430988) (lf 131956429430988)) (node (lf 140203773452463) (lf 137998776500246) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1946329107) (lf 3449251) (lf 108864805060676) (lf 1946329107)) (node (lf 135802505339063) (lf 15033171984) (lf 135802505339063) (lf 135802505339063)) (node (lf 136353804878024) (lf 7527172400960118521908) (lf 136353804878024) (lf 136353804878024)) (node (lf 9298262528114529304756) (lf 1098979474550980664) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 319523) (lf 1144000075715338268) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 138548935098396) (lf 8389107757) (lf 8389107757)) (node (lf 193520556818524) (lf 9298239993616737894484) (lf 193520556818524) (lf 193520556818524)) (node (lf 14020088513050675347516) (lf 630578721870413832) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1089541) (lf 3408175) (lf 1107999867072856078) (lf 1089541)) (node (lf 59926403915789) (lf 1135014320159031342) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 136352327729216) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145189) (lf 1044920335231418382) (lf 16175145189) (lf 16175145189))) (node (node (lf 42334217707533) (lf 3473751) (lf 127554355527716) (lf 42334217707533)) (node (lf 1466419) (lf 138551552344142) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 8855337969871575646252) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192074449) (lf 90170356236324) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954862087049461892) (lf 3473791) (lf 13288439878) (lf 954862087049461892)) (node (lf 4362543159) (lf 1080959575597105168) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 7896107283534492270646) (lf 2056413) (lf 2056413)) (node (lf 136905775538359) (lf 1130534361507938372) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12148056197) (lf 12886237248) (lf 12148056197) (lf 12148056197)) (node (lf 1581121) (lf 9298077833243826683932) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 639585915689353224) (lf 1876131) (lf 1876131)) (node (lf 1148555360443678910) (lf 936845488643506184) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 9002839851673342902292) (lf 13221601413)) (node (lf 61026184060967) (lf 1144013272338382900) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 131955086458956) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 1130494775867523092) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7527046286980775231620) (lf 3228003) (lf 101166881374256) (lf 7527046286980775231620)) (node (lf 31339638464533) (lf 1117024657037197347) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 7379517380278345973806) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 1071947981182058534) (lf 16309182643) (lf 16309182643))) (node (node (lf 963870385950048390) (lf 112163272884240) (lf 134155988795496) (lf 963870385950048390)) (node (lf 16711688377) (lf 1135012667535654928) (lf 16711688377) (lf 16711688377)) (node (lf 6510321693) (lf 1135012667535769664) (lf 6510321693) (lf 6510321693)) (node (lf 9372063017957162926262) (lf 1130538759688732742) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 15503581351) (lf 14362001475) (lf 15503581351) (lf 15503581351)) (node (lf 1614019) (lf 123156845821996) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1130531058946473992) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 134149546344456) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 134150351650836) (lf 11208302727)) (node (lf 105015105872015) (lf 1144021519950659638) (lf 105015105872015) (lf 105015105872015)) (node (lf 990906280989769868) (lf 139652204838996) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826572574767) (lf 1130537656821645332) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10035244958226898321416) (lf 3285391) (lf 107764488110136) (lf 10035244958226898321416)) (node (lf 1098979476296319140) (lf 774704900767711248) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14430036119) (lf 8855401021365870575662) (lf 14430036119) (lf 14430036119)) (node (lf 136905641320661) (lf 1071953478740197424) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1286173) (lf 878301993364799516) (lf 1286173) (lf 1286173)) (node (lf 2056383) (lf 1135039055815114768) (lf 2056383) (lf 2056383)) (node (lf 16980353181) (lf 8855392030659290234956) (lf 16980353181) (lf 16980353181)) (node (lf 16712114409) (lf 1130538761970434152) (lf 16712114409) (lf 16712114409))) (node (node (lf 15637733513) (lf 16912449603) (lf 15637733513) (lf 15637733513)) (node (lf 8412670170696942895236) (lf 138550143057966) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 1130494775330652172) (lf 7047274535) (lf 7047274535)) (node (lf 3391763) (lf 114358605414412) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 7305739393590442262542) (lf 1335429)) (node (lf 3154468875) (lf 1144021519279570988) (lf 3154468875) (lf 3154468875)) (node (lf 1477237857281671176) (lf 123157516910646) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 66528037642341) (lf 738675560569667598) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476770955) (lf 3408207) (lf 1044949472826425366) (lf 11476770955)) (node (lf 11216124826914795126800) (lf 954875276826345539) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7718215763) (lf 7379508371979579588652) (lf 7718215763) (lf 7718215763)) (node (lf 1144046262788374702) (lf 1130538756467507222) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5704687637) (lf 3219847) (lf 1098992671441977412) (lf 5704687637)) (node (lf 100617327796375) (lf 17046683664) (lf 100617327796375) (lf 100617327796375)) (node (lf 761939) (lf 7822338320538517733428) (lf 761939) (lf 761939)) (node (lf 66528440377399) (lf 12349300792) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1368227) (lf 13087637548) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 8855220867485170778140) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 9372063014101892137072) (lf 1843421) (lf 1843421)) (node (lf 16980590836) (lf 9076437670186895654920) (lf 16980590836) (lf 16980590836)))) (node (node (node (lf 4630585349) (lf 3178801) (lf 130851414065166) (lf 4630585349)) (node (lf 90673421238059478307602444) (lf 878307492533633076) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15638077641) (lf 13422411848) (lf 15638077641) (lf 15638077641)) (node (lf 16712081641) (lf 1130534357884059662) (lf 16712081641) (lf 16712081641))) (node (node (lf 81000834017453136196747268) (lf 3440987) (lf 101166210285606) (lf 81000834017453136196747268)) (node (lf 7717969971) (lf 1117009266760155220) (lf 7717969971) (lf 7717969971)) (node (lf 12544308438262509879316) (lf 9298077842039919706156) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1085498367650955440) (lf 16845668388) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5838659603) (lf 107212852920336) (lf 1071984268622545000) (lf 5838659603)) (node (lf 66524816023605) (lf 1116991671687872528) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056415) (lf 9371846809433940754486) (lf 2056415) (lf 2056415)) (node (lf 136905775308983) (lf 13153894427) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125906229502117) (lf 13422362691) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 9150593952646429409308) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892515) (lf 1130485978969063432) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 936856483759947784) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3506491) (lf 9076680871163843870740) (lf 1105927)) (node (lf 61026049777679) (lf 918834390481076278) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601153092) (lf 14227767374) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68727060930637) (lf 882790749048438804) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43433863553039) (lf 3178857) (lf 1044949474571255856) (lf 43433863553039)) (node (lf 93089501971846011145191444) (lf 1135039055815114819) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426780905495) (lf 8855256906177794457646) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528306159701) (lf 11140382747) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 3825377289) (lf 131954482479120) (lf 134156391448686) (lf 3825377289)) (node (lf 499755) (lf 1080973869248479248) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 9150548936441364922432) (lf 8389369933) (lf 8389369933)) (node (lf 66528440393785) (lf 16846028908) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 100617059360903) (lf 15033172035) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 139649520484396) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1130534357481406472) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 78074720927756) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 8781397859094644441110) (lf 13355835527)) (node (lf 8781505959783715651750) (lf 1135014321366990912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028197523471) (lf 138552827412566) (lf 61028197523471) (lf 61028197523471)) (node (lf 61030076637231) (lf 9933119508) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1225005488064790536) (lf 3482023) (lf 114361558204472) (lf 1225005488064790536)) (node (lf 1499191) (lf 954848888546885648) (lf 1499191) (lf 1499191)) (node (lf 15101255893) (lf 9371954891426951331886) (lf 15101255893) (lf 15101255893)) (node (lf 139104933028053) (lf 11811553307) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663780156267462668) (lf 900827138327379996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 94568469331996) (lf 1400987) (lf 1400987)) (node (lf 8523620447) (lf 8855446073854818779212) (lf 8523620447) (lf 8523620447)) (node (lf 1121531563521933496) (lf 138004682096748) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416491657) (lf 17047249022) (lf 12416491657) (lf 12416491657)) (node (lf 98531217785703672605851654) (lf 109963242962996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 882790748511567884) (lf 7986798663) (lf 7986798663)) (node (lf 3408153) (lf 9002677718788222386190) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 101164599672846) (lf 1335431)) (node (lf 11745452171) (lf 900827139535339566) (lf 11745452171) (lf 11745452171)) (node (lf 14027399367) (lf 139650191573046) (lf 14027399367) (lf 14027399367)) (node (lf 13282196222757368004680) (lf 1130500273023090702) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7453250302387237781643) (lf 3375445) (lf 13959872534) (lf 7453250302387237781643)) (node (lf 12953460911) (lf 1135019267223158860) (lf 12953460911) (lf 12953460911)) (node (lf 16309215443) (lf 9371756731943835041836) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 747687708499165220) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108525670547) (lf 3441021) (lf 13154222148) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 94563234840592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 8265105214304626065460) (lf 778315) (lf 778315)) (node (lf 69826975260759) (lf 1130512371275055172) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10773132750418740527108) (lf 12080021539) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523341879) (lf 7822230220953321111580) (lf 8523341879) (lf 8523341879)) (node (lf 827459) (lf 137999849668635) (lf 827459) (lf 827459)) (node (lf 2089087) (lf 6124994647185017716744) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 9002686729286012026900) (lf 4630683653)) (node (lf 792728653582860428) (lf 954862087988478004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1663051) (lf 131954818023496) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 10403037198) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 3408225) (lf 114360350244902) (lf 95118293049477)) (node (lf 16308936883) (lf 1135023662652096579) (lf 16308936883) (lf 16308936883)) (node (lf 14295916693) (lf 9298113870836938735660) (lf 14295916693) (lf 14295916693)) (node (lf 1990771) (lf 882796796832153638) (lf 1990771) (lf 1990771))) (node (node (lf 10256777044238822162438) (lf 94568939094032) (lf 130855843250284) (lf 10256777044238822162438)) (node (lf 12416639157) (lf 100060793061392) (lf 12416639157) (lf 12416639157)) (node (lf 1728667) (lf 9371909859828724056118) (lf 1728667) (lf 1728667)) (node (lf 140204310323415) (lf 114362498113606) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 56628540203047) (lf 13691805772) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575601) (lf 98967589650476) (lf 12953575601) (lf 12953575601)) (node (lf 1990851) (lf 882780298318929928) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 1044949471886901256) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 1044949472692207636) (lf 4764803079)) (node (lf 91277957943850287122169870) (lf 1008906383028650038) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082829) (lf 16643981390) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 114359612375060) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95667109314694) (lf 3342697) (lf 127555160834096) (lf 95667109314694)) (node (lf 101716973740197) (lf 1135043456478969976) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248573974) (lf 7527172397661583638574) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727597867093) (lf 882802294390292528) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 153935386148872) (lf 139651063988240) (lf 153935386148872) (lf 153935386148872)) (node (lf 516139) (lf 1135019264605519888) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 9372062987713613070400) (lf 15101305037) (lf 15101305037)) (node (lf 13872496543863466164280) (lf 138005085552756) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416508069) (lf 16107044931) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115941660810297348) (lf 109962840309806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 16845438984) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 936839991353720844) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 8781442895090918227990) (lf 7305658333200028598407)) (node (lf 1450033) (lf 954873085252239432) (lf 1450033) (lf 1450033)) (node (lf 12322920488879339945998) (lf 138553498501216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 69826438094895) (lf 1130494776001740822) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10134659219) (lf 3277173) (lf 13960151096) (lf 10134659219)) (node (lf 65424767508503) (lf 12080021520) (lf 65424767508503) (lf 65424767508503)) (node (lf 16711950551) (lf 9372062977818008420398) (lf 16711950551) (lf 16711950551)) (node (lf 136905641074869) (lf 1130511270958104632) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 990878240020267148) (lf 954852741669879836) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575925) (lf 105563585773596) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 1080981565829988430) (lf 15101321431) (lf 15101321431)) (node (lf 1007731) (lf 1130537662861443182) (lf 1007731) (lf 1007731))) (node (node (lf 15637881009) (lf 819749701120606252) (lf 15637881009) (lf 15637881009)) (node (lf 963880284776317062) (lf 117659824472116) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 114359612309516) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 6493929531958414721038) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90119) (lf 3522845) (lf 8781388847497343172622) (lf 90119)) (node (lf 1044931881714614408) (lf 918841537910636588) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259987013) (lf 139650057355316) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1098963530625744908) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205138888510980100) (lf 3539273) (lf 9076626829067826954262) (lf 9740205138888510980100)) (node (lf 62126769446959) (lf 1117002669690388552) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353737) (lf 138555109113976) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058031) (lf 1130512368188047382) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161436819) (lf 3375481) (lf 135252279214136) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 638992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950537) (lf 7822284277342989189172) (lf 16711950537) (lf 16711950537)) (node (lf 9298276040563618513076) (lf 138001058201656) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1835200) (lf 1116999920441557020) (lf 1835200) (lf 1835200)) (node (lf 4094074909) (lf 117658213859356) (lf 4094074909) (lf 4094074909)) (node (lf 193520556818524) (lf 1144052852273938510) (lf 193520556818524) (lf 193520556818524)) (node (lf 2056427) (lf 16846323828) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335443) (lf 3506477) (lf 114358739632142) (lf 1335443)) (node (lf 26941055082509) (lf 1080971124630487086) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 117660629778496) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016103) (lf 1130512367651176462) (lf 16712016103) (lf 16712016103))) (node (node (lf 24740152582149) (lf 3359063) (lf 107763145932836) (lf 24740152582149)) (node (lf 132504104607917) (lf 117660831105102) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327135158341) (lf 9150449846254446313516) (lf 64327135158341) (lf 64327135158341)) (node (lf 1657386792662171696) (lf 891802896575283236) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 810733704834072708) (lf 3383707) (lf 1107999870830952518) (lf 810733704834072708)) (node (lf 1515577) (lf 900815587817930768) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 7896071254737473241142) (lf 1827037) (lf 1827037)) (node (lf 113038991888536552793096246) (lf 107762542280772) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12148121765) (lf 12214362166) (lf 12148121765) (lf 12148121765)) (node (lf 12819292335) (lf 8264961085922410414108) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 138005084799003) (lf 1925349) (lf 1925349)) (node (lf 115457101795695841518534718) (lf 7305658325498614562824) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 91269397528596) (lf 13221568645)) (node (lf 1433647) (lf 1116999922052169780) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 116561923440716) (lf 15772262603) (lf 15772262603)) (node (lf 1126030764498567338) (lf 738675560972320788) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 918820095354028164) (lf 3539297) (lf 936849889374437424) (lf 918820095354028164)) (node (lf 1482805) (lf 1135024766928781398) (lf 1482805) (lf 1482805)) (node (lf 16443416725) (lf 7379508373079091216430) (lf 16443416725) (lf 16443416725)) (node (lf 16443662515) (lf 1130531060959739942) (lf 16443662515) (lf 16443662515))) (node (node (lf 117659959222418) (lf 100066497314832) (lf 16510484598) (lf 117659959222418)) (node (lf 12953526453) (lf 105558351282192) (lf 12953526453) (lf 12953526453)) (node (lf 6510321749) (lf 9372026953419035902006) (lf 6510321749) (lf 6510321749)) (node (lf 9372063017957968363702) (lf 138001997725766) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88859811120685952352403462) (lf 14227767363) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 11543363628) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1130512367248523272) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 13959757832) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 127553281785876) (lf 4765048839)) (node (lf 131403519221903) (lf 1135007172595253302) (lf 131403519221903) (lf 131403519221903)) (node (lf 990906280989769924) (lf 131955623329876) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1957999) (lf 1071941933398343700) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 3244397) (lf 7305793459875714990136) (lf 26939175854093)) (node (lf 134702591025301) (lf 1144052852273938499) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967038151) (lf 1008901980485697582) (lf 14967038151) (lf 14967038151)) (node (lf 68727329169461) (lf 1130531061630828592) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286299) (lf 878296495806578716) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 1117009263874179088) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 9371909869724328706120) (lf 14832803997) (lf 14832803997)) (node (lf 136905775554745) (lf 2056400) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15637815463) (lf 16644595832) (lf 15637815463) (lf 15637815463)) (node (lf 8412670172896167502018) (lf 123156980039726) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 1130485979237498892) (lf 7449944167) (lf 7449944167)) (node (lf 3490065) (lf 936856484028383244) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 936845489046159374) (lf 1106053)) (node (lf 1400875) (lf 1080971124496269356) (lf 1400875) (lf 1400875)) (node (lf 1477220814650114056) (lf 12214452278) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9076870068535266164902) (lf 16845471756) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3490125) (lf 107762206408726) (lf 1006739467)) (node (lf 62125695672337) (lf 1135017070347386952) (lf 62125695672337) (lf 62125695672337)) (node (lf 131956429430984) (lf 7379481350381815316524) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788374758) (lf 1071941933532561430) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1946329093) (lf 3506553) (lf 1044949475913433156) (lf 1946329093)) (node (lf 101717107859607) (lf 16107044880) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354475983048) (lf 7822320306140008218676) (lf 136354475983048) (lf 136354475983048)) (node (lf 9298276040562678857908) (lf 1130537659237564472) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 352291) (lf 1144021518205829148) (lf 352291) (lf 352291)) (node (lf 8389107741) (lf 139648446742556) (lf 8389107741) (lf 8389107741)) (node (lf 23623114846) (lf 9150666042126304673878) (lf 23623114846) (lf 23623114846)) (node (lf 14020088513050675216444) (lf 76974940848136) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 872488965) (lf 3457327) (lf 13959806990) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 1144009973803499566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 138551351017536) (lf 15638012101) (lf 15638012101)) (node (lf 16712016101) (lf 1130531059349127182) (lf 16712016101) (lf 16712016101))) (node (node (lf 42334217805837) (lf 3490135) (lf 134151425392676) (lf 42334217805837)) (node (lf 3691421747) (lf 139648916504654) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 7822338316140471222316) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507191877809) (lf 1130537657895387172) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 954862087519248516) (lf 3506559) (lf 134153707094086) (lf 954862087519248516)) (node (lf 66524816023607) (lf 918833285130780688) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810587) (lf 8855337975369133785142) (lf 1810587) (lf 1810587)) (node (lf 140204444672215) (lf 1098986071620747332) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15369412773) (lf 12885450816) (lf 15369412773) (lf 15369412773)) (node (lf 11806208975238779568176) (lf 1008892084881047580) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 698136016694919176) (lf 1925351) (lf 1925351)) (node (lf 1148555360443547838) (lf 96766150443016) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 101165002326036) (lf 11074183301)) (node (lf 61027123601455) (lf 1144021519816441908) (lf 61027123601455) (lf 61027123601455)) (node (lf 59928551710789) (lf 136353133035596) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478765) (lf 1130500273425743892) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 918828892453707908) (lf 3260771) (lf 936856486444302384) (lf 918828892453707908)) (node (lf 64325255864357) (lf 1117024659922944112) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426781003847) (lf 819750794927980590) (lf 65426781003847) (lf 65426781003847)) (node (lf 9224480056519836713138) (lf 1130534359494672422) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675913) (lf 116553870237712) (lf 135255500439656) (lf 1543675913)) (node (lf 1116998273120780468) (lf 1144019866924613648) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6241820749) (lf 1144019866924728384) (lf 6241820749) (lf 6241820749)) (node (lf 9372058511608756486326) (lf 13288824902) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12282290311) (lf 14362894422) (lf 12282290311) (lf 12282290311)) (node (lf 1630403) (lf 131952938975276) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 85221278842888) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 135249057988616) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 135249863294996) (lf 13355786375)) (node (lf 131404458746023) (lf 918841539252813888) (lf 131404458746023) (lf 131404458746023)) (node (lf 990904631520952460) (lf 123159664394326) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856700463) (lf 1130538756333289492) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1224988445433233416) (lf 3375473) (lf 936857586492817464) (lf 1224988445433233416)) (node (lf 1098979476296319124) (lf 810733698323546128) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16577650839) (lf 9371909855430677545006) (lf 16577650839) (lf 16577650839)) (node (lf 136905641320629) (lf 1130534360165761072) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478164980977407000588) (lf 864780749122306076) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466539) (lf 1135043453861691408) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 9298113888429124780108) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 15570526312) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416589989) (lf 16913031292) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172895966150788) (lf 139649654702126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 792718755963994124) (lf 7986864231) (lf 7986864231)) (node (lf 3277077) (lf 1071971069919608844) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 936849887092736014) (lf 1597573)) (node (lf 11745468587) (lf 819750800632234030) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 131953610063926) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642313) (lf 747682759824424974) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624254603) (lf 3440975) (lf 114359276503062) (lf 13624254603)) (node (lf 11879702701) (lf 1080976071694614604) (lf 11879702701) (lf 11879702701)) (node (lf 14430150867) (lf 7527082324569524437036) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788341934) (lf 10066550806) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 46732801187861) (lf 3375485) (lf 1107999870696734788) (lf 46732801187861)) (node (lf 105015642742935) (lf 810742494416699408) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 954862082686828596) (lf 761931) (lf 761931)) (node (lf 69827109511255) (lf 16845832248) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1400995) (lf 11678277678) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 7379508363183486566428) (lf 4362592303) (lf 4362592303)) (node (lf 1843409) (lf 137998104748044) (lf 1843409) (lf 1843409)) (node (lf 139105000128732) (lf 78074452492296) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 134149948997646) (lf 2483134469)) (node (lf 97318390292645) (lf 900827139937992756) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399305) (lf 116561655005256) (lf 14027399305) (lf 14027399305)) (node (lf 16175145161) (lf 1130537656418992142) (lf 16175145161) (lf 16175145161))) (node (node (lf 95118293049483) (lf 3539291) (lf 936856485773213734) (lf 95118293049483)) (node (lf 92487031301390908245950482) (lf 1117009263874179139) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308434414017740820) (lf 1080958476085739564) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507124760752) (lf 792724804284579878) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3691175943) (lf 1335312) (lf 1099005866386817128) (lf 3691175943)) (node (lf 8120639541) (lf 1135006070465789968) (lf 8120639541) (lf 8120639541)) (node (lf 1826971) (lf 8265096208204882935862) (lf 1826971) (lf 1826971)) (node (lf 140204310421719) (lf 13154607172) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412526040113556504708) (lf 13423370312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047669808) (lf 9371954881531346681884) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990891) (lf 738675560167014408) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 107761266884616) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3522875) (lf 107762072190996) (lf 1006706695)) (node (lf 91276186993368266130636814) (lf 100060793167926) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249052438445024641036) (lf 14362001486) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930605) (lf 1130511268542185492) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961448974183116652550) (lf 3211625) (lf 114361021333552) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 1135039060579942512) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672326) (lf 9150404811357684154414) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329415253) (lf 11141341222) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 153933104447496) (lf 136347495456784) (lf 135256305746036) (lf 153933104447496)) (node (lf 499739) (lf 1135017065582231568) (lf 499739) (lf 499739)) (node (lf 6241755165) (lf 9371909865326282195008) (lf 6241755165) (lf 6241755165)) (node (lf 66528440295481) (lf 130855843618926) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 127005875364007) (lf 15033983072) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412161093) (lf 98967723868206) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1130537656016338952) (lf 16443580645) (lf 16443580645)) (node (lf 3358987) (lf 7231790286609372577804) (lf 3358987) (lf 3358987)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 91269531746326) (lf 11208417415)) (node (lf 8781442908838841073806) (lf 1144019869408149568) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920488879339946054) (lf 139652339056726) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 69826438291535) (lf 16845537300) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1543675923) (lf 3539313) (lf 1071971072872398904) (lf 1543675923)) (node (lf 65424767508531) (lf 1134992876326060048) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430150857) (lf 9150666020136072118318) (lf 14430150857) (lf 14430150857)) (node (lf 139104933028021) (lf 11812429872) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537312397) (lf 918820090991370268) (lf 10537312397) (lf 10537312397)) (node (lf 2056363) (lf 95667980976156) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 9298167931624653324364) (lf 6376054863) (lf 6376054863)) (node (lf 2056315) (lf 138005084799084) (lf 2056315) (lf 2056315))) (node (node (lf 15637880997) (lf 783720904101576748) (lf 15637880997) (lf 15637880997)) (node (lf 98531217821732469624815622) (lf 112162266251316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 1130511268005314572) (lf 7986798631) (lf 7986798631)) (node (lf 3424537) (lf 9076464695083194810382) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 9002893891570336563214) (lf 1597575)) (node (lf 15772016811) (lf 918841538044854318) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035271) (lf 109964048269376) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196226605860044872) (lf 1130504671069667342) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1155085) (lf 3391829) (lf 127553416003606) (lf 1155085)) (node (lf 16174686383) (lf 1135019264605519939) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 7084369473998944649260) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946225) (lf 792723704772952100) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136283283) (lf 3473789) (lf 1044949476047650886) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 954857684640038928) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778267) (lf 9150593965840568942644) (lf 778267) (lf 778267)) (node (lf 69826975260727) (lf 114362363895876) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10773348927599370608674) (lf 12080930868) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523341871) (lf 8264952078723155656732) (lf 8523341871) (lf 8523341871)) (node (lf 942187) (lf 138000520839195) (lf 942187) (lf 942187)) (node (lf 14093884496544902529118) (lf 7305586267904576503816) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 82473304375316) (lf 4630814725)) (node (lf 96768634470564) (lf 954870335466537012) (lf 96768634470564) (lf 96768634470564)) (node (lf 5302231115) (lf 136352864600136) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133265261412394) (lf 9530466318) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112710479093893) (lf 3440993) (lf 13960003622) (lf 112710479093893)) (node (lf 12282388627) (lf 1135023667417153620) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319253) (lf 8855446056262632734764) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986913395) (lf 1130511269750145062) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 94562496643088) (lf 1704044) (lf 118209782145171)) (node (lf 136901614297269) (lf 954863182198259728) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056395) (lf 9150593966940080570422) (lf 2056395) (lf 2056395)) (node (lf 140204310323383) (lf 138002669551686) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10846928735012479320070) (lf 1335374) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953526449) (lf 100067101294636) (lf 12953526449) (lf 12953526449)) (node (lf 1990819) (lf 882790748243132424) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 114358336978952) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 114359142285332) (lf 2617368583)) (node (lf 91277957943850287122137102) (lf 1080963977066709046) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 112713566560397) (lf 16912449614) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630988) (lf 138002669142036) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11678113930) (lf 3391851) (lf 11812044848) (lf 11678113930)) (node (lf 101716973740181) (lf 1135043453861691459) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038389123694614) (lf 8855337970971087274030) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727597867061) (lf 1130511270421233712) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269787) (lf 10940022812) (lf 1269787) (lf 1269787)) (node (lf 516123) (lf 116553870327824) (lf 516123) (lf 516123)) (node (lf 16980386013) (lf 9372081002112122585152) (lf 16980386013) (lf 16980386013)) (node (lf 1693419988264484920) (lf 135253890130038) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 11208532105) (lf 16107724912) (lf 11208532105) (lf 11208532105)) (node (lf 97926681115943859833552900) (lf 112161863598126) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 698136016963354636) (lf 16443547813) (lf 16443547813)) (node (lf 3244301) (lf 91268860657676) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3375433) (lf 9076590800270807924758) (lf 1122313)) (node (lf 35737416622125) (lf 963880284506996808) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322920488879339913230) (lf 139653010145376) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 110620845065368920025317422) (lf 1130500273559961622) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 3342709) (lf 127555697705016) (lf 12013707411)) (node (lf 30239992635415) (lf 12214255632) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711868617) (lf 7084369478396991160372) (lf 16711868617) (lf 16711868617)) (node (lf 139104664461525) (lf 891813891691561016) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15101075613) (lf 954848888547205148) (lf 15101075613) (lf 15101075613)) (node (lf 4362575917) (lf 109961632350236) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 1144031961552699470) (lf 17114603743) (lf 17114603743)) (node (lf 1007723) (lf 1130538762373087342) (lf 1007723) (lf 1007723))) (node (node (lf 15637815433) (lf 864785697394393132) (lf 15637815433) (lf 15637815433)) (node (lf 1035937878814244998) (lf 123157382692916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 1044920335097200652) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 936831195394785294) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548871) (lf 3178789) (lf 6789149494732342476814) (lf 548871)) (node (lf 1044936279761125512) (lf 94568939372588) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 40136939708425) (lf 105565330604086) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 1107970729880502284) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490004103) (lf 3375437) (lf 101165136543766) (lf 13490004103)) (node (lf 62125695688721) (lf 1117002666804314179) (lf 62125695688721) (lf 62125695688721)) (node (lf 123159329734856) (lf 139654620758136) (lf 123159329734856) (lf 123159329734856)) (node (lf 140203907735727) (lf 138002669158422) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 936857587298123844) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 14227767312) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159665344712) (lf 9150449850652492824628) (lf 123159665344712) (lf 123159665344712)) (node (lf 9298276040563618382004) (lf 1071957876786708536) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15033958556) (lf 1134992876326379548) (lf 15033958556) (lf 15033958556)) (node (lf 8389107765) (lf 131951865233436) (lf 8389107765) (lf 8389107765)) (node (lf 193520556818524) (lf 9298167936022699835476) (lf 193520556818524) (lf 193520556818524)) (node (lf 2072701) (lf 16846340214) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3522861) (lf 1071971070053826574) (lf 1597587)) (node (lf 59926672416805) (lf 1116988373153112110) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027399365) (lf 123158187999296) (lf 14027399365) (lf 14027399365)) (node (lf 15638257865) (lf 114359612325902) (lf 15638257865) (lf 15638257865))) (node (node (lf 24740957921293) (lf 3408215) (lf 108862657576996) (lf 24740957921293)) (node (lf 16174817457) (lf 131954482479182) (lf 16174817457) (lf 16174817457)) (node (lf 46734814781461) (lf 7527172396562072010796) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792662138928) (lf 1130512369127571492) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 954848892909928580) (lf 3408255) (lf 13960265798) (lf 954848892909928580)) (node (lf 3825655861) (lf 95662746484752) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 9150449851752004452406) (lf 1810643) (lf 1810643)) (node (lf 140204444672243) (lf 138001863508036) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11611185285) (lf 13087719478) (lf 11611185285) (lf 11611185285)) (node (lf 17114325175) (lf 7822320292945868685340) (lf 17114325175) (lf 17114325175)) (node (lf 1990885) (lf 2056219) (lf 1990885) (lf 1990885)) (node (lf 140204310388959) (lf 936839991085285384) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 936845489448812564) (lf 10000375941)) (node (lf 26941189349415) (lf 1135006073083625524) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 117661435084876) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930667) (lf 1130493676355878932) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 918828891447050372) (lf 3162467) (lf 9002839867066505691184) (lf 918828891447050372)) (node (lf 31339638579237) (lf 1117015860944044067) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 8264952088618760306734) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880275) (lf 91269867864102) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870385950048390) (lf 105564055535632) (lf 15570141288) (lf 963870385950048390)) (node (lf 136902151184565) (lf 954868679756480528) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510321741) (lf 8855337980866691924032) (lf 6510321741) (lf 6510321741)) (node (lf 9372063017957968232630) (lf 1130534361642156102) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12282355879) (lf 14228676692) (lf 12282355879) (lf 12282355879)) (node (lf 614467) (lf 116559775957036) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 114358336315400) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 127552476479496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9932996628) (lf 9597689991)) (node (lf 131403384971431) (lf 1135014320695902262) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 136353669906516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856897071) (lf 1130534358286712852) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 26939175854089) (lf 3309933) (lf 936856486981173304) (lf 26939175854089)) (node (lf 134702322458773) (lf 1144052856904466556) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038103) (lf 1116988373153202222) (lf 14967038103) (lf 14967038103)) (node (lf 112434676557187077582389300) (lf 96767426002992) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1269907) (lf 878297595318222876) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 1135023662652096528) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 9372062992111659581512) (lf 16980353229) (lf 16980353229)) (node (lf 16712130793) (lf 127553751580776) (lf 16712130793) (lf 16712130793))) (node (node (lf 12416508041) (lf 16912449571) (lf 12416508041) (lf 12416508041)) (node (lf 7822338331541218279556) (lf 131953073193006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986815079) (lf 738675560435449868) (lf 7986815079) (lf 7986815079)) (node (lf 3522833) (lf 936857583540027404) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 8781442890692871716878) (lf 1138821)) (node (lf 3154485291) (lf 1135001675037114412) (lf 3154485291) (lf 3154485291)) (node (lf 12101532526851584983048) (lf 116560447045686) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1908841) (lf 1130484879860072462) (lf 1908841) (lf 1908841))) (node (node (lf 80396297311661228071944203) (lf 3539277) (lf 936857584211116054) (lf 80396297311661228071944203)) (node (lf 62126769446929) (lf 1144024267454660680) (lf 62126769446929) (lf 62126769446929)) (node (lf 1080987069898653896) (lf 7527055302971760164908) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9372026984762366017710) (lf 1130534358420930582) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3557007381) (lf 3539321) (lf 114362363510852) (lf 3557007381)) (node (lf 135802102669479) (lf 16643981328) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354475966664) (lf 8265042163909842763828) (lf 136354475966664) (lf 136354475966664)) (node (lf 2023543) (lf 1130538758749208632) (lf 2023543) (lf 2023543))) (node (node (lf 417827) (lf 11544059948) (lf 417827) (lf 417827)) (node (lf 95509714830349899516968988) (lf 6641602571436743295004) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 23623114844) (lf 9372026971011221946454) (lf 23623114844) (lf 23623114844)) (node (lf 14020088513050138345532) (lf 936826796945555464) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 127552879132686) (lf 1409359877)) (node (lf 90673421184014633310388236) (lf 1144021519413788718) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13490495625) (lf 139650862661696) (lf 13490495625) (lf 13490495625)) (node (lf 15638241481) (lf 85221681496078) (lf 15638241481) (lf 15638241481))) (node (node (lf 80999653353768227677749252) (lf 3359067) (lf 135250937036836) (lf 80999653353768227677749252)) (node (lf 3557187603) (lf 139651063988302) (lf 3557187603) (lf 3557187603)) (node (lf 12544308438262509879364) (lf 8265060173910305767468) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507124957392) (lf 11006148635) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1237015) (lf 3539327) (lf 135253218738246) (lf 1237015)) (node (lf 8120639543) (lf 98961281417232) (lf 8120639543) (lf 8120639543)) (node (lf 1827027) (lf 9150485880549023481910) (lf 1827027) (lf 1827027)) (node (lf 140204444672183) (lf 1130537660042870852) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15369281669) (lf 13087801408) (lf 15369281669) (lf 15369281669)) (node (lf 11806208975238779568176) (lf 9150539909450900865052) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 698139315229851656) (lf 1990887) (lf 1990887)) (node (lf 1148555359906676926) (lf 936849886690082824) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 7305793440084505690132) (lf 13221666949)) (node (lf 61026184060943) (lf 864791194952532022) (lf 61026184060943) (lf 61026184060943)) (node (lf 42336231399437) (lf 138552156323916) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930661) (lf 828747553519894548) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171471) (lf 3309923) (lf 936857585955946544) (lf 1171471)) (node (lf 64325255864341) (lf 1117024657037197379) (lf 64325255864341) (lf 64325255864341)) (node (lf 47834326425623) (lf 7896026214343152943150) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007157) (lf 1130537658029604902) (lf 2007157) (lf 2007157))) (node (node (lf 3825393685) (lf 123156241842192) (lf 16375513196) (lf 3825393685)) (node (lf 516157) (lf 918844280247222288) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 9150539929242110165056) (lf 8389369941) (lf 8389369941)) (node (lf 2039929) (lf 16845946950) (lf 2039929) (lf 2039929))) (node (node (lf 15503646887) (lf 15033172003) (lf 15503646887) (lf 15503646887)) (node (lf 1663171) (lf 136350985551916) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 137997836976136) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 936826797213990924) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 6494001593950499291158) (lf 10134610055)) (node (lf 131403384938639) (lf 1080969474624847936) (lf 131403384938639) (lf 131403384938639)) (node (lf 990906280989720716) (lf 131955757547606) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826438324303) (lf 9932333076) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1225005488064806924) (lf 3408241) (lf 108863999754296) (lf 1225005488064806924)) (node (lf 1098977826827436180) (lf 819740897712504848) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804116066455) (lf 8855446057362144362542) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576213) (lf 1130537658700693552) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164998020038606868) (lf 878307490923020316) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466523) (lf 1144050653250650128) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 9150548943038434689100) (lf 6510338135) (lf 6510338135)) (node (lf 16712114361) (lf 16846225512) (lf 16712114361) (lf 16712114361))) (node (node (lf 11879620745) (lf 17046986878) (lf 11879620745) (lf 11879620745)) (node (lf 1630279) (lf 100067638165556) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 828747552983023628) (lf 7449927751) (lf 7449927751)) (node (lf 3211543) (lf 1098992667683880972) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 9002839848374808018958) (lf 1138823)) (node (lf 11611234443) (lf 864786796906020910) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 136351656640566) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044900) (lf 1130494775464869902) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624270987) (lf 3457359) (lf 1098992668354969622) (lf 13624270987)) (node (lf 106114751783085) (lf 1080976073842098252) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309199059) (lf 8855247897879028072492) (lf 16309199059) (lf 16309199059)) (node (lf 1144045712696983726) (lf 10403102742) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980840616371454885892) (lf 3391869) (lf 13960249412) (lf 83418980840616371454885892)) (node (lf 135801968320663) (lf 900814488306286608) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 8265096207105371308084) (lf 761883) (lf 761883)) (node (lf 69827109511223) (lf 891820483057057819) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1466531) (lf 11677491246) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 7527082315773431414812) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 137998641618964) (lf 843877) (lf 843877)) (node (lf 16980590812) (lf 936830095480487944) (lf 16980590812) (lf 16980590812)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 135249460641806) (lf 4630618117)) (node (lf 95119232770189) (lf 918833290969448500) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012041) (lf 117661166649416) (lf 15638012041) (lf 15638012041)) (node (lf 16712016073) (lf 1130538755930636302) (lf 16712016073) (lf 16712016073))) (node (node (lf 112710479093899) (lf 3318163) (lf 936857585284857894) (lf 112710479093899)) (node (lf 12282405043) (lf 1117009268907638868) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509764628) (lf 1135001672419491884) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1085498367650955440) (lf 1130500274633703462) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5838659591) (lf 548880) (lf 1108013065641574504) (lf 5838659591)) (node (lf 8120705081) (lf 1144013269854748688) (lf 8120705081) (lf 8120705081)) (node (lf 1728715) (lf 8855401025763917086774) (lf 1728715) (lf 1728715)) (node (lf 140204310421687) (lf 13154345028) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1368103) (lf 13691543628) (lf 1368103) (lf 1368103)) (node (lf 1441187618913452080) (lf 9298275991627431346204) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925315) (lf 1130494775062216712) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 936857583271591944) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3277117) (lf 936857584076898324) (lf 1543577607)) (node (lf 91277957943850287122169894) (lf 954863187500105782) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124504285601153036) (lf 15033172046) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 62129722466349) (lf 891797948303196180) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95667109314694) (lf 3260777) (lf 1071971072335527984) (lf 95667109314694)) (node (lf 93091568025198314593337364) (lf 1144046257687216240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12617996332616565440534) (lf 9371765740242601426990) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329415221) (lf 16845684774) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 153935386165268) (lf 138546787147792) (lf 153935386165268) (lf 153935386165268)) (node (lf 1007677) (lf 954875276826345488) (lf 1007677) (lf 1007677)) (node (lf 8389369885) (lf 9150666030031676768320) (lf 8389369885) (lf 8389369885)) (node (lf 66528306077753) (lf 138004682899566) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8486322024707295297670) (lf 16107044899) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042054213) (lf 100067235512366) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241477) (lf 1130538755527983112) (lf 15638241477) (lf 15638241477)) (node (lf 3391755) (lf 936830095748923404) (lf 3391755) (lf 3391755)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 6789194535126662774806) (lf 13355901063)) (node (lf 8781505959783715651726) (lf 918844288233209928) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322848423038629232654) (lf 131956428636256) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826438291503) (lf 738675561106538518) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3422724115) (lf 3391859) (lf 1098992670636671032) (lf 3422724115)) (node (lf 31339772698647) (lf 11543085072) (lf 31339772698647) (lf 31339772698647)) (node (lf 16711868629) (lf 9298239972726016966702) (lf 16711868629) (lf 16711868629)) (node (lf 136905641205973) (lf 16845766704) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14832345237) (lf 918841536836894748) (lf 14832345237) (lf 14832345237)) (node (lf 2056347) (lf 98966515908636) (lf 2056347) (lf 2056347)) (node (lf 8523604055) (lf 1135023662652096590) (lf 8523604055) (lf 8523604055)) (node (lf 1024123) (lf 1269868) (lf 1024123) (lf 1024123))) (node (node (lf 15637717129) (lf 878297596391964716) (lf 15637717129) (lf 15637717129)) (node (lf 98531217821735768159698950) (lf 12080234548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 891797947766325260) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 81373390077966) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 107761669537806) (lf 1204363)) (node (lf 8633859947400709554314) (lf 107214061289518) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 112163071557696) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196226605860028488) (lf 882790748645785614) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 15944059559947) (lf 3424597) (lf 130851950936086) (lf 15944059559947)) (node (lf 132504104607919) (lf 1135019269370642508) (lf 132504104607919) (lf 132504104607919)) (node (lf 16309182611) (lf 7527091331768779194412) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913457) (lf 828752501791981604) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516339626117) (lf 3506557) (lf 114362497728582) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 1080958476085461008) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680011) (lf 9298167918430513791028) (lf 680011) (lf 680011)) (node (lf 69826975162455) (lf 138002669535300) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 10773348923200854310916) (lf 12080144436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575607) (lf 9150395794262824747036) (lf 12953575607) (lf 12953575607)) (node (lf 876611) (lf 138001057775643) (lf 876611) (lf 876611)) (node (lf 14093884496544902529086) (lf 936831194992132104) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 90169885884436) (lf 9463472261)) (node (lf 96768634470540) (lf 963877534721294388) (lf 96768634470540) (lf 96768634470540)) (node (lf 7181279307) (lf 138551887888456) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 16845488142) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835717) (lf 3473761) (lf 127554489745446) (lf 112711552835717)) (node (lf 16308953267) (lf 1144030864524427348) (lf 16308953267) (lf 16308953267)) (node (lf 14832803989) (lf 9298167914032467279916) (lf 14832803989) (lf 14832803989)) (node (lf 111830139851395719213236274) (lf 891803996086911014) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118209782145159) (lf 107213926793232) (lf 1099009164921700462) (lf 118209782145159)) (node (lf 12953526455) (lf 1116992771199516688) (lf 12953526455) (lf 12953526455)) (node (lf 1663131) (lf 9298167919530025418806) (lf 1663131) (lf 1663131)) (node (lf 140204310192311) (lf 1044943975603830854) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10847144912193109418018) (lf 639043) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 106115624272048) (lf 105564659515436) (lf 106115624272048) (lf 106115624272048)) (node (lf 8929278100447367282850) (lf 1130511267736879112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3416479) (lf 1071971069651173384) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 1107999867475509268) (lf 4764852231)) (node (lf 97318524510375) (lf 1116992774085738550) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510062301381) (lf 17046683726) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824881924623630630956) (lf 1044920335634071572) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11678113926) (lf 3506539) (lf 130853695766576) (lf 11678113926)) (node (lf 99517816152213) (lf 1135043458626453624) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134471) (lf 9298059828740921819182) (lf 14430134471) (lf 14430134471)) (node (lf 66528305913909) (lf 1130512369932877872) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 237595) (lf 10469531676) (lf 237595) (lf 237595)) (node (lf 1007679) (lf 131948912164880) (lf 1007679) (lf 1007679)) (node (lf 15101304989) (lf 7822338331533634011208) (lf 15101304989) (lf 15101304989)) (node (lf 1693419988130267192) (lf 138005219770486) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 15637733541) (lf 16643981347) (lf 15637733541) (lf 15637733541)) (node (lf 117111747322053) (lf 11677581358) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 698139315498287116) (lf 15369543845) (lf 15369543845)) (node (lf 3244303) (lf 936845488911941644) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1140924423) (lf 3408201) (lf 96767089967126) (lf 1140924423)) (node (lf 26941189365777) (lf 1080973869248479299) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085556937) (lf 136355548954736) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735787) (lf 1130504671606538262) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161191059) (lf 3252619) (lf 12348915768) (lf 14161191059)) (node (lf 65424633258023) (lf 12885426192) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101239497) (lf 7896026217641687826484) (lf 15101239497) (lf 15101239497)) (node (lf 139104664330421) (lf 1130512370469748792) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1573020) (lf 954870333855924252) (lf 1573020) (lf 1573020)) (node (lf 4362575901) (lf 112160655638556) (lf 4362575901) (lf 4362575901)) (node (lf 17114587351) (lf 1117024657037197390) (lf 17114587351) (lf 17114587351)) (node (lf 2072827) (lf 16846274670) (lf 2072827) (lf 2072827))) (node (node (lf 15637880969) (lf 900814494413422636) (lf 15637880969) (lf 15637880969)) (node (lf 8486466154191170060422) (lf 131953475846196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 85221547278348) (lf 15638257831) (lf 15638257831)) (node (lf 3440925) (lf 8781325797102559870990) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 548883) (lf 3195173) (lf 936839991487938574) (lf 548883)) (node (lf 1044936280432230536) (lf 107213927071788) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259986953) (lf 109963377180726) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 1130538755796418572) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490004101) (lf 3391821) (lf 936856484699471894) (lf 13490004101)) (node (lf 35737416605713) (lf 1117002671837872200) (lf 35737416605713) (lf 35737416605713)) (node (lf 131955422757064) (lf 139654889193596) (lf 131955422757064) (lf 131955422757064)) (node (lf 140203773485231) (lf 1130531059885998102) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 3424633) (lf 8560181070686570725444) (lf 1220629)) (node (lf 135802102669491) (lf 14362001424) (lf 135802102669491) (lf 135802102669491)) (node (lf 136354475983060) (lf 9298023803242437673012) (lf 136354475983060) (lf 136354475983060)) (node (lf 9150688575524852891828) (lf 1130534360702631992) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 303139) (lf 1135014318951071772) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 136349911810076) (lf 4094009373) (lf 4094009373)) (node (lf 193520556818524) (lf 9150666041026793046100) (lf 193520556818524) (lf 193520556818524)) (node (lf 14020088513050675347548) (lf 936825697433911304) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 1098992667818098702) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 1135002774548742190) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035269) (lf 131954281152576) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 138002669092878) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42333143965709) (lf 3424599) (lf 13959987236) (lf 42333143965709)) (node (lf 1080969475564880044) (lf 138546787237955) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 64327672045637) (lf 8265042159511796252716) (lf 64327672045637) (lf 64327672045637)) (node (lf 1657386792527921200) (lf 1044925283906158628) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 954862087519248530) (lf 3441023) (lf 127556637229126) (lf 954862087519248530)) (node (lf 66524279136309) (lf 1008901980485435408) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810635) (lf 9371810780636921724982) (lf 1810635) (lf 1810635)) (node (lf 136905775538391) (lf 1071964473856475204) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15369347237) (lf 12885426211) (lf 15369347237) (lf 15369347237)) (node (lf 17114325167) (lf 7822338307344378200092) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 698134917183275016) (lf 1876163) (lf 1876163)) (node (lf 1148555360443678942) (lf 91268592222216) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 936849887495389204) (lf 11074117765)) (node (lf 26941189316623) (lf 1135014320561684532) (lf 26941189316623) (lf 26941189316623)) (node (lf 1053954476615417994) (lf 123158993305676) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722712109) (lf 747682760227078164) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 918828892453707914) (lf 3195235) (lf 9076626843361478115376) (lf 918828892453707914)) (node (lf 64324987412517) (lf 1135030264486920288) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 7084369475098456277038) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 137999850242086) (lf 16577880243) (lf 16577880243))) (node (node (lf 117659959222406) (lf 109964249595920) (lf 9003083092232709718120) (lf 117659959222406)) (node (lf 16711622837) (lf 1116998268757737488) (lf 16711622837) (lf 16711622837)) (node (lf 8389402717) (lf 9150485886046581620800) (lf 8389402717) (lf 8389402717)) (node (lf 9150697582724241866934) (lf 1130537660177088582) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745419399) (lf 14362632278) (lf 11745419399) (lf 11745419399)) (node (lf 680003) (lf 117659287601196) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 114359612276744) (lf 7047258149) (lf 7047258149)) (node (lf 3383707) (lf 9127690248) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 9076897043945958047764) (lf 10134560903)) (node (lf 131403384971407) (lf 1144014371850010678) (lf 131403384971407) (lf 131403384971407)) (node (lf 936861435992506508) (lf 138552693194836) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574799) (lf 1098963531162615828) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 26939175837705) (lf 3244399) (lf 9076680890955053170744) (lf 26939175837705)) (node (lf 828761849185206420) (lf 10469212176) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16577650887) (lf 9298113871936450363438) (lf 16577650887) (lf 16577650887)) (node (lf 112434528969722038816768052) (lf 138000521330736) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269899) (lf 878300893853155356) (lf 1269899) (lf 1269899)) (node (lf 1564827) (lf 1144030862041055248) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 9372081006510169096264) (lf 14832738461) (lf 14832738461)) (node (lf 16712130745) (lf 1130534363923857512) (lf 16712130745) (lf 16712130745))) (node (node (lf 15637880999) (lf 16912769148) (lf 15637880999) (lf 15637880999)) (node (lf 8412634141899923931268) (lf 136351119769646) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 747682759690207244) (lf 7047274567) (lf 7047274567)) (node (lf 3358995) (lf 1044949472155336716) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 96766553096206) (lf 1204357)) (node (lf 3020251147) (lf 1135014320024813612) (lf 3020251147) (lf 3020251147)) (node (lf 1477237857281687560) (lf 117659958689846) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 66528037642343) (lf 1130485979371716622) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3359055) (lf 108861718052886) (lf 9597722763)) (node (lf 11216124835161333678124) (lf 1144024269602144328) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5839167571) (lf 8855220876281263800364) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913796782) (lf 1130537656955863062) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5704491029) (lf 3187075) (lf 1071971073677705284) (lf 5704491029)) (node (lf 135802102669463) (lf 16912449552) (lf 135802102669463) (lf 135802102669463)) (node (lf 778333) (lf 9150485879449511854132) (lf 778333) (lf 778333)) (node (lf 66528440377431) (lf 12348489755) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1351843) (lf 11543273516) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 7527046286976412385308) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 9298276037806919712880) (lf 1843423) (lf 1843423)) (node (lf 114852565098911132447113276) (lf 9002650693891923230728) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483101701) (lf 3522863) (lf 9530343438) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 819754099167117364) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 112163608428616) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803273) (lf 1071941932995690510) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81000834017446539126980612) (lf 3391835) (lf 6789194543922755797030) (lf 81000834017446539126980612)) (node (lf 7717953587) (lf 1080980466318344259) (lf 7717953587) (lf 7717953587)) (node (lf 12544200348022960848916) (lf 9150503889449974857772) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507124957360) (lf 11007123492) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 3691175955) (lf 85766403489808) (lf 127557308350568) (lf 3691175955)) (node (lf 4362543157) (lf 954862082686615568) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 9298059833138968330294) (lf 1827019) (lf 1827019)) (node (lf 136905775440055) (lf 1130538759554515012) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 99517413499013) (lf 13422362659) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 9298113862040845713436) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 1130484879457419272) (lf 1892547) (lf 1892547)) (node (lf 9408965512754617893054) (lf 101164197019656) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221798021) (lf 3473723) (lf 936856484565254164) (lf 13221798021)) (node (lf 61026049810471) (lf 900827140072210486) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 139651667968076) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722662957) (lf 1130504671472320532) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 25839664226311) (lf 3342691) (lf 108863462883376) (lf 25839664226311)) (node (lf 64324987297813) (lf 1135039058432458864) (lf 64324987297813) (lf 64324987297813)) (node (lf 65427317907479) (lf 8264961095818015064110) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727597867123) (lf 1130538757541249062) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3825393673) (lf 131948912074768) (lf 16509747308) (lf 3825393673)) (node (lf 499763) (lf 1008916274136809488) (lf 499763) (lf 499763)) (node (lf 6241820701) (lf 9298113881832055013440) (lf 6241820701) (lf 6241820701)) (node (lf 66528440393833) (lf 127557308735592) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15503515783) (lf 15033720928) (lf 15503515783) (lf 15503515783)) (node (lf 1728707) (lf 138550008840236) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 1071941932593037320) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 9002650696090946486284) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 7305658333195195957270) (lf 11208351879)) (node (lf 7010555477762724118670) (lf 1135012670153392192) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197556295) (lf 136353804124246) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438324271) (lf 10403086356) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1225005488064806920) (lf 3457393) (lf 1044949475108126776) (lf 1225005488064806920)) (node (lf 1098979476296204436) (lf 85767141687312) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9076798001593970114710) (lf 9298167915131978907694) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134706483601589) (lf 1130538758212337712) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164998020038606860) (lf 900805692213452828) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056371) (lf 1144052852273938448) (lf 2056371) (lf 2056371)) (node (lf 6510338127) (lf 9298122895628379537484) (lf 6510338127) (lf 6510338127)) (node (lf 16712016057) (lf 130852286480492) (lf 16712016057) (lf 16712016057))) (node (node (lf 15637815461) (lf 17046683715) (lf 15637815461) (lf 15637815461)) (node (lf 47834058006599) (lf 105565196386356) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 1130504670935449612) (lf 7449927719) (lf 7449927719)) (node (lf 3375385) (lf 13959790604) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 9076626824669780443150) (lf 1204359)) (node (lf 15772000427) (lf 900815593925050414) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 138550679928886) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 792718756098211854) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624500363) (lf 3539279) (lf 1107999867609726998) (lf 13624500363)) (node (lf 132503030849709) (lf 1117004868713644108) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 9297969755648862617644) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 16845553686) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 3416479) (lf 9076843027138708570180) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 918828887084204048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 9298113875234985246772) (lf 778323) (lf 778323)) (node (lf 66528440148023) (lf 891820488761327684) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1351717) (lf 13087653934) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 810733700068573212) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 137998775836694) (lf 942181) (lf 942181)) (node (lf 139105000128732) (lf 81372987424776) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 936831195797438484) (lf 2483200005)) (node (lf 97318390243469) (lf 918841538447507508) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 123158724870216) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052579048063176) (lf 9529679886) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112711552835723) (lf 3375457) (lf 108862791794726) (lf 112711552835723)) (node (lf 12148170899) (lf 1135023665269669972) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 8855392013067104190508) (lf 14295916741) (lf 14295916741)) (node (lf 132506722107568) (lf 1130504672680280102) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 5838921751) (lf 1597456) (lf 15570960488) (lf 5838921751)) (node (lf 106115288719541) (lf 864791188308672528) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 9298122883533751631926) (lf 2056403) (lf 2056403)) (node (lf 135805995245751) (lf 16845930564) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 30239724199943) (lf 13690830915) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575609) (lf 95669054717996) (lf 12953575609) (lf 12953575609)) (node (lf 1925283) (lf 1130504670667014152) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 108860778528776) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 108861583835156) (lf 2617319431)) (node (lf 91277957880799342247591950) (lf 963877534855512118) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912724082885) (lf 16107044942) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792429613) (lf 1130512368053829652) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9597698182) (lf 3309929) (lf 13960085552) (lf 9597698182)) (node (lf 93091568025198314593222676) (lf 1144046259834699888) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104422856248672278) (lf 9371810776238875213870) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 64329148440629) (lf 1130504673351368752) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 153935386165256) (lf 138551552344080) (lf 153935386165256) (lf 153935386165256)) (node (lf 516147) (lf 1080976068271767568) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 9298276011418640646208) (lf 15101305045) (lf 15101305045)) (node (lf 1693419988264583224) (lf 134154378502260) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 11879637157) (lf 16107462768) (lf 11879637157) (lf 11879637157)) (node (lf 97926681079912863791333380) (lf 105564793733166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 10402988040) (lf 15638241445) (lf 15638241445)) (node (lf 3490059) (lf 675616917167456268) (lf 3490059) (lf 3490059)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 936845489583030294) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 954873077803057219) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920480632667160590) (lf 136354475212896) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 61029808201775) (lf 747680004065943574) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 82814444134824463330082835) (lf 3195253) (lf 1107999869891428408) (lf 82814444134824463330082835)) (node (lf 65424767508519) (lf 11677319184) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101255881) (lf 9372026949020989390894) (lf 15101255881) (lf 15101255881)) (node (lf 136905641205941) (lf 882806692436803640) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14832345229) (lf 107212853329948) (lf 14832345229) (lf 14832345229)) (node (lf 1126004372394033306) (lf 100066027552796) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8523604047) (lf 1144030862041055310) (lf 8523604047) (lf 8523604047)) (node (lf 1040507) (lf 2056300) (lf 1040507) (lf 1040507))) (node (node (lf 12416589961) (lf 810742495423397932) (lf 12416589961) (lf 12416589961)) (node (lf 1035945575462789314) (lf 116560312827956) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 1130512367516958732) (lf 16040927463) (lf 16040927463)) (node (lf 3522841) (lf 6124994650483552600078) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335435) (lf 3391789) (lf 936857583674245134) (lf 1335435)) (node (lf 1417261) (lf 954858789453594670) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 12885540928) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803303) (lf 1130511268139532302) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 24740152582155) (lf 3473749) (lf 134150485868566) (lf 24740152582155)) (node (lf 12953460909) (lf 1144026466477916236) (lf 12953460909) (lf 12953460909)) (node (lf 8929188018558074372242) (lf 7896026213243641315372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695729) (lf 1130504672546062372) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108525670533) (lf 3539325) (lf 1071971073811923014) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 1116987273641295888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 614427) (lf 9372080995515052818484) (lf 614427) (lf 614427)) (node (lf 69826975031351) (lf 1044942876092203076) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10773348927598900822020) (lf 13087703092) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575599) (lf 9297969746852769595420) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 16846028827) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902398014) (lf 9002686722688942260232) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10000343173) (lf 3522869) (lf 936839991890591764) (lf 10000343173)) (node (lf 95119165653132) (lf 1080962877555081268) (lf 95119165653132) (lf 95119165653132)) (node (lf 5167996939) (lf 139651399532616) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 698140415546802196) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552966797) (lf 3490145) (lf 134151559610406) (lf 112711552966797)) (node (lf 16308920467) (lf 1144030862041055299) (lf 16308920467) (lf 16308920467)) (node (lf 16443416773) (lf 9150666019036560490540) (lf 16443416773) (lf 16443416773)) (node (lf 16577896691) (lf 1130512369261789222) (lf 16577896691) (lf 16577896691))) (node (node (lf 100065692762246) (lf 95668450738192) (lf 15973613678) (lf 100065692762246)) (node (lf 136902151184567) (lf 1135007169977434128) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956932425629850) (lf 9371954895824997842998) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135805189939383) (lf 1130531063107223622) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10847144907794593103878) (lf 1597518) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1597507) (lf 109962706092076) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 891787497707888648) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 1098992667415445512) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 13959856148) (lf 2617434119)) (node (lf 131403519221931) (lf 1116992771199623222) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724033677) (lf 117661971955796) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016382146554406048989228) (lf 1130531059751780372) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95667109314694) (lf 3539307) (lf 134152230699056) (lf 95667109314694)) (node (lf 101716973625493) (lf 1144050653250650179) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577650899) (lf 9371846805035894243374) (lf 16577650899) (lf 16577650899)) (node (lf 68727329300565) (lf 114361021718576) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 221203) (lf 13087506460) (lf 221203) (lf 221203)) (node (lf 417835) (lf 138546787237904) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 954873077803106376) (lf 14832804045) (lf 14832804045)) (node (lf 136905775554793) (lf 1703963) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416589991) (lf 16644333688) (lf 12416589991) (lf 12416589991)) (node (lf 125907840344261) (lf 116559910174766) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099005867796758692) (lf 1130484879725854732) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3408145) (lf 96766418878476) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1140924421) (lf 3457353) (lf 936849887629606934) (lf 1140924421)) (node (lf 62125695688749) (lf 1080973874818842696) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579145) (lf 138554572243056) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090799) (lf 1130511268676403222) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 3277175) (lf 130854232637496) (lf 12013723795)) (node (lf 65424633159703) (lf 13422362640) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950549) (lf 8264961099116549947444) (lf 16711950549) (lf 16711950549)) (node (lf 134705544077493) (lf 138002669436984) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1835164) (lf 1080949679992627228) (lf 1835164) (lf 1835164)) (node (lf 8389140541) (lf 10469621788) (lf 8389140541) (lf 8389140541)) (node (lf 139653010940118) (lf 1135043453861691470) (lf 139653010940118) (lf 139653010940118)) (node (lf 2089211) (lf 1130538762775740532) (lf 2089211) (lf 2089211))) (node (node (lf 828759099600830600) (lf 900827139401121836) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1035945575395639430) (lf 136351522422836) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 1071941932861472780) (lf 16577847527) (lf 16577847527)) (node (lf 3473693) (lf 9002686725987477143566) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p33188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49ea95bc2ff254d4ad642b88d90c294ace2f884d107e51f3e45a87ce863f181403583fc863b0c741b1831ea56300f43a4523d830e48f2953c189254d4abe0c482f70382497c30d47dd91fa1f72956c4e907f94aae007800b027d4aa60058140a54f17a402f81c08ec71afc3b1874687ef0f2c1fb43fb80e20fea952c4e707ed4a8e21385d50c6d051e2948523074a1eaa0a1c147002e050a950c72d24352eb607c81228e171b8c36d8bac8e0b1c2c2d28704a53f11f42ac846ca53b1dd42a880a924721964117929b9236208647888209a9f1b6c36e8d4e904b219441252998bce186294bc20d04b14a562ee81b28f8f0a2c3e352938d7e1c0a948c6bf251f1764381528d86120c1c1bb528b81523fa2944c3a3062d4a1e07c8140a50b03443359024a2e309643bb9170a507215c46c419d830e00cc114819ca50304841754749811e03123a2c7450b5a1d220eac1910c0e0752918c39f246149fe496885386c22194429527d8606249c422c909108949ee04780c2892b125436548f7922223da93cc08f01ad49de0c98215004d49d617b81c0a4e7090c3475271803216f2937c5f524db0f0c1f8526b8786018c1f948f9901623a447c5269856a0dda933c04d024949960c886030b79498e08084e1093d2cce9318b330db22cba931c6db0dba2d92403c083100e24443e5483591fa20d2930c617037e497e34888d0a4bb243c41849219242248c44c525b842609ba92ccf0b059239a292bc4ad24ab246444ec909113945be3ba916ea4a70f24216804307d149462de87810d8a14fa927c42b0c6d348619683351a4146ee0c391bb03411ef63de88b90b0d241e48c87570f7f1efc483524d87820f5a925c8052493243c4385247830e06723c4c7750f1149160338088a48717dc31b523f8f0248fa920d17b0d1d48fe360853ea47b0b242e38037033d1e4e37e8792819703e409240c7818e0034065520d8efe15f439e87aa8df70e4c90646ed8df61bb42de523b8eee1c4c3cd5239871219643c652378b120ec491ac8bf118221823cac77f0ab61e52919c57b245548c6109829504e948be2a18582a45b1544328916ea4571dfc1d087ac825715943ca4127824e003c0955229809a0f923dbc01d002e035a3dac0090f6e1ed2392c63d088d0ffe03a83fe8a5b1dfc39287ab0a5a1b2a913c5890f4248968b588b6a44722ec3f9c9090fe50ffe1e584ed0c0a0ffa910c5d507c5487e34e85e30c3548762e3819ca3e30f2c8f8521b874a1ea290cc4c30a0d485e27383fca42b050400e80d6a4270af41bb5211856a0c62905d20b01a9483e0268128a41b0dfc1d8520b803a0502904c90f11a105e60b18178a40f03e40a247af8efe1eba1fcc3cb07f148161e4818f009e009a901c4930a7d38be7188e2f0a7d48068fc88d2a3ff177402783e690db22d443651fd827e47ee00e80d4a3f3244440351f78d7e1d1a1fcc4e908320fe28fac41b23e717ec8f451f189d210641fe51ef81f60dda407c0f900960b9409447bb8f76203a04cc167013147b604a80d6a3d70f2c1fc51e987960fea8f2c3cb23c9479e0d280268f0f1dd43c3492981ae007409f4895925222528f2c60907f5478e0c881d481ff03fc09f51e181f204fa447c88f124622da8efc11f0232009a8eec16902fd476e1098274a3b30f2c1ff51d7a38616228eac3cb0c120ffa8e9c55908fa11928e8c493098d21ae43587db91fa1f6a8e7c923111d1fae47487ea91c723f447151cd8d7e1c0241fc55908c91f163e2883ea397156c8e4c77d0f29471e48888689147248c45151c58ff622e240fc917103d470e8b688b8a383228c49189129157230445551bf8f7e229a8dec299077946ee43688b5101946e641e89090ff91ea63bf87a8a36f21a448888d2a36b059c06b4b23851a0a0c59151b38db60e143c548eb91d61a8a8d8c83d121224628d7c21304e146b62fc8636a357084c0d3823aa35316843a151a78b5a16cc34551a58b42168c34551a3a2ba24728d0c09b22c5467e2ff8742a33b1a94475c921124623aa477c6a30f831f04477517d870e45f28cdd16b122546663bb85770cce1e6a8c9c3832325465e0c9819506ed458e109823c99531ddc3339162962b2c545a8828719511e5e3be8796a2e71dd48b9519580da035a8c9c7750aaa1b6c3c55191a2ce0eba8c7c85b0ff7245c3fd518da2ce0eb23f1c86101da1f0e3e187e2a317084c1499189834608ea8c3c1a3047120ee48b883aa30b0f341e7853ea307123c2585181891e135a8bfc653045d45f62aa86530f19245615a917a8fe3245448b87f0a2f7084c1bb517982ba15540b64b1585120a3458a51778eea0cc436d83ad0f12459e8b6885a8f8f1dd41c486530d4623ac47687c70f7a223c48a878d0a1e459a8bac7c71146135a8b9c5550f1523162ec83e88d272014348c90f1021037634885ab0d25036e06d801501b9218e3e28862905f1f1441747b38f6623142cf5171a2e21e82494c8f1125145c6494882b91e220aa413c923104d45be351878d11da45b648b8914a2d7248c4905169813608f28b3c51308f145962cf88d1121e23128b1c3950aee1e848b0c3b122bf24844918858a2bb1f0c400515b8ff6245c3ef43b58ade16221d9c3b5069a0eca8acc2830cd61a922c6c44308c5162e2c6850f0b15455e19483910765455632183710a7d) (ReplayFast.packedGroup 6 0xdda9a0c58102fd4cfe2ad8796a67b16040c1533b80ce4a1a99cc60123b14bde02f92f6a66705cc093532d8ab2118a08dc11b02094cae2e187550c314c5e2e6931ea61f30d409b8c06a60f04dc1f9530589820fa230ec04300d6022230dc5f90ebe4c122cac61d0b2a186a262c4c511894c0603591eaa2ff1d4c8bf51b380d646ca97ec44501313a967518ea50a7d4bb60339245001e0502969c09308b61c92965d29d0b8a00e446991c7263d4af62f3926ca567016c98b52af8bd206fa94ec5c50c2d493e30083fca4874b2c96d520ba41649ba91dc5c30eaa187291cc62b0eca1da436585bca45b469c3a0521da34a490a905c879103606fa8fec60907f946ce2fd83fca35717fc95e517f8bd24aba8bec77524594556022932c87e317a41f849298b824c3a491c5e92655245e2f692d292230e2494e490f80da47f2484c06d241523fe036892891eb1e0c8aa48f1871245fa474c3c92665237e17b92fc91bb1a6c98348db80c64bb2467c3c32565233603193009197061c90e48c98eea48e23c9c77d0f2523062ba923a917f1754927416d82ba05b23c7c7750f1d066e0c3819a8343061c0d04199830e06620cfc187033d05be0ae816e82e305740b8416b82ba05aa1edc3c107b5070e0c481c2837706240dd43f387860fca0dfc189037d06f60c481bc8f3b1ddc3ce47a38eee1e8a3cfc7770f3d1e6e3bb879a916b0a4c8d548b38eea45f2432c77523651e2e3ba878a87eb0f0c1fa478d8eea1e323d0c7770f41200e43288028fef21943fb47e590ca1f923d8c8c10f61222e46088be910323044454857918222023fac8c10fe91f4642b87d08f7322d43dc4877916a21da444c8f1111121fe478887e8fc323c43f0483d921220f235ec9170d7922b648b88ac906f245c41b47d7922e1f5a3e9c9170fa51f5648b87d4910f245c443484b9246212a07bc92301ed0236491808c9083248c420438d91d20e32159c8e9056522c647488fe8fb324443ec4009921e002235ec8f50d7918ee46f863a915f237431d48ad91b618ea2cfc8cf0b3d2156466859e90a3232c2cf484f9192167a290c8b30a4121364588520909722b42904837915e14821c6c85507190d8642883608fd321341b047e7909e0d823ebc84b06c10ace41b82b281ef1f9c07b47d38fd203da046c7d301191ec63eb808c80131ec400447b98f72002299bc60107ed4c0e02e9302a5b7018c96d431f87960c7a1fdc3cb07f54a560c79294892b1e0424a419d8b960672931c3cf24c549be031926e8e4b0f34392412b8efa04aa914c3c924510fe603a83f8a4430f2491051f180ea47c2082c16502091b2e3c086ca843b064c10e47a78efe1e9a3d5c77f0f551eb63bf87ac888f0f3422341b3831e06ca1f2c3c907c90fae1e483ea8c871e0c32147918efa1e421fec3cb07f90b060ca82c0893f0f3c24f5173871645ca1f3c3c907cd0f8e1e483e2a6171814985520d874a48328ffc3c923fd4cd62b28796a667117c1f3533186d60d9418c53298d2e1a2a0e0c5e903124ca40e0532f80d647a2996c1730246007406052e38842498603592098c0247a248ac4210796139c18f48118bce2044904929890e30e8c48a480190020d8446088509037215c40d481183120f0c408887103824b8c1f948a789920512434c44508d112a60328088894b003406c43f18312092434e926087b3497c30b43d780720f0c409881b1222215c434887907ae0f641f983f1095212942b9843b0a42229c26b532b8ea649d4994d25f0c3147de3b091f6a64f0be42688d28a54b181495253259172226e48b889aa647181c1868762a643062412881bea63f0f041ec531d8312070297bc1890bd24bda969c18926060944969531b81c2020a95fc189257d4c662608508914f229c48488b0a62f17a496b53158b8a178c34e8616a627039c04147bd8f7a226a8eac07723a94a0e3e892830c2d4c4694187d0a61f1a7c30b441f80ea107a986c4b90a7d4c2e1e5807509da0ff297ec0570be61d4497e52278ae2489a984c16911fb0ea40be48e192222382473c8fd11cd4c1e11385c9089e4bc296cc5d525b123ee40d86e710ae23ea96cc4c125b12126491884906c14b9e2fd92e6a5af062496b53058d7e1d02981c5ed08e249b2980c2f525b54bfe01f8088a5fb49d435d89018e46240440d4875898614321f4c3c907d11f763ee8874a5f7168c347525da4ba204297cc03d01114bde17a81c0a5eb0d0c0be52f389d60c3c0a15275831249d2978c6390cbd4bbe0b9817c883f17ec1e5841ea55b164425e850c883f107c95652ed87860bfc95992db25974b2c43b446188c2116c29f52e78baa4b9a90bc3cb0bf2107c90b52eb82e60114061490190ae2402463c911118e167a974c18900ae49d62f99274a5cf105431b52e5878200c41ec52e389924b861788144a5b30f2496c52df84360dda96ec1890be60bfc0e052d9809a4b6296dc1890bea07023eac7d501194b6621583e8a5af091c0df52d58486037a969c877259606fa065c173008a032a95ad2b510354b46005801b0bb212fc1f452cfa38e21ca966c7450e8e17fc91952cb916a2062964c5c10c314b1e2ff874b258b16cc34a44e589ca138429f52c38c3249b4960d24911a14afe12481bea57b1d0c34385bca3cb01dc8f252bb8bb212fc92948c58792231295cc04502e6)) (q (ReplayFast.packedGroup 6 0x3aa411189f51e4636847a08a050f920f9c4fe846907de1134504881323f24e147b286a90c6e1a2c39587aa8f93063c6fe8371047a14f429587c9140211a4214c4270852080a3e4c1630f9225826d0d1e9082e105410149f586e208f40c78ea91bfa088c0b189610a7a14ac1e8846b14021f260538938889b059c2fa80630899056e1b8823d28f23b146fe866302ce0f241e58f231e8200d42fa806302b63aa411185d1248e27d4402415b9d8a0f2c7a080630bea0f24791803502ce056c7b281f51b96039c20280830f9227d6348844da5ae38b20adcec507963d0403185f507923c8c01a8da106e2056c0b183670806171496a886d10ee4c7c926926d07e6152c226848f0ae620dc4488479019a091c1378965015627d296ac0630bea059c40c92b31c5b06fc96a8e2ca8f305940b38191004e3dd4295853d079211aca39852b0a7a0f242358225140638241e49477889e3ccaa39c3cb0792058ca398227140651d64b180a7127951ce0b281631be237d46f285c903b2076c0ee8ded1b4e37ec01884090d3e179c30b88d3238e4c7c2508151024a3772a38cdff1bfa17041b8823d1bd605941b381671bce09c4124946f044a37940c79205004e37c41e58df500c6100c1f8546f82ca059c4fa89f3004d51b61128de4a8d701040258da71bba05440ec8dec8f2715843c95469815605baa33c7830c7a14faa32c193032209baa31c549278d51861729442a8bf086413a545d8a8a5022a2dc571275651669128586a2e30834068827d073619e48b854578a92513a9d5c399275551562a4944f28a747142c454518b1603b41a8c7e5118508c605d8178845b08c41a8822ca8970a6ca25544f870e02940b74fb9a2163ee4202911aa89b158c378c6f10f2d512e0e28272a893072c18e5447a70214faa08c55123665042a22c5692391510e2ed81b2a8831cac13bc57d0f5509ce13b836504e523262a291d7119150fe0e2831ca87b1a14a1b543b838a4cc413854398af650de1d387aca86b457c3cf54338cc606d41cf827084a7209c12954318a8e2192a17c20d04fa2442a16c49b020950ae98591fd0631500ea018918a85315f491553a784b24e9c23c5427820e4f72a12c5510f1949fe3bb8715055649fc3cf46c58d8a127a9ebc27f27ad508e363937aa843241c8b9541f8eae249c3cf541d8e5a1eaa8d8c6db10ca46c4169541b8cd21e72a0cc1c504e1505e4138258a82b176c3cb53ab8ae24eaaa09c20d04fe08baa08c6590aa21e3aa07c551119150361ab82d4a81718c4104540988761152a03c6f30f2d23ae333857711d550165f886db05a9500e44e84b0a803074494453ff8f7221529f1c57527c54ff61ca879ea7cb15dc9f253b5923e4ed29fdc60d0d5d4fe60689030a7ef0e14371878aa7eb4e8426b4921891e1c4c25889210f3d4fce0d182e6a7e319a43d053ef856a0baa8c6d18d0f154e962a68757274a1e2a9f6d1670f1911469cf8450a7d710ec22853c5870a4f143c553e991421f1416b53e790062282486c86312194f9633387a0a7c71c4c3cf53e183460ba29efc7c10d494f7636682ea9a531c5469453db887611e29ecc06f004d4f5e33488eaa7ab19443c353d38db21b6c68553d18e2a4eb436c93b291d723ac3d053cf87362f629e6c5ff0e814f2e30283f6a79319e43d04d8b8e2a1c7c6c553c7821a05b29e2d1b105a94f0e492916d10c94f063d0889508f14efe17693bd86d608ea9ddc36504754ee62a686d90f154ede2bb93aca76b1b648b953b38eae249e3df892689b30fbc26c53b18e3e1e7a9d7c13706054eb61cc93ab8e2a1e7a9d4d3a308a505c61c0854b0156044c0b853a7905e225a9d2c7bf12314e8e44487fea74322ac495539f910224729cec9190f7e1d729cdc4470a7d46ce48d888908a941be26187049f4707141374f9b80ea47aa7ccd06f1f36018c0308f989f3741bc7d1805f1f3541be02a805700b241ba211c42323654e662fa81bea72f4d740738806a6f703ec16051fba6f60dda0a4c06d23f605229cac06d028109b613680dea727096441587e6a72315ec3d5538f80e2482298bc4ab262d0f5e17883d726394e362ee842511d14dd62ee9374a71713a48ec52a38d524a8a9c4c3770d860b02452c8a509a54e1e02483e4a60b104c98253858b8e4d729c1c5dd009e0faa9c0c0930e494dfe2f38407005e171c9b9537d843a0dda9bdc63f04394de607e849ea6ab171c2f1869d26aa4d7298dc02b00a64c6a9bbc4e9082647f29bac04f07d14dce941808289c746dc92644dd89c6137429f53718baa109c47444c5809a1312474c04911d14afe2f792bea6db0b2c9b6536f8ba2493220dc5fb08354db62e7819ea6d70ad418d536980da03529b3c06d24f1106e20d83fa894b1294044536580b61a4c96b53638992164c2855361a49a46dc30b535f80d24be29aec0330446491a9adc05f05ea4c729acc4e926014d5e44e884ca6ab47e44698616a6a721bc3dd819ea6a3018c2fa92bea69f05cc0bf534d80820222421c365047911b6421830288cf119c293846ca5c31a4498692db003a4b82986c5f500c61a4496a81be897b12f498651f78c0e0c548fb534b873a0ef29a4c587106e22e29a3c2b505cd4d1610d85bca587179c2e292c2812318fc048821ca45b17fc916486b8b92022c01a8227015e21ac9265343874a) (ReplayFast.packedGroup 6 0x89c06f815b00520dc411e853d02c614ac1b687cd032e061c2e5935d100a109c136846900060f0c02c9397080a3c6c7ab804d05da39641678b8d192602840848008800714f429584690b964d74402818701ce089c0148371047a000c2008415102b00a40b18b1715d224ec4b080a1009a00240848e58882b014c47240038b964d7440687cf10121f6c0738227272e4c6c00180af12c2389479c8415271d09b63e685cb26ba20343e780df02b600a40b391f5102a4e5c98d805900ae38841368ebc902b109c1138371047a3d2c20286a90bee2054795804d117e399c3b781511e11205635485f7102a1dbc45f8f32902b14ac3cb81970a7a0db41748f1102a20b2c40a8c9308d6013473744278b964d7440487db0bee039c11380290ba6109c0578003272e100447386a911eb1da431b48e781ce089c1b8823d0a7a14ac2348b16884f172c014947711ce10042138415272e016479c48e7889212fc91048e59c4a4e3c79c47cd81be089c0ad8371047a14f40b2852b02ce1f3475792050096175c0d481f308d621ac472844f1dee054472848e58a5647240b18b8f19260434649836706da39343b48caf0e060c9c35f8319193921ae295853d08d6058c29c8797098e21ac6498b8f196232ac37181131ccd21ae22789611dee3cac72886a9059a205664a8651192d1f360ee8eae8d73113c435467b91ca21b492645eba3f220ca226c44d009e010c6d9444d9b7601047504429889e2c5a06fc37106ce037c8da827481bf056c1b8823d085228a4226869b11ce17ac06f8db301ce19ec40a8e988cf710a447380df0bd636cc0738371047a056c226869b145200a40b386b923c623d40f38e9d13ee1f3441a89f50cf527de07380290a7a14cc295853913ee020c02c80551d4a107c73a49f782a2053c7218e75009a107c75084051d4523d6014869b1b66039c35c82091d4e0c2c73a805511ea020c204814b1d42013472148f58bc6170434d853d0a6614ac29c87cd0f9e20d446b89f50c2e3844200840707f63a9235cc5e10c1217f47518ea700b21704203937281bf17ac1b8823d02b610a42268a290d360674404883513ea059c06f8e388bd7239c1b8823d02b610a42268a290a5614cc29e853911ea00a46f28da70b96491c40286910bd6379c2f6c057257d17ae31c869b1bca172c014924723f2234c40281870022004c1b689fd1bf617f40f391e31bda27dc6f883c10bd61ecc35c85bd0ba618a470182e9059632522f5c5eb0bda381490b8df493ef37b46f281870022004c1b6804d0baa377417385bd05921ae44fb8c890f6617ac33a8e050e6a32624fec5e30c2e10242038df11bea01349bb8ddd02963782473c371047a056c214844d1452239c6f285cb0d3600a40b19247101220d43e48ddb049a23f414748e78a5614f40ad804308d60dc411e8429089a1a6c514816711ce067440488e3106a23744fa80d51c3927d612680e30521239e02181671d42113c646824d0cf70354708444d94521134021804d1b9e398c7a9816502c605440a58f051d16164c09f833d030111366ff853d0a5611ac793844f178110a60ad8371047a14f40b281630a56059c902804b08d610a47938dff1cc6113c1138b8f0352043464944298a5614f40b38165240a11ac0ad8371047a1a6c025804102ce05949028029035210a4113844d1b763944073867b1d72205612485ef00ae0a4492e81be8cf7059c0b2920503b2054477b444d844e058c22785c911ba32345c78c9311ca0924436924d07b6044c7238dad03ba102472e44298d3618e402580411b4e3774214946b1bcd10a60b382490bde015c0df881511ce19ec06f8ddb08e237d40a58df907f237820adc371047a14f40b283670a56059c0ad8429031e065c9028a05004e11ac1e5844d13ea089ca398dff1be237d46f3947104e21a6c1248dfb144607d43198da7080a28624fac3cb0a5614f4235837102c60d9c6fe8f6f1e463d044fa82711d8a092450d80ab12c927d62f6803503b607746e58f6501ce101402c80830d3a4c4494e442982b60dc411e816506ce059c21489fd145227d450482710322009c704816328e92826514946f02ce037c0b28167141206444c88026945328a4a368dfc93fb10a40ad8371047a14f40b283670a56059c23583c9004e064413887c9141251bc51489fd1bf928a611182271d512826504824d048e3b22504c53d0a6614ac29c8e13049238ba3e4c16701bd10a60ad8371047a14f40b283670a56059c7728deb1dd23a6c214822908d60f24013819104e23acca37825101be385a0adc371047a14f40b2852b02ce056c7728deb140a3a6c11484290f9211aa214ce9b045205940b389f5089e3b7c76c83c9004e06442d4842907cd28166f58ee506e208f429e816502c614ac0b3818f240a009c2358ed9089e280c4ba80a5129127f66f38ddb1bca091c112946e82b7056c1b8823d28f205940b3844d044a089c6f2818f13fa009a500c633086d27f6113816702ca08946f292050a5614f42358de706e20d9c8da826f1bb627f41238659143527f66f3837106ce14ac1378ddb048e4724514444d86e208f422649f582ca059c5008a03004d25866fc844f1e3511360b28167132211323e4c3c9089b2634013415b86e208f4a3c853d02ca14cc1b3852b02ce37f4762815b004e063c2d485b10b6e))) (q (q (ReplayFast.packedGroup 6 0x4e929bfd40f273e3d02118c11d04614dde8d19172a6e720843ff536f82ee02fca23425387261bec106825310b14d1638082eaa4e708349398f04a507045c08e80268a5b0e9415a862f0a5a4a843969283241a19f4340831906363224932802502814c6e053888928114c5e8c783b0a623157c7b7530787ba119a7a0c5510cb23d02982c66b18a94bee2d092faa5eb06d490852d7826e055296ac36b05d14b0e15c86caa55f1fd44304cad8ca632b2296c2b90dd614b2952c46b084a11a294ac2b7004d4a269ef885ea5071bdc3b85273a82e1fe2938c6d90ead489e2b381788e771b3417647358e761cd2912c377041608ba3e1c7c310c1485e22184450439482e295853d11ca11a2904d197268a0dda902d18f076547f61438910a3ef1b343c451f58c5e1ad28edc3a723b546d615c8376a2ef16942d08746a2e32f8c0688c549f4700740a24f6f87ba118a7b2c23b05b30b641bb4f57824205e27a9c6890b793d3e14086fa8e6b1cd42de4f4b81a203ba7a0c0a928113ba632c8ee89e7305cc2354f3387224642795c863075d3c9e3fd8dca9e4702fc11e491186fe503c488891f06b2218c1d84f1f83460a849df4f1b923e218c6fe4f17824202fc0bc4f098ca25092782c555289d3bee14d86830d5d3bde45985552346513a0e9c5bd0e52074c18c472f85ba08fa394c7290e5e16f2774c0a9045d208e44088229dcb09644138858912f1f9444b4ed983460822764c2970362084c11d46838cfe1a0c2de4ec587364f5a75ec777244d17ae2f485ea9d73100c96148158df22052759c39b27e1381614b8e049b4f170c6d34da18b9e368264ccc991e9d239e02c88e69d5f15dc8b848af87064f1a456c05b25ad03de0af80f68ef71dec457463b8ef618ea3bcc77b11591af63bc86bc8fa7057c3e947b182c21ec2046c16101191f560b087d4856706341594e5d85263972754c3871ca938861cc8e209bb70e2c6ed4ea780764dba752c06327313a8e2a693f69d4300e498b4e9d89d647da74dc04d26093a2e1e592a4919f01844674e8186fe45da737c5690f2d398e03b91fc809f013c94a4e5d874e1a240e491ae9cb315142c44e558aa651a2728c5491c9b0e0c2c391c528c5390e08f8178902b0ad409088149c5b0e2c2aa87fb22da05b4a1391729c531534087838b02d938960e292889c4315d49d84e1d8aea0e5438994351bf9385e2bd83a50f55384e1bd8287075538462a7944e9b97154c6e54e098ae2161a702c1c90d0646ba701c56d1bff15242c34dfd866a0eca17ed16b0f421e7428d82fd109137ee1cc8c069bf3161c912879e9beb0e8c7d145218876152c2904df18a22143c1ca871327ea1e7a6f6c6f30f2137ae1b591889bcf09c413a808f27b137961a38de183464ef49f04ddd86fe4ee26edc55502dd373e33590309b97029c0b74dc7874e1a143d44dc180ae4aba6ddc067240d36ce09b8c14962705940b38b129b5b139c3a24dab8c021a2a6d3c5e50e9e18626d0c2cf033d32c696891e8995f109424643d987b206fa64ec2f50381326679c84031e352e3e0318b8e922f018c48b4c978bea018c3489273037d325601d85d1248d323603792789913006c9384b8f8bea482a5c6cf1b080a3ce2595c111021e2baa589c18f008e009a574c00b236928a63489249260e4b6a50ec5c52499286e8eb878c941301cc0a04a058bfe1a3a4fec03f024927de09787b493eb2c4c0558b2a87c717641f1493b8d26491a47ac37102c6059c06180c7008e08ea473c40524d9201e2e8803b100e491a472c53d02c614ac0b380c70182012423145eb8b82185a214c55507161e32148c16302f9056e9c285eb0521022e472808b0852369c3e4815a88532394045816301ce10a46e348e58116000c03287c91c4a038c6fc486b88e2287241ac16303010f8e21283e29067058c0bf481586760baa3e6c693037d11360259460884f17dc34543e3897e0f8a0adc0e71bf1037e02c937e815f018c1f840ad80b20fca045c16308523b7a029c2f7145d000e77980031ee900a604580e3015d000e1b8823d02b6037c00180531b8e0dc411e8e09044e14f4295802907a2113c2358bc080530dc411e815b01be000c0298e09044e00a42268dbb030e01340ce8425241237041e18427236a36ac04580e30159109e0b3805d01ae36aa056c0ad1b59014e7048053084e1f260b18428884f010c78d40538a5614f4021846b007e0104113844f084e3964227852b0a7a11ac1b684332412329472a84031cba17dc354805305da07f443544298b2605fa213c163171e00fc020836d021a324c97a82e680a7174c47a40039c12037c0ad802906e208f4073800300a6109c21486b9236a38a235cc0590d3e170420385e726e510a602c83c301ce089c014808b08521ae478f804f009a3a9c72e8187033a02b6402880900121f6c08480ac8d73039c20286b888531a7c2e084070bce4a0c98d4427805209b407382271e7a1a7c213881310660a441218429009a39543e48e2125663af40a581510c06478c740830b1df510a629e852b08d610a478b44278b8214f40b285330a5614e40b391c723f2067475292051e2e10562278409249909b6300841923d1014e00180e7044e056c1b8823d0a7a14ac23488e712c23d3c027869f214e061c9c28805101220d414882430f92389402988148007) (ReplayFast.packedGroup 6 0x44ca73551d853e543293ec13724f9093e3bb8715049d0cc61ca8331075d546e42c916b27c51f8e3f183b2aa3311fca8bc6330d6d54563318270aa271afc3a15511873e0a64a87c349077951b61d2946caa1b0e749bbc33d077933b6145937719d94dce36e82d49cab17ec2de4d3fa8264dcc72a47e9907a1fa2667cd3f199e0e646785509aa1237d2a85c6630d5d54261b58e24903b20743fe5179871645e2a83c3911c25541613e90c8a9fb53f4a7d527d87321c7c93e8e20aa070c941998d3aaa03247c3c4531ba636246a12ec2bd0dd2125212dc25d2661095e12d835904ad53fe2eb8240a60f11fc98354fd9006247c8c954fb8aaa22baa7cc3830a9e044c0b654f787220eba8d0c7fb234153d6a4e91a31e1153ce9db8c54a9e3244c43251a1a342376aa77c39927c953b63fe883d05a145e63fd916d22f20b348b954eb853a51faa74c5d30e05539e8dc82d48deb1bd42de54e5808e01141734f53872a4f92343c6871ea5538e2e3819ea9c3002c09254df85d6012c17454dd802a002c06254db8042004c0604ea788023a9a957d2af02ad535695592449ae319646b840a38146060a9d0c219016a4bf2051d3a10532028aa5ac50109154e869d08182a9570e448ab8715286b15dca1a5465872a15dc1d7915f2759511e09b8c6aa83b041c0bc53a186864e82a00c61f29694f1e0398272a77f505c3d053a1a742060a9d7c193032209c294dc1d1280201b413948f187120a2c32988f125361e22646c57d0f5d09d613a8c8d04e11bde06b94648dd7198c3cd41d3856a1bdc37581d2a5bf1e0c96f53a1a8fe028a982c62d091546d63c091b4a407157c90152f59f52402c0708fdc8463159c11840a381460d0c0c151f78d7e46a43804e778e2e4eba4e6d3a109a5047608e944691df0dec1d8482f8dfa4a02415c635011120763f981548fcf02047a5478f8df24a0231dc9130f150bf61d2941c84ab0b9c2ed82ea836f01d40a240a3830605fca2280a2826715f428340a398f22f8ca6a94ab278e05fc12a83a1077a09e43bf88ef02c60e248b88c75260a194c05182b525020bf463088210a9a246c3c640a398ea194c4e689d107121dd41068163058630441cb8259105220ac417881f0f1e4efc9de82fd0136027c05181970b9e0aa47ab82ef033e1f9c6308805101a147c0af86d30c761ee40db87b300a204cc2f091e123c639da17ec2e906ee065c105822a84ab31e4a55817f278e2f24477838917c609f41068c7518f6194c33494db04aa207448993bf23ee1e3212ad4b90eea45ac41382fd0f3a0954608870d25e9536e334820d07121dd41b1839d05d230440cb82fd103a4ef2477cc7902fe4f1c47783a1077a09e4a6a86cd29560e245f1820d18ea4c1432991710f1e20a412c8257072e06d4608920d292a2424817478f903e45b49df878f23ef026c2a68f5718c123be9e394ab17922f8c63c8c7518f609f41c486530cd247dc477891aa9b30e249dc53c7a9a64f1aa6bd21706ed4f1e5f194d5278e31eaa6ad4ab1791534e15294bc9103220422a54d1a6e608ba17ec39b104e0bf29ffc633040d06e61ca83b0836f06e40db93fea99f01b409f424f872e45ac420824f109153362fe91e2a9971cb418d54c9a03240cc3aa902ca98f459c1d854c58a9e043c25a54c38abe118aa60c07b02a5329e0408ca6a76b043c9da4d3f872e0e6c69f54bf8c0e1d0a9bbc28504fa32ea782d3771e0952f61d083bca97718c435b40e9814a03a2a5cc39b18f520060ae8800a91b17dca4654b781a203b2a5ac6070ee1463e8c783aea967084c149823aa95b153ca5654b180ae4c729e0c577278152be2a7837d295b043c0b654aba69e060aa54c7150ead4d3e14f8343077a068c1a1829f269d4eee9dd83bca8370e5ca0d54a7a88a05faa52c10f2305528e1cf8295077906be2d785b50d1500f60d7803ca943029c0b5549f8a9a1e1aa4ec38b1b95526e1c59178a933100c7da549786860ef2a4ac2b5062d524e04081569fbf3f7c7d55491a2d63882a47c6210b7940268b89008a91b17e43d74f178ac63c5aa45c5f90e854ed61c5917910064ed2a44c6130d49456e24f853e81d3376c8ad80e8a90f0e6c9f142dd85ba0ddaa42c20b04b1520e0d7811d05cd520615a872d063123ce33187ac807b00f411c47e581de1a943f288f2a8ff0e7c1de534f86c60d94173934f230d0756104820100d20752a3ec3a9030551ee2ba8eb2a8f302047d55477817208e2a3ac0bf28d13d5e2b18f56a8d70ad49eb88710f0251aa8c4c213231123e61c88329075d1b9e47c86e6a8e70adc174547186d60bb2a37c37f0f1551b639e87ae8de71bcc7374fdf9fbe0384807541b8e2a506a127c24f0f3951ae15a887107461e0c0e9546983460a841204d738caa35caa30c6f703560bba982cbe3260a31d2804c0db2011513e06d900ea62f4c5c6e5544783520b9aa13c365047d50961be8dcaa79315dc9e447cd80be1f32a0bcf2b12591496292853508d54ec63fd828727614fde31886aea7e3065494a53df86c60b9a9ecc783042e0dda9ebc1b10dee0ba29e3ceaf18a90bf617e82548f871f0c07753bf98ea23c45e453bd8ca608341155227817e489a9d8c85b07614e961f7847486bf18c415081a30401093e1af824f06014e7e2aa838b26ee05b29ccd0bb21320bd487c53978db2)) (q (ReplayFast.packedGroup 6 0x4ddc0c14147830614bc0a3824f0742543445f87ab0afa050c63b8c11288e41ec38b8c6a995b4dbc11c48bf82fe5114297824f07420ef41a1814718ee32b438288bf21bd32b60a3852f049e0e841de834318ee2fec65690df0db631e2656c52f028e543412783a1077a0d0c68a84f327791c8668a92930afa1ce42d1868f245514be0bf94451b0a060c3908147053e0eec12783a10f5645c406d852f0a4631dc63a90351f1e40646568753205a10c421584628e431c846c2c299030534762ed87029a2b1afc38185a10ec522fe45f8d851a3922fe36d8d148e43060c1dd824f02fe058c14f80db028e028c7e78ff30f4a17fc63b9171117e401426f84310d1e31d4a3385670e4140162798705299122fe0a391710bfe05fc8028507117e10c42b1868f18ea1634390500598ee17fc34785b30b461c0ca644ff3849e028c0a3922b0afa3fcc8b8843120553fce8b88c77206245c428384a1080240b480c87550bc640cc9489219205e40747fa869925953f3e06d91711f1d3e4619e834305810356aad80d50b79129603284a4828f093c0a3954b03053e3e245902a995b32b4244913a828f060c12783a1053251040a38ca781b6050c8b89001058f511c608414782fe093c1d0834901460a6414f81630efe1cb417e92a1028e14bc06d917118ea165c163831d0636078c0e682bd0ee21a3ca2285a30e12140425f848b08c61c8665690228b2f007415d91fa858f0a64127917107420d2406d872d0146510414f8141001601440e5806700ea165c39086350a020b1c3b847218916401a2cbc24f0f320a7c1a480a305e21cb414c80db22e240143a68f910be649d44098817238e22c439085970d76329ca218ff102a23e3a653c29922e205fc06d80a3053e05cc09484a10982130c280901b1f9e3e3c653803501520f6a7c8cf9102a23fcc09494b5205140163a69017200a40442f992db102e22c439086bb202a510ea218769040951861a39460834b0694a3b5479829a417a9dec48b21ad4b16006800b01ad32269ec8a0481ab322401080d4a4a30654011801902820c82912c6c7058132ee2bb80d119753c3e78794f0924f249c3ad4e438ac602e472150fd80e603fa68ac6d91a29436e04d9224a01b1cc40a04e81873a547a31dc6530c7535ce1bc82d4841f083c04f822e997b194c7404cad995a35cc65e424fa8fa093a804c37f0f193c3e1c28d71a2d654a428d93ac99e3044416a4ced89d61d2a162c60524a1093e162824f0305333e0209244907304448c1424f82fe51140bf824f054a5434051883929d60c8c5fd8c7b18f2304463b86db0e2a4ecca79424f849e05fa476c20d07021f5a127c0a3054a543441c824f17c62fec1918ccf19e218cc0f381fd19da30dc476808104923e9a678c0a319e22fea476d479186d093e152950d1072028c1de836517c62feca8188ed17923c8c127463b8db61e22127cc7b18f2304463b8c47070a1b6c15585511e1e093c31d4cf18d5e198c676cc7b18f2304463b86db0e2a4ecc3ce48ed81462f8c5fd95032a0920e6a228c7b11da0a941a486312a1e0d94a86951110721dc479186af0d6e121427d92c6907323b415286312a1e0d94a8695111071338e03d8156997719e49ed48398d9a028c791823b0d5e065c3318bfb18f230446238385064a0aac8b88c5505a615dca91883891db0a941a4950d2a2223b2612c5ad258923b60518bfb17922f8c608827d11d90b16a5382c491db0c9480448eb864a0b52163c1410a0a002c042944304090b1661282c518f20a7ca8680a3058e0e7ca8883bd17f631ec1918c7718221b6c38a8399055654b49d9952e858f31d45f1900d18f50b1663c82c505322f2463a828b0ca6436a162cbc919da31d432982c5199e304447582c719e123ae47582ab17921dd4676838918ea194c10688ed07760d247788c7710a61b6ca8048ed91d60c9465d42c5858a23ae0518bfa858b0cf463a82c517c50b1e4758ce2845745b43c4881f0fae0b1c11542c59792194c67694b919760b144768c7b0cd21a8a162c653071245b416285150f1932ee5e4865321f90b1610683890eea207c3eb82c5277932b665d8651195932ee6b88cbaa40b0cbc90288aeaac7076411c40bd834a02f237bc01f00321bdaab0c6632a8d557e1a08318aabb069c12055558abe11acaaa8468a91f18a4a4754e78706539ca7c555b803e006406a46658cca183c3525559812a111aaabc01d002e0362aaac3dd091554b61c288392a5a0b4aaa9c3250605554636e9182905309649d388290a361f5aaa7c55f0a7e116c2634d858dba3612361c6c30e0546e68dc88aea9db0e0c08694ed115d53d61c594f4aa9b011409140bd817a08e2aa5c3a12a1d5526364849b058154ae155952aaa8f0a4c0e283a3235d4efe1ca93beaa8b12743655543a056435c0728fc2aa830a348be482b905607faa9fd0d72a7b3fbc0738fc2aa770a3465455399f8654de82f814b213154d63c082bf06ed54ce00e800f018554c600e80c2aa5f21043ce83010cc606d48d753c58dc6153408893c4aa5b065ca59552b864a0b42806c2850cd245c406d80dd201954a6155824ea62f0a041be9316aa4f0e147845525a9f2468c7515523a39e4f6a795c38b1e5545e6197918f115d3cae492892d22f23caaa90c18f03220802a8fc33f07791bc62b086f0a9cf) (q (ReplayFast.packedGroup 6 0x1d4c30c85c525763b6aadcc1f503b607b40f888d1245a3db2adbc5ff0d2956d63c18781031e0f242ee85bca477090c34a522d8f0614ec3c083750a6214a40c7922d079648ec2ee82c50b7a178430095b912524cac90f875325763dfa90fd21f1ee148ee3c1877f24763adc77c85e9262a4a7478386971b5548ee1e587830a761e041ba85310a52063c91d82c50b7a178430095b51e523cbc3a9921eab6b171498a86190ea63dea994cf71262a3c9291dc5db265217a47638ecd0d3e48ea994c92926563dca916c0410f061dfcada95b72b8256f41218f13245a3aecadd929d0bfe4ca2916cf4d1d4a206443b867b09923cdc031877f0b8a4a74ad389230d2e1d349168f84ab7b57043bf95bf1df256f494e55c18bce17a475f55bf8f061dfcadf85ff0d1a1a5c94e8f36ab7f3e143bf87530b2a56f634b80dcab773afc75d8ecf0ea6569aadbc7830f02063c1e485dd0b7a17842ff95b72b733c3495d8da71e1556de494932b25763dcaadac37306d209c4ada8efd1d7e3d142f7931526563c6495d8f46ab6b3df42f3921f0d3a4c5430b85bf0b863cdc3a6869d2b6a018c12492bf103221dc33d84c9085a4aec1f38cdb1eb2120428555b5a5763b325c7c249171d56ce924869125663b2c9818ebe9e433cfc79084051b9156c62e285c31e5956be2fa88ad0d263252ad6c06307b156ae1129246ab5300542234b69868a53aa5acc6512add2d5e5ac8b690cb22d5a5acc6550ca62d62ad3c5c508064a62ad2c5e90c310fd603084d107e9568e3af929287b317a41ec5581872a151cac055a18cd23af2acfc3890ca655baacec55b280d566e19594f6ab33043ca4d9597a38a380aacac3a10f5546ee2e891baab2745ec9ec868eab230bc496d5313a4ba0a3a935c02b2625237602b80828cf717d49354035889e00d433d88dca8b3157c2355417a82e4ff26b4c57128b24ff265bccb70cb235a2ac7d4b9077946ee8dd83daab1b429c8a082cb21f1538600b94e0ab170d941de5453a8a605aaac4c5430ada1ef48c155878aba05e2ac2c5550b06470c8b9527d855649f2ac1c28911dd56061bf8e091bf222e4461916d10c651bc3a883aeaaff241ca3743538db215443ba848f0ada48bc45b88b9113645b4256878b0f0e0d4c225884aaafb0dfc144865327da23baabdc667076a55e635187c111790eb614483ac92170ccc3ab48ab9156242aabbc5fb07ed55d62b68586a8073a8c3719402aae70e6c6fc548186765202a50c5532941462614b91888a5b0cec296435f868e0d7a9e4c39b2791368601b8da0a8c70e0ca315545857e5512ab8c37104794ebe01790a69023018c40852e180da4b826f3d3af1bcd24862ba8920a4ff0e6493f52398c4648e2ab7c547143550ae03a942aaadb4a0c9f882ec998f0e64663552d86fa54b2a9ac1652a69539e27494e6aad70e541c9839119a955a617484c505cd559e1c4878aaacb0074092552f8a8e15244c3416f870e05baa96d18f02dd54a645b916b27554d0e2ea9342aa4725f44c386d91305547e3fd8e28aa0b17641f55503897e0baaa80c571162153ce0399286a2d338b46ed836b22d153c697a80e501c63e1aa73c07507f9532600a800b0181531e30485bca9730d8c17454778ae20e5491b54438b1648d41d95411803a003c06253bd81fa049294ac18f25294d1621b83c907be16f224bc3951d79046e24b811a892b0ae424a534380920fa294ac19304754a46a078be883730dfc0dc4b558a8a150c5aa5219844a088c7f44cef99de2bd28fdc5d30bae0ba28edc5c5015d46462ea83e8a2e30dfc1bd8bce9aa31c5438f8d50a2b7470c3c54df98ae237e284fc2b706de0ae48ad507ba7e20bac174818f250540d62b3846293e727cc57a5017831e405a4f9cae71d522c0249fc0a716e124e64f9893f04f624e24f9c287050227ca08dc2b7023540be0a18104a053010c1f34ba98a8e15242a28ba8892b1bbc24a501b8a8e15145ac5017832207fa129c27b04a525864b08f74a02b0adc1764ca5889e3292808c0a9014a2df2803c77f056a4d0a72ec5d90e01345668a8e5ca00b151c2a28c4c9fe70dec1bf8a0c9f9f058c7d1d197252a0dda7c7d167076539765de8bd704fa2bf26c2c5ad0b421c026b5c37f298e51ba69fcddd06fe464268cd16d281d345668a8bb705022bd268ac27b050e2bda35cc02b01ce1ae267fc9b91322503c4f54cefa81e2c3a662c5470a8a150c6b54cad85d61afc12ac2552689329e445858a98eb020420547c38f860eca59bc56d09a522fe1968b368f4b00547d147218cb20e24a0846f58b7216bc3a346e98dd21bd2383c5b90b4e1c1a297c0ab0caa34fa182c7fb1bb6026c12042678dba539a127c377060a09ba0a3c18302fe51140a38279049e0e840bf83bd0686552c29781630efe1c843d587a90afa050c16387a518ea0a2c63b8c79214222fc36d909f04ce2f24800821301ca09bc0f28fa084cf1edc1339388917f33fc38b8d188f4b14bc12783a10e421eac2be8ca68e43051c13c824f074205fc1de83432a9614bc0b1877f0e4231d414588bf1792397410991db06ee1e943638747077a058c1bb826f1f22076424d8cad179122fe1d0877f0f6e48941bb821317911c86127814704f2552c29783a1077a0d0c63b80db22e21c8463a8285198a33bc36d90328a5f093c1d2814704f2) (ReplayFast.packedGroup 6 0x46e48db1080605346de8daf09824dd2458c5e1263a1a4446881ef00021dfc3a2874d1d2e053c6e48dd11b9a10762e086990c290fd61b78369062e00042988537040e06f420e85e10c46188431285f70bf613bc7c28f9906e60da4138836f062e22c447d83f5102e237c9938e7891bf1dfc17b88db1a6234ac46f86691d1923ee1b9836904e21dfc76e8ebf1e8a0bdc12488de87eb0dcc1b482710efe0fd473c8ecb05f2134446f8d390cd234d21fac77f24ea0bdc40c887707ea3a3446f82491cf5237e6698ccd0e2633521fac2f70efe13441fa8d391a6a053433392d91cc922c61b9836904e20dbc18b8ed71d6e39f477e8f0705fe13446f448179e9a1c8e79b84051bb110760c7836f06d20c5c00082070bae06f43c187810a6214dcada85bd079613bc39187690c6a107445888fb1e9a205c2028e7f1df23cb426888de902f36dc6d882f709a2295a391c5310a6e0f2c277836f06d20c5c40b841d11621c8c47dcdd51e92101479747238efe1c8c17b82ff1cf922c66da8ebf080a3aea40bc3cb06de0da418b840109da3b542988537079613bc3bf8f8505ee1c8e5348a570e262982276ceb71cfa3bf446d8f0c883b14c429b83cb09de0dbc1b483170efe293c53d8a8f0e3e3c3476782f51d2106f63c0877f007317e43b287428003076c0f681f10002107401c81bd080201041b789150e461774ada93752576130417581b309da3bf469b8e8289db245439184c1257610041b988ad09da205c6648efe902f1d54734814d1d1d13b62ff84ed1dae392c0a68e7a89db570440b869111a213b240bc8b1102e39e40a68e4891633adc7838e31257d205e03188cd1cf64afc74647239e9a100c79b46d589861c02276c4ed0c2906f601c841d000210040f881db0a6214dc0de95c109de1b5466788fb1e9a10042018e7f1d763be497b82f509a21d4c2c98817029a14144588e530e46130c35d8f2c91f73d242018f2e8dab14c429b84ef00820dbc2ee937507ce4aec25084c105d606cc91386d51e1a3a440a68e6a8dab0dbc1758369062e1b5475b8e7d1dfa393c17f84d119fa04345d046d5ab821b5473c8ebf1c923b3417c84d1059a33f236ac75305ee1b547478e411d06170c16686bb11f64b6a36ac75325ee205c45886d509a234de0a68e568dab0bdc3be814d1a6e33f439186d51cd137a61248ccc9b77177474d4d559e2633b63a98f84997f13b465f8cf304f63552667cf3b08063c72664c8e9047922b62e085c31ee513b634e8f7c883b07d47b641bd800201ac200934c80c31e0c3bf9358807300042008cce800307d40008039037a3cfa01cc00103ea00e434881f11e02076c76181ed1dc6018474392490efe018c2fa8ea525b619ec95f88ad04860bc46dd84c9258e3d9a0dec00103ea00e434881f11e02076c76181ed1dc6018474387810efe06f4715824700b622b40dd92750bc20bc42768f68837b07d40ed81ed03e2000477180390d223c0476180611d0e0ffc66440618f061dfc02f935b05ea4afc2f081bb24763d9a000c03924921a440f881ed03b60da41b78eb500020c5c03092b30bd2107473e8e0f19da3a4417b92db037a3a0c1248421271e3a32676c77f122a3a0c0318ea50cf64afc12184c9258e3a3220ec5e90f061dfc02f935b256e06fc95f8f071e1a090cadb406183b60dbc1b481f100020c5c0f680391d6a492402087810efe39e420e95c11d7e018446783f31d9e13243a585ff2b6638540328ec10866022220ec04100d61084044400183b607b40f880391d6a48b446991c7000217842f4841d2b8100060ed81ed03e200e475a86910f021dfc0008ced256606fc98e824305e236ec6f48e2f8c0a13b6276874a9bd3492434892bf263a0bc40df8243256614ec3c085310a521dfc29b8de90e9617fc4878e2e9bd313241f9890f1c4536ee17881f11b76243c70d4dbb80721a4493a890f1c6933b60ed8ccf08663b0247fc4e91f3510761b7836903b607c448a831907961e0c3c0818f2b6a16f475d85db1d9a3a8472484e91b75000620e8915083a076c0f681f100723ad434887830efe000403191cd11fe33b412495b71e8933b60de82f1121d23fe1b9878106d21dfc1218271037a17fc1788cec8003076c0f8841d000207b401c8eb5245a234c8e3837306d223fc13885ff2b6a3aec50e85ff2b6a3aec75f805d1c2a019c93c8de9089e3b1a47fcebf00ba036c70a441d83b607b40f880391d6a1a4420e88ff239a3afc02e8e14a39b4acc0318e2291ff0dbc1b488fe9c633bf40318eb6883b1074664c36f06d2076c0f888ff863223fa20eccc903b607b40f880391d6a1a44020841d256638d417b8e1a883b3b0420e924499930dbc1b481db03e20c640f680391d6a1a443c183730efe47341378cc92b724acc12493591c6156e63c1877f1c2a09349ac8eca999306f4adc8cc8a39b0dbc1b481db03e20c640f680390d220dcc8e681bd121e09c49c795b9883a3b029acc6010d294736121836f06d2076c0f88319121d3ad63488eb51dae4bdc73d91cd1dde0bdc96d8edd08424d628e6c6911dae4bdc73d86910efe24542758edd1d4a4b6c12182f1258e3bac48b92e11c3100e60f881ed03b607d43be886711a256e47718eb51dae17a49958eed0bb656ec77792bb0ec23b6c8e685c509424c7c26180391c9556ee2f4932b1dda))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc1de8d211a5a0ca46a343f58e263e120dbc18f0bae06dc40b937506e60dbc7b192d9097e4dc4175823d009d08de0c785d7036e07bc47d8f13046e1e0c3c095b50b7a3d341b4836f1e6e1014276831907ea178431a8a4f05ee3b522f0c36f06d20c643bf8ed505ee29a4530871307fd0fd61b983690efe3bbc76785e1116218cc1fa82711ef609245c78a2d0cce288a458ca87065a293a2f0cecf1dde0dcc1b486310c6a0fd41388f7b04922862276c7650f021dfc1eb43ffa48619ea1ebc4eb0e8106de3c18781079639520b0c8fb09da3c4c11b812d0ee60f5c0db83c30bce016420383ff00621714ad38eb911a6234446b8151238e1a4492487cf25ca49341f980830942152c247843b0ae6057c4268837237e22e426b858525d239247608593009603e4051812882bf057c0b08d9903121ee21ffc4070bce3aec2f08f2f07fe101c02c85e70efe23443489249037e4c741f9824305e213249638f29122e052470f45e1a5d2497c2f041b789da08dc0db8f1907f23c722f0c5e907ff4b2479241b787ae3c4c11b85c50812178445881b7238e234c30c95a52b820ffc76741b7846e3c4c1eb85e1116210240db8cc911be3b347508e4891bf10242e287810efe015c0e082f102a238bc72b41b78b8a102497284a1046e3c4c1eb85e11162012c07c88df00ae07041788125036e3d0c0b984151bed06de27481b691bf03e402587830a760dd42988529031e3afc76783cb058a06ac09448b1881217141b4836f0e1a179418c861911a623448e3869125d23afc76680751d42392427492068bc310242e287810efa176c2f085e50c32234c46891c70d224b9497484a10e120b9445845e18bb610242e287830a761e041ba85310a521df40c788df079616f416285e10c32234c8e392e519921284172870891bf10242e287810efa3afc7a495a511a6471c97284a112450f5e2768f13046e1e043be877f031e1d343a987551f06176c3808d1d09420b9446f83d714ae102497288670d22332427587450e820bc42f0860529623afa664c1511cd5295e3c1853b06ea14c42948f2f1e320f2c16248df8b8a3cda1ebc23709da1d3478987551f061e043be8d1d05ca22c420380590ea6179c3a6812d0ee61dfc6aa8f371ce6369427583d70e8913b62768ed49163054472444ed91f613b4ada85dd1e2608dc3c0877d116217fc27588df097e248e3b0870091bf56d42f0892311be101c48b8a572656234497081511c19295e0a88e689247101c07c84c126ea10947aa8f59122e170c3aa8e2700da2042458c4ed11f60fb4ada80010c1a081c789860b1f0a101c02c877f124645fc2e085c30d2e03747b98293089a22c247dc0011bb113b611b8f4d00ea13b246fc1511cc922c60a88e6089db13a420991ea87eb1dfc0d7423780021e041b4877f06de0c5c1fa81ef116236dc75b8f011cfa17a411b8f0d09da23ec77c88df14522e8477e48df8b8a1e043bf929d0c321d348cf88df1e0528a62f48057145123ee0008db703de3c0427685e900ae1e0c29d83750a6214a40c783c90bba0b1477e88fb145328a446848fbab6a17fc78380011b6e07bc78084ed0bd21e043be8a571e1623ec0d18d1d1e061d349644a578bd2170c30b86991e0523ee027877d06de11343b084bf195913b620484071df23bf430295b4846f00044588db71d6e39f41fa81ef1e020dbc95b869111a208dc27684010812101c77c8efd1b76013ca81937489db369c785844d0296393a11bc3f503de22c47808eb71cfa4adc34888d11026471c2f480011b6e0a8411b8f031bde105477c84ed0802101c9ba8efd097e23ec7858f070e9e1072276c5c11d6e39f495b869111a21c342f484ed0c2e23ec46fc6991e0d105601585c1082922c61fa81ef1162237c52b8cce993b12fc3804a5787ea22c446f8c9d14ae1d4c2f288df25d21a44468841d19a5327645883f511be32740a78e8d0d563a1264ecc9d19921704669c14f1d1133263a985e50c2a23443488cc925d2334c7654cc994ae015c4914c9d8ea6179434b8c9d1d8e39e476585c119a618644689249119e3322669c407199323ec75f4c9d8d2e1d4c2f2805724ea1a44468814f1d1a3a2496484071d0623ee3c1877f1b55237e0f780011b9236d46d8875311f6332464e8dd10c02370c46f88da99934adc34888d100be1d4c2f4800122fe185420085c50b8636f46e984bf26e9327634c8dcc91f74adc34888d10bd200043c1877f2b6a36f42e286150d2e373434c868b1ba122c61fa81ef06de0da418b80010f021dfc45888fb1baa2e863028ba091f7295c64e860511f5327602b83cb0f061e043bf818f2b6a16f42df85db1992333c5d08e911efe1d5464e4ccf829e3a1a664c7810efe33245d08f6899931e043bf84091e5e2e86273874a91630fd40f7836f06d20c5c00088b12b6a2e847908cc9080e102478c4cc98002237c6e14ba19f321e043bf8ba1199237246da8dd51b7a0bd43a185c50e9a0702664c14f17431e043bf8e871d223a0c73f95c10e961d0c264874d07e64b04ad348b1800222c46da8a57829e39e2458c001116217fc6ea88fb829e3a42458c0011f320fd40f7836f06d20c5c30588b105ea3a5a458c5e103de000498e881910ee22c426488fb1d06053c6e148fb80020fcc20088df080e3a1c790814d26ea130472f48df8802) (ReplayFast.packedGroup 6 0x287475084a30892062446888d724921f3c056926d010603dc0658ed71c9e039c0728def2572386a065c43b0ae6152c250806103b2075c0ee8773029e032c6cd8e4b1dc239ec425804b01f2164c45b81290b0a028a065c14f0942039c1228d951b2e032c6c94245887615cc2a586cd0ee621348df91810e1a1dc207bc4070bce0164924926d087602b42b984c90a9612842e183c30ee605841228755029e0b1442691bf01ee460435d82b081ef03dc77042b181ce039415842c581ee367a158c43b109620dc44288b7112211542c293db0d3e198c31c87b315922b1454084830d6109163b98d9d1e1a148446787f702a905863c0877f02c106262f3932b1e2505ae2e184070bce1e043bf8867238e492446980ad1b4e4a6499584c91e1a1d340b0c6070e8101860308ed481ef164c283408d8f021dfc3b3808c80c300040308dd8811b1814273874080c313b40b080611026471c046816b09da018434888d101ee101c0b081eb011a3bd42f595b10312369c7b9418989da018434888d101ee101c2f486170d2e4a643a6805702c207ac0468ef507e217ac0c4914f0bfe4ca20c4c7830efe1a2c11b8f7a811b05840f58ef502c213b403088190d22234407b8407011a21dc33d84c90bd605840f58189048a1d3427681610efe0ce440b87450e9e453a122c15f1ea10626276816103d64a642e1881702be3d620b5c7810efa0b842ed870909423cdc097c5c508124b9207bc0610d22234440984ed0bd205840f981eb064614a40c7808d025e0f242ee95b5115a05ac0af842501ee4e3419c834705be0d0c0bc82b1048a1a7c30a81890c4a17fc7a3874f1e91062634f85e903120dcc1b4877d0efe09c43578303049218e45108cf7172233d466888c70e2a1b3ca1042458f060dcc29d83750a620da42948f731e86189416282711ee21abc8a7869d04921d3c679416b8f0614ec1ba85310a523b8479d8f59058a18047ae8f550e9e1a7430a412f82c2018434888d109da07ac097816b08123c720b5c8b11dc104be0b0808d00c21a444688813238e13b42f481eb025e100420c8edd0bd63d0a097d5b11e6e1024972861909421d342c9850c80c3015c276816103e607ac03084010812101c046824503560d1c0d18343025e3b6c78c92bf02d504be02b812f115a0e32097cee125664afc097438d879217a402b931d05e2370412187810efe063c9c682b1257e0c0c312919f1e8e3d247a18df70e9e089c0738b1e86071e0c29d83750a6214a47bc8f450d5e0b1465f874f1ef50ac62f481890f0614ec1ba85310a523b747768ee7058a18947778eeb0d5e1aec3a78699083a18e45669164848b091476d815f1dc1091695992bf025e057c78c816b8c4a3ca20afc0f7009d04be7aa8f3b271e389a07bc3730bc102363c0877d05c21db468e406189da058430580611e6e00c431a406180ae05840f584ed0c163bd495f92b30bd24c741788dc104861de407b808d1ef238cc0308f47121e28a474740f780ae05840f584ed0c163bd446b87cf24d6234495f92b31b82090c7948e1f1be6023c07b92b71cfe01b4030930d1e3103de79487830efe56dc797408d80ae05840f584ed0c163bd43bc88d70f9e49ac46991c711c22354ad88dc1048a4acc2f4931d072e06241918773078200c450e92e51d42129c25188dd02be0a14140827d011a231c15886bb0da61b5c32e80f7087e1ed409787d308d903de3d8845506c222341c6880302d502360b081eb09da182c77a877911ae1f3c01888d3238e015cad892e50946129c7508a1d07821b4493588f71b82091495f92b30bd24c740c483230b3610f43bd87b10c92211c37282ab06064adc0aa87ef011a03dc3da430389da37040b081eb1dea091419185e900ae4c741cb88d70f9e00c446e82ab05020f0493588d3257e4acc0c4877d060604bc51487b50faa224423b87f5069235223fac77d1afd1b4602b877911ae1f3c93588d3238e2344ad88dc1048a4afc95985e9263a0bc41cb818906461df43bf874d0e9e28641e08031143a4b9475088dd0dba1b6436882810f6610f43d8892b0f3a237a3d8c7f50f6227dc0aa477b887a22043bd4779ab62015c95f85e9263a0bc46e082430bd6185c30c86970e9a248c6d38a1900620f046e082850506091402b92bf0bd24c740c488dd0f961f3c8e38a1d0ef24b9250cc7810efe3cbc8cf8f2892471dfc06e8f788ef31df43bf86dd0db21b4442a843d0ef22494a0d88df9ab60d0c68f46358b8a1e043be82e10bb61c2468e84a10e9a4c7c8db95a48c1705840f58ef500ae4afc30586351ea922c62f58f50902f0b847b9463589da182c6e082430efe03740b081f303d61ada305c057257e13b495995b51b82090c30588d70f9e49ac31a86010bfe205c7118f491bee4adc04793691d05205eada84ed0bd2015c95f860b11a2235c3e7926b0c6a17fc924931d02c207ac1b9877f0cf610949c68e07047a1c5c38f804f068e359231ad38d1c01182e02b92bf2b6a13b40b081f30bd6182c2ff8f708c1717ac02b92bf2b6a3dc4300860a8bd71a7c2f5460bab6a3704121877f0c16037434b85eb1eed18963c1837306d21dfc300938f04de1a522f0d38d047913b60b081f31ed908de3c0877f0e821d0c26482f107fd06de3db939482c305847b68f1300020da41b781ef046e188c2fc86250632)) (q (ReplayFast.packedGroup 6 0xcdc9a548f78aca501a46fc2b5074a532a198c3792a360cc246ec37f231923563be81630ad24612458c6d90db628ea456d115089e3fba440c2b5066e0baa426c975130e258c305940e908f0dfc47c4817856a0cdc1ce83168da70d1c0d182ee8ce347142c544a787363af20d0c1a1230a0efe0b1830b8b2a257a0e1c59512f906861e48f3700021df43bf836f0b5e009400985b9038612842558e7302520ba40d083470e823e1418586d915ca1c4c561430b8efe16e42d787411f0a0f2c7a6802500362b0426881411d2d06860e184a1004a004c1e48f37095639cc0948847099200041b781c30942009400983c91e6e12ac739812905d2205c2e683cb1e9a1df41858401094e2b7436986711f0a17c40d088730cf602b476a81e51bb106861e48f3700023ac401d8187077e47e446381a10dcb192c7bb46718efe16bc2dc83390e85129e27b800106de1284012801307923cdc2558e7302520ba4253877d0efe16bc2dc86d9158e2b94338870d0e860cdc6b48a708ce31df43bf8ae500020dbc1748f850e2a0ce4532430b8efa220454586d9150d070e1e48f370b9a070c40b830b08022202185c3c91e6e0004758803b0ce1070e42683c91e6e0004758803b0b9a0dbc1e784c703860b0c174812106161004338d35303590c2e37283cb1e9a0f2479b84030e4607f47b641c383860c2c279888114650c2e3bf8a4b148616bc2dc874107ea28f20e1c0011d62061c1e48f370b9a0f2c7a6877f0b6a16bc1df8025003616e41658f13115a100427981ad0e82219c4368f850d2249242f886bb119e215474b814506160bc476a8063038649bc12186710d2a3df2456c77d11022a2c36d8a86909b0004758877f109a140427a884711022a3c53d8a3305963c4c93e8341149d22061e58f4d0792006c00980890e45211e000836f108d2136000836f102e28ec423c34705d1205e0008eb1004a004c16182cf025239ca407c3cd079e3e047c1853e8feb159c05f846a8fab22e48b68ea28fa70e94a4047b1a9ee0ebc1ca8a688f4b043ca29477b94ea29fc1e683cf151619447ba8f770a7d1de60b1855d05891dce14a91628ed72a84a078a108d731b4435c46e58b2a25c236bd19b1bb91ae656986b915391b463688a950cb2282a368c6510ca6280a35cc65113d5197e1cf925a8cbb089464a4649890e122c2ac82c48c6b006c01080d68c4b089434d8a0a8c17329c48e4607826e272a302c57d0a7d17ae01d91ba8bc32aec36e8a468bbb25444ab86531279176e318829b0d5d166e9ee95668b2b10f48ee452188125262276c1a328e2461a170c2e1293512fe15a93f288df0a341d9446d853e552a0c6c01b002602220c5c18b031a1f5a21fc29722c510f62c9858f0b223d847b19184882b029c9d443f1aa3e22e21c6c56d0ade13ec5514375820e526a186c7fd113a12ba181c395075d0b868d1842885bf1b34083939e858b1dfc2bd918485631dac381426d8b8e185a122c3890ca6151c3c641cf808623120e6c5cb2b5506b601d931e805b1e0c3bf8601005901868f280608313123c9ab918282d711ac244416188de212a0afc7810efe181c186874282933db43a78f8281ef1dbc28640778c721a6432f40618f061dfc3008625005b1aac345402b8f021dfc5d0400180c201dc20091e500ee00ac03081dd0002370c79f84091e7600b478c407780563d340c78061029206ac2ed860902be23ec0ec81d703ba01dc7718ed71dda3b9c77080f723e2062207bc7830efe1a5c34c868b1dd501de0c78061029206ac0d681a70bb601dc304815f11f607643c1877f271605ac0e6816101ed073603081dd03b223ec30480772716333c78040f780ee03dc0e68cd281ef39f402a80f7262a09b478341cd8312053c74741898eaa165446991c7025e3a8420a814f094239049998de282d73bfc0a78e8482c31a5c34f869d0d163dc20afc15f11f600ac03081d91e323c7477c8609029e47c473f415f805601840c785dd029200b479d41498f061e041e594c681970f2c7a6402b800200ac6ec402d80c207640eb836f084a4dd425f84c105d6057a015c02b00c207747b6402b80c2075c3c187810bce101c06583c90bba56d4932860702c200ac67692c9243e3b9a015c16100c2032cada8607039e07340e487830f0217741e49265080e179c0eb88d1249202b4264802b1dde3bac46793031cf6052470c402b880e179c4689249015a132446b87cf00b20624015802d048a04b40a2816b01f24e3472d4245848a381c4678de2848b0914467938d1eb906260418151029e039c072816b031209169c68e8483131e940a280d901f238320b5cddf240e378a0b0c061019607640eb8ed71dfe4e346f786b91e05032e03081d901963c4a07bc03111a6235c8e387cf143a020c22480e701ca37bc3a48e1a8197032c20385e700b201843b980f7006205ac6d18151029e3a3c0c4874d0ea63dfc275816082d701840b582e50062101c2f380590ee605440a78d951c823a7473587530313569c75c88d311a2471c924812f143a02b42a5848f096210ec2b9935682d7176c3c0877d1a3a1c243a684a12b4e46dc09740f781963cb40a8814f1ca639fc261880e8197101c2f3806103b2032c77c932b11a2492405684c91df205440a78e5329e639fa065c06103b205ac20385e700b2075c0ee8031025e) (ReplayFast.packedGroup 6 0x40aa2f0c39f237917264a48959127a25444a085710caa3b1201ac5c9006916d61528633004a1ad20d0c39b0cf203449e040cb8c6a032c71e85310a521df43bf83bf13a616d45568aa9140e15c42a38583117245b4ab386cd034116d601284711ef916561148a0288970dcc65f43bf8b22164c012817b003600842c780d7077e46144bb844b1eaa11c4713444b87963cea21ec99701a224da012c025038710f44e941af8a9a123c0889402834306844074025804a070c0d785450bc229aa0d7c0250cc6165422540258b6a06bc1cf80251ec61604419844b0ae2070c331895f288a295ca75858919a645ec56445e18896198c2b883950f42128e653892a892f1b54173418d831a2a3a225c1af0dea27c2012c1af0dea00944f8438d86463782012c0250386112c3318594804b00940e181af08961aac37a866311f60e32012c1af0dea27c401289e30386112c2b88589117245b424b944513d621944cf44978cc6070c4af444b94ae51144ba430b8ae21e6a012c1af03861bd43318025061651144ba849713161784525430b875206bc35581c30dea198c52b8a7106fe125c5508a4b065e08741d787b1072628b4556856f0876162445b88b9239e45b423c876b019a084c6fa421d994e2182012c1c30616295c012844b146100960d786a9043a0092225c1af0d561bd43318e81071b26944f883991d790876280821c804b070c18581af0d52169c01280130b721c2409489c514ae0f2c1e481111cda414c82b906320ca39c483484030dc6128c5458a9d071a112a185c1af0d565114378890f061625f44b3896d02223a043c889690eda0c94825430b838606bca228975121e1bc437a83c90616292c51b8a3b0ae2043c3d29053089e41922f0c67128c50c2e0e181af288a25d437a944506162ab44c58a4b0ade39322dac1af0dea16d42d786948bbb0d241a18706861715c472641c3889206bc37a86970b6a16bc1e583c906162a042ee9115224a44dc5d085e70b8a070c853936100623f0c0ed86952176090cad645dd861606bc540847f043b063449b89b307960f2410e45959d7a0e544d6430b8256165418581af0dea2b942b88663079a0f244c385471d7a16241a6839507360e6445c896d12ca25a48b6829d0f16530c7409522861706bc1e583c90d5211fc2ca893112e2063410ec0811f6608747db41c38b8a00ec9b041af861606bc009802103861de48e580c10da1070e0e18182858b0b142ee914b0ea243ea2eec74f0eaa440a162d10122a61d4c8a442659162178210ec4031f89070e162821d061606bc33181c3239609920e1d4db0b4e16e436889d304c22aec38081c30b16260c45c87fb22da181c2ee86490b2a1b64ab389628c0f453436c8ad30c0e283a368c77f0af616441e683c9230a11ac35c8f748c93283c70889868c0f255c1458cc8858b1fa4303821d061606bc2d785a707960f24a6d8649109a274c2ab84ff09fa1dec16286370b263262324c3cd07925162303c1af0af609960bf821d835e0e84185877f0b6a16bc3bc89d304c20874519868f05324ddc510421d835e1de44e98261043a14343bc89d304c2058c3bf8563230a15f4285421d843a06bc18582650ef2274c13085070afa235412fc9eb0da244ea10ec1af0ef2274c01085b506161dfc0b183a10c920ddc10e8a4f04be004c062856309e605e40839377077a51141918a570b0a22ec3f9860702a9192632485b50b5e0a643474649835e0e8401285b919a909962da85af0d1e0a640d785b50b5e1a3c0b183a106161dfc2d38013077a1924219843119a60ddc13283430366080a669c0250b723e42185c1af0efe16d42d780250b720c2c0b18cd307421a3c109829506ee33567c883bc992f325c402865c99a706bc1858779030533461c983b0999f0a7c76c4cc9aaf2162a65fc001047521362ca884c97430f2c1e49115224a100c89b4b91869a3c22297c3870a5d2b962ca898a94e329c424b8ae4963f15c44f84ac9917245b467f4ac780020dcc14a823a8cbf0a5432f49b98792536c233495f92ea15c475e8589069a22e449b895f1e4e26e2562c28d01dd2b0e1bf8f0895830dfc91b46078c0e2692130c58103062b041d094410dea009400d814104c2269430383cb0042035c4df909d211e11c48004ac18dea16d42d795110d1d09862da85af0e5a4a8419f8e81063a0984347444b88964d2255dc5490a8625f2547c3cb07922a3c7dc84031547101c7d84a8f87960f24882852122352a061e683c90d5240d253dc585111222f237ac6f514d30ea499e4a6588021432530d235075d260e2ca898292ef16544bb4a478c16219237ac6f5054a26b237ac937267a0e843bf8581004a16e4aa594bd2a1a3e4441983770dea1a1437a86630b02529c2da8021043a05fc3fa8a4f148e295e2a3854515391bd61d0922b0f5215f437a4a4f8ade26fa523c585116e473c4df89b9132e03449ed4a3d854a552a519c1630ace4612514c345077925d62a4854512e928861cf8163004a16e414c83bd06863e441bb820b13b624dc00d8025027e15ac4c889a513c6267c145838120fa3bc4303927f0afa27c250ed3df0779286621d91b29423153caa849f7a9f24f9c25849cb82b21fcc42e83ae92470cbc1d747f5879a0f243fa47e98ac24722168c7e905a1243e012801302450cc61ca833091f7))) (q (q (ReplayFast.packedGroup 6 0x3c4c0008eb10072376401783690efe0dbc76a8319062e4c2c7a692db102647e49b68f830c9213ac0cf861b0b8e3db2015cf1300023ac401c8dd9005e0da43bf836f00560bc41eb84271daa0c5c09e80751e9a4b6c40991f926da3e0c30d864929c63db2213c1cb00550f5e1b4836f0632014e039831a80573c4c01c8dd9005601cc0a2402b80a63e141eb802b1e990f5e0298f851daa3c4c3c1877f0bea0f5c40c8ea526b6090c74b806d1c7a0944adb8f7c87af3b542fa80531f0a3c4c0008eb10072376401787810efe21b41eb8f8326da20143488ea526b63a5c03684eb1c7a1d2c12885ff1ef90f5e3be877f0ec247dc968863509423cdc0978f6c80a73b540288f1300023ac401c8dd9005e1e0c3bf9275102647e49b68f8307ae01b403a8e3d1e9a014c48b8f7d1ec60814354842687af3c4c01c8dd9028b053c74b4053a5a21c8a01ccf1306e614c41b4836f0a6e051477a805300ca01a403580671c7a09bc76a8f4d1d2e0c5c12382f500723e1427784d11999014e789836906de1774368805307ae1d940f4831887af3c4c2ee86d100a607a43c083690efe0dbc18c83170bf20f5a24bc0010f021df41b784968da3000475887810efa0b0c1658f830ed253a2029c5dd00021e043be836f00a61b4424bc5d3092e53a2368c6351f0a3c4c000836f1f060ba40f48ed50ea20bdc68046358f021dfca4540538bba0004789836f0ed20ba400987651f0a1e0c1b7853703d248e40298ed48bbb3c4c31a86490bb91ae694984c305cd19260008eb10efa0b0c16582c91f0639cc3b0906e8bbb3db431a89151e9a179c0008eb10b8e051477a85dd25763cdc01d8403033e47e446989291eed17767b68635122a3d342f381451dea3c4c7c187550bb918d67b68f850bca35540a28ef51e2617760008eb10b8e17748fc88d30c2a181e34f8f768bbb0004758923d25fe39ca0eac0db1c7900e600087810efe00e40ea41458c0e07ec7b681e11daa177478980011d620da41b792ff1ce648f4402869125ee3a5c922800f00863cdc2018f4d122a13a418c81448c0f07ec7b681e11daa177478980011d620dbc00b800b00d6019c7a68e970806233479b881325a247e4174923d1ce6130409445dd8bba181c0fd8f6c8c0f17a40008eb10b8e3c4c3c0877d0efe0dbc3038e7305ce48f440291f90d22234c97b932b2b4a3a5c7c1874d1aaa13ac94986258b421d02303c1b51e260da41b7803f248a3a5c18b82f5180d17760f08ed48b933cdc7bb80011d620dcc29d85291c1608fc2358229194916e6009823d0476023c8f345af874232322d3c36b05cd056e111815a8b07004c5898002887b003c95443cf872a070e14388ee82c315d43bb848f0a86160c45b916b11461e7c3cd84d306b60582009c01303850f3636c854d12410f26146944280271604009818286070e542b88547158105ae19a85491c1248d401040d786f2248a012c57b0f4d00861be830280370e943d6401382d6004c012801b0042035c91883c913b6265c6e789be879310f44df4035873a00d21dfc337242109862b88eb283df0e6cad04175873e0a548d7416b82d605d41df89d30dea2c7c2c488b722d6004c012801b0042035c91889f1137e4f244cb417580260efc4e98a570fea54ba0b5c3bf294d04ce152950c80270efc009817e806b0cdc9b54013a88a004c012803501970a943574035802618c41df89d300260f3c01a8a650b1622e48b680cb08fe33fa065c9ff15162a1ca6c8a78802717240658a33079e09841df8133077e274c06585c9146615ac00982990b5e2642009c3bf04c20f3c01a83cd0b720f240098343077a0d8c12a817302ea05aa009c5a70b721c040128013036607bc8a890df215618948a64261877e274c01a80cb04c21724519848b09f615fa2e4c3bf091200d21e7c3cf288a058c0658563230a0efc4e98a570ad62b242c443cf877e274ca2283cf13211706152834928150f3e2c588b922da27ac2b183cd07920f3c2a395670d9a3ce426345b58a8e559a2d7c5af12a22b5c5528eaf144516beacf89ea8797475c432426587421ea212fd1d7048907be1328add14861b8c55a4035806a0f341e49035137106361c394ac81b3470c91740c98a8e162201ac3c9019244341e5911d031a00d40f781e901b107be06483c9221a07bc85385d1004a44e41e5911d031a42e4031825f03f6434c12492bf102647e49ae8fe92562408c139886a84bf0f24064910d0796447401a80d883df03241e5911d079244340c6803503ea03667dd840501b10636064803507960f2488e910d225e100c06cca7513fe004c01080c52516251a064c035004a0324356818d01b1032601280c90d6600d42d785a70d7218dc3b4879081930a9435c81ef0192429a06cc9ff14ea195453f40358796004c1e48021080216d406c843704be429c0ed81ed018a17742e485c122163f9c01a90d08b9300947f590d5044e17222e0c5c10026008406283cb0d322a54505895101523f947ee80af1fb1177601283cb0792447489c910d225e42e48ed90d284bf032412f45c9804a0f2488780130042280c22780c51fd5097e2da825e8b2b08a411190d28193004c1e48021288a44ec06488ad0b2a3fba06cc5b5077e274c012801b0026008421a80c504be1e448e485230ac248ac2ee85e101b23fbc7e185c901c2) (ReplayFast.packedGroup 6 0x4c2de40278026009a07bc57d0e561e9a057c4c1241d02362a385711bf2161c1a6915a8107151c2b88a1a80ef1534a01406180860f9202cc00100b23a7c75582cd1c89016692c82cb059e393a02acc130ca6305a01cc7810efa176464e40339a32216a016c5e704d900ae015802d19d2199c675402d8cf219ac6c6402b9af633843348d78805300ac0148f4d005a3db40f38ed50bea00a47a68063006600b47b6802b00023ac43bf81fd03f237643918ef5005e175496c8f6311d239cc70582230072201434881bf257e090c7be86a901b900e60008eb10f021df46d081991f060b0c1584033805a3db40158039002600ac0148f4d005a3db4019876f0f061e043bf80551efa17dc0fc8ef500b216f454684c90f021dfc3a083f5150501662fb80011d621e0c2ea86291e6e325c7bb40558026198c0da802d1eda00a47a6802b0f060dcc3c083690efe07e477a827104922e3c50b8cdf0cce523c66d4033805a3db40148f4d005600cc7be805510f2206c0f38ed500c64afc0fc8ef480ab19ec01cc1e71da900ce0168f6d00523d3401585f70f061dfc0f38ed50bea018c33d8879103606fc121868d0d523d8a016c0291e9a179c0008eb10b8e183401583730f021df43bf802d0ece057c76a80331bb200e42018f37257607dc7c18ef51eee08ec34f822500aa467c17892db10261a448fc88d101ee066c30a8e730db61b742608cb880ab00047588ef51eee08941b9823b1daa0da47be82710d5e0924647403980663764015802d0ece057c76a80011d62171c0148f4d046e17fc7be80af03ee3bd2019c02b005a1d9c0af8ed500523d342f38407046e17fc7be8f6300664d8c056403380023ac443b88d704da1a647bb402d80523d342f3802b00023ac4298877d0a6e3e140168dd9005e016420380331d2e13bc26888cf11b63584439887910ee3b540ef91f90fa2235c77a93851196020c6d3826d044223c2019c0291e9a00b46ec840700023ac40178f850bce171c1e181870efa1dfc0198ed500aa4a6401c82f125b60ffc7bb881310361c4c38791f90b3e359c32588ca80ab101c02c80011d6200bc2f388d111ae1a4492487cf1b8202b495e8083099203449708e3c807300a47a6840700023ac401785e70b8e1dfc01c80610e2e0154056924b248d01861ff87131a61015620380011d62179c2e383c3030e1c5c38880ad10e61b9446340398efa1dfc6b387151a5d00ce0148f4d005600cc0ef8ef48067101c2f380011d6200cc303826c80670004758802f11a647e446582251eed00b67c2802b005a07940148f4d1daa019c015803300724be42e4403980ce000475885c70c1a4aec7c181491b4e204446980f923f203dc739403380523d34201808d1e6d00b67c280291e9a00ac0008eb106e614c41b4836f0a6e3a5c27784d1005a3b5419082ff03ee3bd411d8f77044a327a016c1e5005500a6015805500523db420f92d91d2e39cc0fe814b1bb100a67b1802b00aa000475885c7005239cc07b91f911a6202447180391f0a01847be803308be00b470540338bca18341f18149083a3dda016c0011d62171c2248f77045201da014c0011d62171c02a853b0a523a6c26085a124523ddc22481451c1611a40198229033a0fec4048e3d11c61f6c03b80291efa00b477a414580aa1304914845f1ec503de0008eb1006e1e043be819f1b420b0c7c1876d251d015601c8f8500563cdc07b81451bb23d8c0ad8f6d00aa0fe474b4055837a17940008eb10ba200ec02a85930106052c73981ad0e9a186446991c723f2493464a819f0152087c16191551c1506b60008eb10ba2143443a84a11f0606b48db8da6837b17940008eb10ba200ec3be87cb0f9e471c8fc88d7035a067c6d3861909420b0c7c1874d0e09056e0008eb1083e106c0fc8e971c7a3bd402a8f7701ca0894403414581ee05147b6806b00560004758926125f207dc7be8e0b26aa3bd207bcf3700560004758837306d203dc7b684091bb201ac9308f7d25f2382c99786091daa07dc77a82710d3a09240ea80e302b503de0008eb11e6e174401d802b06e6107c74b81451bb23d8c0fc8f7704763bd432e880d10da052c739859301ee12841ed8449089e382c0b980c6828b07f4015408d8086491201cc08d00573c4c01c8dd903c60f5c0de8f6d00560bdc7a6930b02890bde0008eb10b8e00bc203929911a647e42ee402b80023ac40de8f6d0b8e078c1eb802b1e2600e46ec8f850bca0bdc8f28f4d080e4a640a7815111a23a5c739924901f2229c05642f7837a000401c8204837b078c17b81bd1f090bde0098f1300023ac401c8dd9005e1e0c1b7853705ee1da47c1936d100a1a449748ed5032248e217bc0131e261b440f183d7007200043c1878106de125c1748d0f1a02290417b82f91daa3a5c2fe94e70b7a3d342ea872287af3c4c3a683d70c6a3e143a884971f050f5e3a68f1300021e043be877f06de3db43aa8d551f061d0c8fb85a10d71078e1eb81e31e9a182401c8dd91e26053ca738e9683c7004c1eb819100723c4c0008eb10f060dcc3c0836f084e3db42fe85bd0ba617548fd81e31f061c8c7bb8ef504760b2c1128c90884f3c4c01c8dd9084e05122eec649033d109e2f380011d62171c01c8dd9080e0f5c0158f13062a355494c815111a239cc92480f9015a13240a043d785e2)) (q (ReplayFast.packedGroup 6 0x3ac2458c3272765093e1d1824e915b058c9b7459782ca165a0e9c3a303a50db61b6909e8c770e0431d48a7851232f243cc32d1ced21d619692d690d715cc9d2484d87123ba20eac33b03a90b6600082d8906b0a94a87482b8afa17e43d542bd857a1b2a40cc3a1288120461098f22901f29842c34809832606543bf83a106ed201e3be837690030e9c1bb47cf868e0b22368c9bb01a2264a0b8d1cb0efa05c43689197106a0a7c94a46d182e21fd41dc929482e3004400f87cf01821b443fa83b902e11f3e3fa91cb0f9e0ee4368817e8feb472c0c1477993ae0e8c1d38779051a0ecc42c916b13da1f2e3e589ba8fb7064485890ff203209444c942e385c60d2a3e8c395072628aa3e7c193031e08e40b847cb9ea6275a3d8c19107723b5476991968ef30cd43bc440f8102103a3c4c195031e0bb224bc48f092d1a0e19c86828ef70ba416f82e68def064419d86f706391de61948a5c8eaf15eca1e472b86fe3ccc3c547298a9a1b64abf4703a38655d218bc31706ae4f12380c54728dd1ba62d485bb06720d0438145658e2e1d5a062c3911341000e499856502e2000c1a382c90305000e2b280030e521ba4062817102fa048419189df05c6268473789c1072234fc4f340c58e02004400f872b0ad203140bc47518eae24341d9472b82e205f2380c56506461ba4001872b14c62834a83885d0f7e1ca456c870102e206440088019032a063c17686cd0eba1834101808909fa060a395c9df0dd20dfc39480030aca0c8c0ca818f0ea227e414389110766294442d885d22da1efc17686cd28de1e243ae85470e561834051875f89021ada3a8c7290e021ba41bf959b10ba1efc42d916d0aca1ca41918191002200640ca818f05da1b34a37875d0a8e1834051820309fa0222380c5a90b7606540c7870105d91ca6001856502e20d2a001c0030dd305c44d440038aca0ce44ef80030dd224e2001c17102fa000c2d485bb0e521b4438186d1032606544cd89e70db63bb41bb4729874a0e8c4c6899313da1c4675789ba8acb405c38895208a8315a40bc417182e20d0c80b81710e221d420b8c729073e264c4c6817113360e740118019027e150413e89328a830e744d08325074206441db90af0b62548483a90c505fe431c3af951282e305c44f385410a8e1dd4394839f073a0e841c78191031e26344cd89ed1342264c1c48571055608342b289130f1a1de43d0892511da3ab41128ef08ef319e44dd4565a2d621243d08ef104923b422a0c5410592273a0b8c6cd0a8239bc39487970aca1bc41cf839d07420e3c4c689ed13361ddc1c089b5138226844c9895b02e20aac10688008a8326343bc872913be1b3499f839f073a0e841c789cf0f2e39bc2a085610f6215c43bd8a2f0e2a37e23bdc3810dba25e450f8a5502ba1dea3d8ca490dba2af23bcc77913cd1e9634a86b28e831d0451a477b841a49fa3b5c47f1edd1ca63b5950f292e1ca43bcc99b0db6277a394d4970b5216ec394877d2a1e1c0c7c1476b8e521df44f34751868654823a0c6db152d1cd639a8acf0caa2a6239ac6590ca62a4a395ca630ca6296a394c193032a000c1bb47238e462b6452286dd156d1c8e3918a390db22902391c6db0dc62ac2388c011003210d404440038022006400f81630182000a387ca3f15961b6c56746f78032008c0a046f58dea266a374c3a30ded0b268e585a90022064c01185bb032a1ba40bd812309fe1c2438783bb07720b241bb805980b2266a387c6e9069206440088019031e20aca904707890647d237ac9c70dda0de419783af10b245ac0c889ed13ae49f42ba947b13424ff44c9870d07464942374c6e909fe2702376c39513d91ba637480110046128409485a90b76472c384899b1352279c37186ed13da0e5418b46ed8322410400c8023083604fc4d09039026e0bfc4e3872b20cd0c5e18b8ea28dd304444cd40c582560312372c28d07551b561c19178862f247c43180d68593004401181630daa048c372899b0046006418b813f1e2206440c786e9059239d417a8e988dd3391c17a8e3e8dcb268418bc367032200640118195062d1b560088023032a063c17482e70df20492368c1630efa465a321c08102b10c5e18b900d0631149e15595528a47149c3d685232391149e1b291c90a4e190a35cc1bf24351a1e1d1821302c60ddc15d9163016602e40134683838a484233dd2f529e23e340738fcc8cbb2d5c58b8b1d0ca22c82325c64b1f3a41fc0a890368c97192c7ca814f208d192e0a6814b1f5919260518b4e8187005400580c28c6b154c053952c8c3715cc1f7847a8c3305440a7903a8c130d4407746078ada48ba2fec01d002e004a2fcc7390e6605122eec395066a4f8c8af80208bb30dfc9f683b08b930df405293b102dd16f61ca80d68b3f15ecaca453186f215548bc452986fa0cd48c794ac892f153c08989f688bf00bc02b893b2639109e0a3894c88371cb470b43f986fe4ee41fad167108d0f96247856d09a90f8e3a390070e81004e009907a87af004cab6436980264fc217bc0131f450ac60098fce84db004c941423780261ba20e9c01303a50886009868683c7004c90441d5802651aa0dfc0130e6906f60098de6836b004c34141ad80263bea0cec0130e51066e00991de8333004c8d5415f802649da0adc01324c9052600986ec828b) (q (ReplayFast.packedGroup 6 0x1124a22885710561c441e083c3066a2184040840b11061fdc32181072b0d218654486d114ed215e4a9894b0da22552415c4f10aba058c3bf871107820f0c9c38857270220aa42bc3c107860094273910890571374884482389e213e4228871107820f1c1e18a7d155e215c4a788230102152c73786cd081612b444d887c8f8b1f144c04823904625fa391c72309fe13c43e7c9e10f9e2722391d1cb0e451ec63d8892e8e4720ac39189e890af2b3455786d115a120ae27c87770e220f041e383c3078a24d44d889e9139215440408575081621ec42585931ebd208e3c48aae90131b34737445187820f148e5845113d11f6e42b88608fa326143c48ab888a30dfc2a884508f9f0e543b047c595661e261e083c70f111ec61e083c712961e262a7810f061a52ba388c711239627a23bcc8630f8a50341d54761878e0f0c2ba8713139a4f8a388c50309fa1c44391c9c30da22782387c395137a4f9444a870e88a319442288f088e231c4439189aa8e8315541e083c7021e0c3471447238dee1c8c1c584fd13861d049f394ac8e83155439ac3c1078e1ae2391c79513d11c468e589ab13d21bdc4f7871109fa270a388c55502ba1dd41e383c51c521fe4425857713791c3e2bb83c3078a199c23946f782f6257220ac3c1078a50942a984148ddb05a40be46eb866a0082374c3351a7d1b9e146801e8853194421446d187820f1c36c854d24ae377235cc10f095d1a660bd897a8d1b1b642a684ac896712cc28884b48d0f2f940688c5688bf0bfc22f464984260aec11d843f008e009a0d0c2c90a2606822fcc5511c11172e1e283c7106d16ee1d1943a8b730e2cab740779d4601dc48e8517111648ba2dbc325065234122d8d4b92929165690c85948b530114a988124884f0a4c6fa43ad86f60eb21ecc54727864eaa1ebc39d05323894a1f81c506d61c34375827085930e6c33c8ebc85630deca3b426d84fa08347a08823109908de3248d0c819315c4064401f8ca2007a110c221021a04445d242219726043c68541bb848e016c0dd41e3859e1b9c0cf4003800620aa0eac0030d71074e00185f8837f000c34341b5800616e20d6c00307ad067600193448337000c1364199800608da0cac00303a5064e00182208323000c0ea418f800606fa0c2c003036905c600181ac8293000c0ce41458006066a06ac00303310316001814880bf000c0a240278006009a02cc05f25b9004621d886a8007004494a800280af194c2a3916e8047445489b84091f85007e2a885d88023008c14d801100460a644d4401194d2004200cc65322dd004601180110532008c1d3877f1352249c47e4011884e008c1498171018a008c12185b70b62064402c81f703f21f3c008802911963b547bb8dd91eda10042e5805707b21a643458f7c802300444d487791265004606a80110326006400f82b1131a279c4d489d713be266c37688a680b305c406280d502c616a401185b10b76065438881e31eee232c014853b01aa15740ca818f131a1cd4114847d1c16118c0b9850300720b9c02c40d591fa25ac4fd8a6d128a3bdc53740c58532008e3ed829f0046035449487db02e209e40c28943149a299c5318a1314b63d3c062885914b245ac130418582e224a401185b70b621a3413c86d1084e0b240c286e9144e2b845678669065243fa374c3030fa20dfc1d888611116245a0c2c02312521b440b8842705921f6c13c83230766216442d916b22da1ba41bf830315aa3c2454f892303090b26494802314e60b245368a150deb0e6c2a395a08dd3289c5708261159d1b460b8892901aa1f6c13c80c51351008e36880d512521f6c0b88279018a008c06a87db053e2932011c27902e21f6c49480d50da203144d4801900460eec40487b1027e3c4417a8e9485931f6c0b8829f14dd03164f388fd018a0b242a8892313690b261bf83b110b645b447e8d6b0d9a24440b980bf0f120b243878f090e811b460c1829f0fb503563ed829f03060bc449487db043e05c40c8818f0dee03541dd81f70dd20ce40fc817d02c626a436886f5217e3f248a490ab0b8e1d8237ac72309e21bd23b0c5e908bd1b463bf83a5232d035637b876102f626a42dd85a90b6e16c406a89330da2277c19a90188ec316dc2d885bb0b52035447e89a90772248436889328def0b2419d8195031e0ba427c87610ded24a615087da924f058c8cb4923817e24423edc9330b7616a42db85b101aa1f6c1dc86d1124338e471e91968d571aac81547db82e224cc4d489e7132609e437d8861111616ec2d485b70b6203541d482a7131a47f44da86d1137624544e7848120551f2e36d8d6a8e231c440b882790f961f6c4d44917922a2aaa3edc38f2ab627b41d289330da23fcc1d88859104e26344c989a1041a096433183290fb524562a383b48f970e9c4f6471193521f2c499898d0e22264a3e5c38f053605c47f98279076221648b587ca9223064c0c7823e921f1c4c49393e286270c4c1888376921b179c47348f1857650b220ec8d3083900b6203802c91db17dc951472581261164392445d8a8e1b6c483886488af117422b84b70a7d23a61c482891f1e1e3246fd59728c516562ca8fdc83a70cec0e9476b8abe1daa46bc11314212356192927c883b178c20e45fd801e17f21dfc39d077d233e19d88de919b174cad148cb8002) (ReplayFast.packedGroup 6 0xad494086cd0b691d8658387610e7a1e243cc874521c21ec66378715181d1e263b0857111f61dee6378c7117f2151c1e54761960e1cf41a490c88e830d24842473d978e09f45f04735806a53cc1df4723865a4f42388c1a3056a1dea0d8d007066e063c0d892d48e1f084caa38df50d33198c06693da8d1b0e541bd93c904f6458206cc0d9277116661a2947e896f084c1d38685052e09d421f441584f25432205c3430bc10f1e1bf93ad22be566a1e2c21305263c8a1e1c29b21ad0f061a1947e86ab0a8c740425d86fa23e2002c40b000a15241e383c504ba0d543ba815d096e4d2212ec7e9081600142c588b9110e226c12e85990e46252a12ec40b04ba00121aac40b0d1a001420585490b0e22e43fd83c7078a05749a48355295a2ae445e887f07820f0c4aa8dcb18ea2a6c20a8a88818b158406287968c4f1be4440425d821e1a620ccc1990ee2189c12e805e8e070cdca3f426785560c9c13345238cfa148a37bc393262d0c5e19783168da315d49df465b842e08549cd459d816a02ec01341458ca623a2002c145000a102c32d89c90ae2151c2c388b9117a21fc44d83c1078624d463a89b109e6270c2ce84fb13c110561ee84148d730a1c91b469987820f1c2a184ae843b0e7441a4005828a2574002821d0cb7196c4f4468d8ade2a9a32dd44512b912de2b789bc843b27244f789350afa102c1e1821d13c226ac1d084b713b250f43d589bd132a036c06884e7204112de18d899d0cb6270c25b859c8cb7151c1e083c51eae026c2c588b9110e45b42298245136e3c5c4c7431b8a8e291a10ec9e108160cd418d856f043a0dfc2be959b075e0e3c3d5873d14a500160a289ef000a272440c89aa800b0ea4002459982562a4225bd3250b1505160a2895c8637151c1bf831a88a3151c3818864882b0f041e383c51e6a3cc49a44145882a102c25b8145000b00140c1435d8d9a4cd218dc3c7078a203c1ad835d2691051609b812d0ada24d44e189a30ac6196c0bc831b136e15142288587015216644c78145042a0a7c11e431b8ac6196c0bc839d078e0f0c2c588b70b32228c0a28b37088a1c3419e831b287e036c1b580988cb715b404d8451136e02d405d839d078e0f0c2c588b711460cf459b870d06360c7415d81cb004d16661e383c3116e228c59b870d067a5122228c3c1078a151422844d58e26242a25bc40b07860f1c2b684d5237e22ec2c54415800a274420a85750942132400283c10786150c25b85991e2a1414210865b1b71166625084c9000a141420a84b70a8615d41e185990cb7161c1e083c7078622dc45c88a3113613540a584ae8b33104c2168dbe896f150c2ba8777078e0f149a4445194f6114a20ac95d082a27a44f7854d000a0f1c1e189d10ada1144303899d116e22e4451889b09aa1674096813713c2233c4d144158816150c2b683c1078e39bc36687bd0959102e00289d081ef044407b4005882a1bdc20589ef000a153c0ae84b707820f1c1e287771096226435c44b7881616644e4857513dd102e25b8414800b00144d5840b13de12de2cf870d0f2a16644e486f713d205742aa8775096e15cc4de44b7878e0f0c25b44d3852a23ea205c00513561bdc26989e113861bc4205855513d1102e0ae87770b321c441e083c707860f144e489b1126a15d4040883710fa102a269c65b0e221c4c2ba83c70786134c454887f0f6224d232dc9c90b3324d420a84f10b321b4434c8a910f1221f444d865b0d191a66368841509e21c3c3c4887d110e1a64391c3c1078a029c2a984528e1f105427c91cb0e1e227c0bd865b130a16744c0470f8e461b4620a84f10e2229dc8e58a890e8205ec4b7468d82f625ca2ccc4f1138616643a085990cb6227c43f871102561e24544465b8a9e1cd22ccc59909f21c444c0896f0f1221f444d859d239626122cec3c1078e1a322ccc17b082b00144d54139840a0eec10140f78dba12ca003d48d0c6d001638889b10e2210544db870f09021a5c07b874d000e00142cc859d0786449474588ff23ca450c84c90bb05fe268c70b89ef072a1d843e7813909e21fb44e188e10da2196c89d470f81ee1d344ec86130b260f041e19125222a4b9c89b40f7882a26dc07b84f913c103de49a80f709021c441e189b1010244949808fc281ef24d44ec89e10fa2268c38889b107860f1419480810f8a1c3c4f789bd1392510407b83a70cc626540688ac5112e11da3e8c41b0e1e27ba3e2c081026e1e240ab87f711051c8e43f87888c8748a49c395868b970fdc9e5864288a30f041e38ea30dc6495a20ac72313de11444ae8415126912de2e588a488a3114425b944513d1190e3408024896f15ec25b86430e22142417e857b287a24d44ca828107260dfc3e283ab0652268a3e2c71110be21fc3d8c9b10f130f041e18c74896f12dc27f89e0896f1124321878908a215ec3a6855d0e220f041e184b7004a1eb41d291770f623a2c88447b189820f9c024c0492b0d12de1e083c30d020fdc88481630efe130425b853f25a605e2228c45113b11e263a686430e221422321c4f109f21c8c3218adf157e1e243688989288a2b8a321c4f109f2190c3d887c5082a25ec36891cb0fa1190e4118579287a483427884f90e220f041e1944510ae190c5428adb14be2894040837f07220ca4140840b0fb60eaa321c4f909e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44403b492b8b160d4407847098b421c22070cfc3205603847f7492982be4bf20d2c21305260692493c01d09364e6a491c1a118a102e605980b89243084c14b8238922f150c2a28c4292231b8c36c8bfe92172be457d83d9161923e65878b050e462bea474c581111a05fa471c4a304c1231e1db8343271122a600b800b0251229e0a5904a81f7007407d937c914b3fb47f184ab1fa922660c191cb00112236a228008904b1ecc468445585760c8205cc0b9004d0d661bd85450152195444c8e590a3211544468863104a0d6244cc37b1172230c40f886306b308bc1ac9582845f02a432a822e912f19ac94b48958dba04446b9487d8ade0344435c66b27b5213e6a98d511a451f9e1d194188f6336346c58d348ec3030c93c473d87161554328931b1e11147e33a866f109e4bc2229c73d0fc90f0e3fd9168860b147c9c9423384660dda0c8c7b118e500260048c70805718c43b84009801206443f3802b160e03241828bc7160e0a1c2298c6d09020f0a229c28710d623bc42c916b08a50c165e3837f050e0c1442f87c10eae15eca1b866318da194c351430587620c1420d876090f71534804400983220024015430587660cd4637419180561f9c182819090c315dc9df48558f02484a229cc731ea6314a182c3a9078a05f20c8c02b01921f9c1828b070752114c0be830503220dfc6398c6f18a615dc19a83c7277e55846074191860a058c14b886b18e6314c2bb863110aa211c06b8c0f03222fe2229c86b10c2114a435c39518e50c163ab8305160d114e1bf83b110b645b42298c6c860b15ec1824861851a31b2182c30518d9215642c916b2a161e823f3c02b01922f84583828107263d3c42f87e10fce314c0688851186a31bc27e83351a7e317a3f3c85f0fc2140c62987e71869213e471884e90a302040774009960e31148fe8bc6800b0014004484f800a213a3f2c00510a91ee600288c68f6b001442847b3800a1eca39ec0050f711a2600287b48bb30a84241900a88a73c246224305988a0a341bf85510ca245f42ec8663071e1eb2015c0c910c221ec5c1802b0a061f92015c02b01920c142298481160e0a7461a80811f8653ac0fe86b6860b114c064802b17061a243f28689160e0c1443e848105461acc35b85f70d2a18fc11d81a310d50c163448481160e167c182873c8e8f532497c473d97c2314c61a8bc70e7a034404080e8860b1c3415194bd0d6e0c8c30681f3060a24143ad8c6e8d13120458386890e8e21f65f08c5318e63abc5e34747854652ea344c4810b3e1d9415286b6805703245c1868900551c0e14c950c8d1354443f28c6d2a222c1c77b87031dee48cc2cf8689178e0e7ca51829504260cf401491770e8e18dc36383771eea3bcc34f8f6a8e072f1c14a91a1124a31bc6298c7310d64edc381486b98de53f45fc402b88a62c1c5c180c910d6225401587e589fa21f2015c02b0fc92256919859f140a18f444a847d262221f244ad2330cc62c1c3f2cbe118de31b461a8c53050a03443f2487d98de4ed462f486b960e21ac06d802b01ba2f849fc8c5290d72c1c281887d1bb61ffc3f0886a90fb2c1c052889690d72f846368c35050a21aa229cc45112a03245c1889908a61d5c14e8b07293a1fe4401916b123e31bc6398c5323264edc5fc87038e06303a229cc45160e52743fc91cf114a52743ff88890fc21fe48e780a70aaa48cc3318be118a6034421d80eb08ee114c03d808107da0f4443e8c349133311444a8b8311322c1ca4e87ff1112229c5e38f4118a5229e5b48bf9053a1554a51821306aa0c8c60782ab29da065c11d4899988a2c1c44c949d0ff2473c452cbe118e632ec6294899960e2f8444b826d18a5225e2368bc6912b2c1c5c18c6d29ea3112442c2a32979220e13a9562909b09f4106884c90fb120c500487b90c205f2435c08101e11f9604086130fc92186064817b1845215e328855128122214444916b12362e449f247c78cd603443e346b18c661ac2415c0bf260d204614b881090470e5c29347d98ce61e6c2f88472816321cc3ec80b08fef02fc12047ed81363d5a3edc281072608347728e128fa332ec44a93c880af0e2402b4599852a16623e7c43908f11f161ee850a8f7b0d0c667445d866611721f1d1b507c51e261c28b588ef70a8c51440c98192060a3b0c391181d0f0615a8e2c859302fc3b940c998d60324164877b18e231cc1e08279052a1d821e0c5472a9631bc2c588b922da21941e08bf88ef70b24064817f160e31c45f08c6d18e60a143bd829f0ec331b42a38761178e15ac1c486532456198c8b7477b8a8e552c637858b117245b41228865178e2fe42fcc1a3068608ec17cc5a702e60902164c0c918e60a94629856f297a552c1a1877a819331ac17c817f059217e46388213052a15c463680c9116e22e48b5916d0f120d341c2879f17f251fc1a283370f611e267848f23188917e6638854717c207bc63642c985f205fc15182c9102231c41cf8571188a17e445b916b0f12303c9d6883518dd1e261518e810e061dea164cc710a8e2f841648c5285f331ac2b882f918e21d865e3959f18d90be6152817f0ec20be419194ea85f31e245838e81028631c42a38be10e7a303c83e82f92ae51d860bf87612a221e262b88c6f18e22f1c3bd854707120d0c2c3945b01b222e46078c5f22da) (ReplayFast.packedGroup 6 0x4cf400194a306860a54a868213073e160441989970f9a38144c286970486215c1d4821f099205fca2288830cbe05d406686630f6e229c2008633127a06143c08377244a1dcc0da809b115a0144279856b198a161445b88bd239e1f84076828f10621a4492483d908f63a941f985f12181229e2c0848507f6435c89290bb051e4974752488383b252ca3e6c7cd267a000c14a82130b0202f6791817e816f0a5410980bd116a0e7c918865f016e180c0ec9535137e017a3e6c58109124cf4001829513721f341cf82130f6e09dc563837684ef528c1a182952a1a0e7c9128277110508f61a1829504264894a99823c8f9b0a544dc950d04260e7ca518343132e48c432f860303ca076433d89bf0d161dfc2be80e3115a54ca34fc67d05e91a7634f913a8bf319ac6c844a5914e42121f0c57d12b5038e3d589530f59000e00180db267a16040bf829f1e4602fc3fb8365077a07c407141bb810e0f8421b40e79afa33cc33c8d90800716040bf899d267a17e499e858102fe000ca1488570376511407341bb81b6160499e84a5133a543400183a9043e121434b86b52a8607f40f494d52056435c87c90bb03764262252d33d133a54342c0817f00061234252817320be036c2c0848d227e435caa1902b29aa4264343814d0d3a43e40fe91368e6f1cdc39f898c8bc7435c89f90991fde44dc85d90a7270a178c12487cc92e326245f3400381b6000a46dc56f27b51926314805e83a742ec892909911b6450a0bbd04f0296421a001c99d267a54340bb85f7133a4cf42c081d30d52000c34a8217047607d4aa14003874219f4314800283a7112c4dc80dd0d1e0e843248217077a27047b281d282ef267499e950d02ed0bd61d0800282ef16040bb817e83a726e406e84890afa0e843d5867b2a66254a0bbc99d1372215c99e858103a61924a22817700f6198c2c588b722d625c404d8351134615c43d0839b05e925c62c588b922da51a44d641778efe15f4a5e867d03e21adc120848502ee021449380b88c9303741d083bd0c9207c44df41d3a67a267442b944503a627142c09543090a039e2c584f3117245b44b880e6938b0d0c76c41d3a67a16044ce89c10efe15f41d087ab0cfa074c0d382411387137c45649c193720374244877f0afa0e8433d83bd0c9222b41a1954927b126fe10b823a937b488ca49464981ba281413b458383a219242c18376837f0a5432f81d1037d220e1cf829504260b048d3888302e90f6662c8bf518ba316c1ec8c0a9377084c0e388b5017254d40ad4947852a084c4a340b78cbe071c05b40ff80da03fa4dcc8f5011526de36e8c66931b0c1c4c646058efe18124dac57d28d926ce2d291a885eb2f744b78bd5276e2faa0ddc24705ea4c4c0dd43518b160d4407549b18346169c8c349ad92e226a24b2c9650d1d25c64b789712862316c4d5c1a1190d26a65f48bd328622f9a24cc8a925fd0af624c82bc92db47944b648f1817205cc09d88f092db25b44d2c5fb040d0af639b82bc92db081c4b681fe928f1dcc4a3823a934731740688bea927724ec815485790ae4d024d0c06f00ca081a4cfc98f17c9266e0b291ee9327068c96a91869323030c97c4857a88a13ec42b497f81a2314242bc581267a215c151897f077a0d947918485130525fe1a4933c81cf25fc5ef40e39fbe038c7c980e71fa1038e7ef80e501c63e2a42bd33d0b0226442cc899d10ae02fc27d848b0949215e99e89910b32206406e899d09ea1604662848901b6435c81589930d0e038c42b4991a67a54444c89227017e160406d899d09ea22a44cd499d853e4cf24c8d33d2a224cf440c85810912037406d913f132240aa252d0d72a7a24ec252902a933713ec97f848b0cf5265e29b954906ed2646343894501a226424cac027017202624a2cbeb17d22f4c5f2894517b5264e4c78285250a43544c8c66918b9263e62b81a1190125fe5f4892f17a5215e5f58be912fe215c5ee498da7b2017a4c5cc6903de318a4c4c0d118b123ae155810d11d524f62d185a1054222d449e43f187e248ba4c3cc1f01a22f5a4c2c57d2879260e15094ba93030e541c88c1892ff31245ed81ef189d25f61c88393199525ee36c8d6a92f3457c7a749778ade10ec23a4975866633c24b9c28119a125c65fa8c0303422f4a4b7cc59190a06845f3496d8bae18da4a3c04724f524a6599894716c502de49480b7004d25ae5958af1021a2cba4b4c56f1605259e5028965842e08f2400c77f042620024b1cb6b16c624bc59848bf866a22fa4a9c7330efe254c16093d903a5257e11e82410096057a4a9c5a10b4a168c16092408b9b44d48999059221612ac2e686bb03c5254631e95588b6f254c2db89511a4924464888c6492bb28143d6495b8f561eb4a118c8892a716dc4a94959827a04ec0134957865a30124aac1a3054208ea4a9c335065e34024a8c33319f5253e0a59094929b25346828d570dc635324a6cd4f1a0e1b64681494b8e2a2c324a4cb051d462be24a3cb6b0dc62cc203bcb67166a04445b78b6700ee2cd24a2c5710f1116de19685b68e5f0dac39749299252009a4a1c5470a862d924a0c81101b524f634a86ae8473084c14982389277435c0718fee9273122c23449378c12162a49ac6d909610b7600082dc9267034481545219f721484551910492630e541cd8cc6925f)) (q (ReplayFast.packedGroup 6 0xa2c4798cc886b3160401f821b0562529c355857d287a09ec40c8545179a162c45c916d241a229c5e68895138a2f3c4b287870d9a1b641a18bc521e2158c0908caf23a109ee5e5858b015222e413d87fb18fe511442b42b1807e09de2c588b90ff645b44f9944519dd08b640c81828437086c13b803f0d5608b45e88b1119020a2c1ac9511185908b601f85450d5615c42c488b91186221c431822d07b20f3c34580a90caa0a2ca0482b1183d1a2e2b885891186218c5de899d1ad20a3438691570aca2eea1e7cc27079e2f2a1ecd5110d5508b62a285710b12230c4318b0b15ea544457e83952b05086e2c58277007e151445c888707b24cf410d8bd1190202a432a89c884370f6445e87c10fc222e4443881f0a8a1aac345821b015219541459409045a1a9c07881970c1a01ec47a833d038a081210dc68b0d5600fc13b88b7239e15144b1833d05322f0c10d8667131d1a2e355803f04ee22e49a081630ae245b445b916b0a8a24f463e877d0ad2516c609833d05320f5c09e821b23da139210dc1c51bea09cc10d93310e7e1a2a1ecc8bd0f8222e4443883b116e45ac13b803f0a8a1aac5858af516222c341ec8b030caa15148cc93e52af6199ca2e870d069a0d5c35082230aca1d4c3a782d315f10c2e65a8651196509de18582770d550c2e2c585810616060a4cec99d17790c2e9a086ab11761fcc45c916d116e45aca22830a9393502462e49c193821aaa185c03f0a8a254c6778571061626b44b1945b1192320a185c571053a0e7c4e38337056a0f5c0e28565023a04ec09e870d004e0c2c10c9514938f15c42a289c51192320c6008333067a071414e83d7025a055ca49807b27fe30f24e2cbcd179e21945dc49c3874649a24e0c29d2a1926fe57380ab15e926b65dd88c9182d268e1ca8c84933b16f45dc499780020f82101c10727dd013e027820291eb23d462e4995a75631924c7c0cd11b5015e335827f00ad26369ce886492b747146ff46ab92b61aac5ed460b8c1609124b4c5711896516c06c94311812310c5f9812111011aae4ad86ab0b02122406d8c4112662c02355c95b267a25a401f80db18822c045e08c4f01a209f42be922b0d56403a4b4c95b1882068458049679ca22df213dc54504f52096412861692cb2f2ca7a8b7092b71fa401f895b176e162c45c916d2521258e5e6945b177524fe054893e92b700fc3f4933d0b1622dc45c91cf22da256c2be922b0cc6252c46d80d119dd256e01f87e90b1622e48b688b722d6252c9e48953990e503c5e8494b92a625a44a54953978650bc62d494b963223245af49498ade15c462e49438cf2315a49ecc7f281e2f2a485ce2d171523e66438c032a4e320247acc0b28b63162477cbf518b6219462c48eb871623aa320c641088d23ae1c28b74914f0cb45dd48958ca219545e7485797963aa45c2483383de263a418c27d050a3302320c64106ed201e5ee866717d51fa68e4856926811f364d18b108e73057c4ca4709866a2252117c28b045d1a0e15095188c3b0e0c47545f18ade567a2c1c39d24d10c4618890fc8ad700fc4744417882e1872213c213084d15961d186828a830d241a187048a330cb42b2416b98962df40b58c4e88bf0e4c5f343b787260e545f542d987262f9213dc8c9281e196428c91b2847b0e4c13d88ee840f02a413e94b6836754a42c5404b96ba2c943348b60808f06cc02580470a810146100934d040d00fe2c0933d007e0a5402882130179014699e803f052a543401f823d267a16044198295073e0ef410983b71d920b648da8050876f117c01f823d130a000c2c0817f288a0eda22fc03f04ef544499e423da67a00fc14a950d267a16049a7933d007e08f42c088332a220e7c10980030f6e09dc4008807076d08f699e803f0b0220cc9a7865f2462180c14a839f077a084c4cb81d9047226fc345877f0afa1eac40088ad04790f861098582876f2c3c4858b1080ef23d4ab8403fa67a01dc01f87e909260a8c001858107c2117ca8683b688bf0a8c3bf857d24561a7c0bf81a7115a09021f0c4f5007d0ede587854707b22c420dacb0d15f250c4587403f836a4cf403b82a30006160401f88fb07c205fca2283b687c34cf403b82a30b0205fc3bd83651e46000c6f68943071e06d45888ebd0cc61acc27d8484807f16040bf8003288a250c0da95010b0e22e48b6803e87b32c34a2d8afa876f250ca808587116e45ac57b8b112ae64f244a58b38807f2524587403d83463b6401e820100d2004c0598992807b00fc2d3803c836b4cf403b857d24561a7c1d087ab05461dfc2c081a70482270c0bf40e38e121dc203bc0db0b0205fc2c0933d269e0f641db829f2a1a000c07185f1025613cc03b40e382c61dfc2be83a10f561eb439c80e3093606d203bd50100ee23e44b143d989f60ede001933d053e160424590d720560edc1d083d8876f000c1db858110664cf49a7848b20560a7c86b950d02fe489c1f083d995ee0374126913e876f4cf414f8003076e0ef41d085f0876f160441983d9267a0a7c00183b702fe117c24985630ad617c61478545160115ae2be87ab0f5a18149c0896688bf160428643d9a67a000c40c828f16aa1bc480d428f96162bdc0f78b1084eb47fc11d41b5915a2592076c5f308bd01460c282751241000e3e680030b020144408817e80a3) (ReplayFast.packedGroup 6 0x462c0821b001215142b68585116e05fc8e780db03a205844a580d1087638ec81593db002238dc9a484850cee141c2188425091e0484816901d25963fd20e8c5450ada161445e87e1117245b447789a9040e2712009c7e900f611b410a81d1042a086c03d9341049615142b5856d0b0a22dc8e785810912004c62d8c7f10fa2fa2009c5450ad615b42c288b922da22dc42091cf04ee0f5c5ac865110fa0d341a7878717ce21e4366801317a90f5e06d8687205509de2a2856b0ada161445b884118ae31645ac834d069e21e4a8e8c0a842b01ec9a08163043609dc40082a9052a092c2a2856b0ada161445c916d116e473c3bf8581091223bc10a83d70286305c09b909887af06fc34c9546842b15142b5856d0b0a22e48b688b71082473c10a952716b22ffc1a688790e1e2fb213bc24b0ad615142b68585117245b445b91cf11de26a443e821518fd092e2c08885064612dc236934f05461a5c2a2856b0ada161445c916d116e21048e780db04ee23bc21d8c0117d203448078e3b1c6e4f6c4bb824b2692133426585270266305a13bc0db0a8a15b42c288bb0fe622e48b688b7239e16043ba88ef135210ec0688e3720564f6c4bb80112692142c21884250cee1334247902d203a4b2c0aa421597fa50c463e41b5856a0ce441741b18f264d04379850680e709dc03981b515fa01ec10d8545160e06c457b81d18686528a0d8c56d0b0e22ec3df87f3116e210457d839708da2c3443a851910f2041c36682a903460bb2039cafd036a01ec19b81d1110a4d0400986cd288a15142b68587117245b458593d5161d004e1d2877f056a058c1bb821527b20cdca4181b1002600d40399210836b086c9a08b0715fa01ec23685450ada161c45c916d288a06d21adc5ff07c50d4e10c89c2867f0edc06b42b397a208f45f5403d8d9a00f2147c36b05d508be15987b483a3086c583407ba67a01ec9a0821b111a07442a2856d0b0a22e48b6944512a5074610d9341111a15b42a28587117222f48b687c103a22c44117828f068a166437985451902321c5f5829f0ca20a143c386a70d9a183401e428f8a8a15b42c388b922da0d2447c86f11cde528c3668beb13160654601422f911a16041aa8143269e0d541a48c03183204dc192908483a3086c9a0888d190a54743a28143183204dc41b407ba682511403d41bd85764e5415841ab981a06560889588825f04dc57d411b8e3e4fd203dc07b051e086c44685450ae2161c45b916b1c4222e48b691cf02c616044d6839d023624f40f7835b112a04bc19f8161037a0ad496f819527de537c17482dd0432004c0e88319035605220dec5450b0e22e440f81bd179e3004054828b0702514411780cd0532082c6fa41bd91921e245dc4161976e23245f4412fa2761234218850708661064212914509423f1c8949119121a4b3c097411b8a8a086c44685710b0e22dc8b58e2100f626b41ce88350a8a086c44685710b0e22dc8b58e21051e01ec4d688bb0fe622e48b6811b053a271c19b82b5023a0ac40e285650e1a1e6c331827325361d249438f571959046e2a2816080f70a3c10d888d0a8a15c42c388b722d6388408d81bd06a6166403d8c13182e1e245f6407b867e15142b88587117a1f84109839f02c6086c2c08773158e026c0b981bf06ee033415d80eb272a01ec47a43538236086c44685450ae2161c45b916b1c420d4c60981ef17a90d4e10d888d051e046c0de85450ae2161c45c916d02c60e7419f883317ca2fa44a28651056a1e1c9ec93d70d9a05242fe803514120efa0dec5450ae2161c45b916b1c4222e48b681bd06a60f5c6098c1711e630521ebc2952a190d4e45c916d116e45ac5f28be911e62f9a0dec1ef290e31f208dc28f043622342a285710b0e22dc8b58e2102360d54a8885710b0e22dc8b58bd52792302a08dc2a3111a15142b88587116e45ac71083d7073e084c1f08c17028630541a98451118230345f686631eae390c08d81bc87c3084c1cf82a3116e45ac46d88c10cc605d43b98ac7047602cc1f048db84260e7c15188b7239e1dcc563823b016606fc1f080cd02ea198c46d8c5887af151444681618ae2161c45b916b10ae22e48b683d712de0e6c3898be913522f740468161066e0ad4366928117bd0a3e2a285710b0e22e48b68cef043622342a285710b0e22dc8b58e2115f6086c4b185710a8a2c3c585828f0f1225962698af892c722342a285710b0e22dc8b58e2115f615142b8858706aa22e48b688b722d62c340da948709a62bda479c8f31e1123d6244864a91e70d349f148a7a92222da41bc71721410d6e3bb843b0cce46649f2847309960d6c41b48879aa21c4c69248579c422f54a438c148ea71c5c60c473f826e36cc3898c188dfb2e1c355c7132ae50f5e75e83d727c6314c33c8be087af2f9c33c8c588437160410d818282d705ac60e421b807e0f5c10d8c4917822c042c588b90ff645b4a2b824516fa5114626418d978206341c3816d1886041c37e888087af1aac1cf883507ad1a2e5be88af17e50f5e35589850436313c9a083d7288a40121ebc21b13820f5a1ecc6cd12d10f5e625945b18110f3e4b38bf285e70bcc3eb4359865a0e04155811126e50ac619e83d68437160410d818284f72f2c32c8c7e84370ac4355821b074e15f401f8581287a09eca53889506b2))) (q (q (ReplayFast.packedGroup 6 0xd46008934102562f9c1a8856b1e2e489c2b68619020e161c45c889b17d20cec5ef416182c61dfc0b089b48c33151c2a18ce686a32fa45f2860b176d08d611a8466844f2144113835085831b2416044a5a99a07fa23dc0a7014a324a0dfc0d1037d11e636c8b988883186425243ff9f423ebc0a68f96837f19ac2b7922f116e22f441391cf0f8221ac23d8cc904ae1a9423c80630c22184c0df844107fe21cc1cb88e1112e1982345c66b04fe3322263c535098d19de1a182ea89af04dc38b84d6898f157c3e284c68c7f034423c4583872e19ca0b0c1610c7e160a339c27d041a15bc0689297274e20b4289888b076919c6443884e8cdb1c5c5a0460981a218241da46578b3a507232ac32d29510f961cd85471d7a19bcab987190d9a1b7c9f7810707c918f606894508bfb1c4c38f8b3c8bf31b64ac4422f8a76535a0c5c67128ad03d61cd8777041a0e1c2a4815d1c063af4ab98083116e22e4461866f0e3e195c42487fb031608bc07a816c8b9f17e46c045bd8e2637e22ddc3b5111e186a168c2ab072e0b422d3c66d0ce61ee22ccc8cd0d5d08ae1c28775045515a603a81408a47002c091448d89a205520c6c5750919056e31e815a818b148c0c680c4802704340aa801301911516458879e8227044c36e93e911ad004e00987ee8a5b183410040478ad2505402340c58a460312293c62b034e08221ecc2a90e750f3e1938f0e879315d4389918123824ee219dc48f12690c0e1ca86d727c5093e15180770426458c3b08ac7049d0b7e0d1918713260b7c2d342f9831e385a130c4832a2d096e96284a8849710ec0688573274d08fe10982a30efa51148e4843f0f2253ac29589472a66093c46340ab8aa619540558ea92746502210ec5a91439078e9c1823e837f183c30983f28363058c4004157864a032629388ae802714448ba4011802206fc10d8581036100462c08183037e02342c0821b0192004c0088143268230240ab8c4d074215b423688351782567c6244157a00a16142b6957511760d0c62581e30fe60cb409084a502ad078e2c28c09189a312c6218717065a46044559270837f06fca2281e2837f4cf410d81e3111a004c00881430b0a2fcc0df8c09064a1d020f1c21b002231142b683ce83ab173c0f1418d8b420632009d33d2682511404680132682058c8038133066e00441258c4d18924014aba88b922da09145e0829f03460be20e8c3370e5a3a04950825b0c7e0582009d341288a004a0b5d41129ba0502009c21b0022023400981d118922fcc0b58c1c83a300242b681bf189a3124acf846d1781004e04680110436004c62290050ada31340df872d1b8e2fcc5ed8c1d070a0cbc0e84013811a00440098a3d037f14b45f941b5836a2e540888ba6836b04340878d10831b1a040ea408d80220234627411b8ae20e6438f811b0a2237e2046c08d002229a460e416b865e0f24580408d8022086c0468c45002215c40b58511023630220b5d575114e3022046c16b011a06340088c49037e245c0da858a837f15c40089575116e45ac1308bdb036a310c0df9511189506fe45b88a322d61c4c8c081bd825a0ac20dac011116e45ac3788c4b0e264664620418d8a8a05ac0468011002631240c6854916f906365be9575116e22e48b587fb04c21a2c5ed84d3031905ae8028011011a05ac0da95751892313445c916d037a30741ca830320121a6c75e41bd802255d445b916b04c22f6c62688b922da09145e082131c4230241d181630ae2086c56381bf037a0dda0dac21b111a05ae5d4808d0022004c5be95751892313445b88b922d61fec8b68e2104c21a2c4598c0917b62f0426983c102d502360088c4f043a02349a081b5289a245a0dad341043a023410d8011111a245c19d8c1d07b206d46258df10b0b04dc60443d998960cc45f9433b8f2604cc5f988d518110876008808d0a8e313208dce21026e046a046d341288a0044627808d2682004410d821d07b20e541d4801104363114aba8d691d7a313445c870d0e3e198c181916d181209e4380833b0d9a16ec6f28d1487b3004410d83d88a8b086c44643d9911a55d45f988c310c616f210ec21d1ad21c4c625421d9ade56046b6408d811a0044627408da6820874008821b011a2234aba88b7117245ac8b68e2107b10f9624795751172226c25788bb0fe622dc451916b2ae64f24386871d26d61f94096887707ca239c0a943d9843630746268c0916d20d545ed8bc12ae6559c38686cd006a0efca798880811b4d04008821b111a55d445b88b922d645b460e8c4d18964f8c389834d07b2023210ec011043622342a29575116e45ac7108c09043a30722a2c01117e6004410d888d0a5b31342288c4a845f1ddc1cd957310a61c6438e822e87830cec1e04527821a20720cdc19b02f1133609b8c0483331cb4950852d067619f434081990a09123609b871f23010f86371883887af04dc60b427786725252008ca690021092e10d8008842b0ce49f741d18726203a0b0ca050d1e180c1df407b826e1c5c4114073866e4d1a008c0730b02060c2c094a70021004e10d88e88023004c0088545043600242b68585117245b42c08489127a225489d401180f60e8441a8013043600242a2856d0b0a01ec34b88bb0f7e22e48b680110d0a371c14e94eb0e1a0c8c1a18545138a503c64193fb0eb5) (ReplayFast.packedGroup 6 0x429a353c2b3100d1a6661e860b18710ffe1ff8c0c8d1f305ca778c5a8c0f1f54303467398024ee45ff466197fa2fd42f88c00896b1b8c751925509690d461a88bea8c7b32041228c868c5f11445e645f9872a3172025c04b0cf2199c594459b8e261d4a283d3ab29de316200cc3890031141658894551715138e4839566845f14f411744a78722305a22cccad0ac9110615a8e24883324fc8088bc087ff265463443f198b2320c5e685f118f90f9603693c6870f43ac26890f686a7059c1a9416f870e53440b743c19902304ca2d8c7c874b3edc2688fca86c316040c182c3081602f2179c4590d590746328940883331da4177418ba296449c268909a82c311041ff40f583b60ba206cd09928f243e205ed33d00a600ac06c80bd0266160407a82b5002223dc1a284c902c2189c40a873507821c34aba83f12ae6242c45c41618b0203d415a839d002223dc1a284c9062655d41f888b7117238b48b5816103162e2ca3d8b8483170ad41a293d7073a058c91393d902921cd20b0d575117245b42188161190209145e84161aaea22e48b688b722d651ec4ea8bcb07ca559a07ac77f0332074205ec011267a014c01580d911ee0d1426485810286062c2538161017a0bcc1d2836116ee2eec07a8c1886c3151caba888b11721dd41cb811b026e2f445c58e93041a0e2471682a906c10e961a2878f06c620d205ec2a30ef60d9405e42f38a8e55d445c916d0992050c2c082f317763064ab395730d9a1c341d242f38a8e55d445b88a311721dd42b68397023604dc6348bd123023a4c842820d07120bca0b0c4a70a8e55d445c916d02c210640f7824517a23c5c5c5829f0785129e60b811b190d10660b083132aea0fc40f788b918d2226c8b69599048a2e2c5e89227017e041c8c186cd053e264a0c5c61901b20e8451484c902860d142c0818b0df205fc090844105de07b41ff418b8022036447b83a11452062c14f801111ee0c4caba88b922da13240a1874d0892160413f81370a0a106484c443198c609145e244198802106421884250866423c84d908b1f421714ad3803109c509fe60982451775062e1899575116e228c2b68c1718ce04dc8c0870d04ca11b4331818a81b300442c084a704fe166c19b82b50022036409584a70992160430c85f9078255d428388b91c5a1bf45c545f9856a0e740b1822f0ed6142a2cdc011094e160413f84c90286004406c812b0c3217e431785472aea22dc8b5885718322f442cd8b108c5f305c6418bcf0b362c3a2fccc15023632120b0cc130236320206cc4a701b2151caba85f9056a22e419b8e2d0f2645b43178161056a151c7ab928101361b34ab38bcb15ea0a1431e8bc28bf313240a185f90c5f004478b93408bf3151caba88b922da17e463e8245179917e62a39575117245b42fc8bcb17762bd409b832d050a15222fcc24518262c2c2cdc137065a09f42a440d9894e00442c080d904ff3c5c0bf40d98f2631fc06c8793179e09fc7ab809b161e18f462d4549a0fa0eec8424507990e1aac64144a78992160428343a58ee218bc282402b805623a21a8cc8117a2015c62e42b3856619e43358c8085670acc62e418b8a922f3a0b0c351170903665878bcf03162e22015d33d00a603641d284a70bf2086c47b81610ae2161c45c916d2ae61c3401f8819068a166cab386cd005517e640c803f17a22c4413e821b11ee058462e88190c12020427d8c3e894f00fc10d88f710322c3c6438bcf18b60e6c33c8672874b086c47b881902c20fc401f83a503de250c25343a59902182c5e8416189ea0c4a06cd33d00a60584029821b025618641da80d9161a32140d08c5881b300fc2cd83890a8e25242c388b7117a45ac3f080d9074a13cc2fc8b03186209f4a2a808116fe1fb449545f9a7922c443e68c3f04fa21422cdcaf5178606845e84549961e316c0dfc583182d05869a09445007e05840df8bcb179e1bd45e843f198fe07bc64341bf8b02037406d81bf09e6122c815913f0f9a19e4159c66918ad058610d8567007e05841598bcd17760cb41a190f915ea2f2c2c588bd0fc222dc8e782850b022f0c245856f0cd652dc31f809b08724a92159c57d0efe51140b1821b037e124c7ab81212406553c22186ff05e906fe0df82b30c16315a159c3890ade015c63e80d918c506fe63f8c83161e316c633827f037d08f611e82b327922f0a1e0c5470a922e221dacc5b13562c3a1d2cb05124631a21a8cb71048a2e22189c5470a86319a0e8c8cf05fa1f4c0e88533062508ce1d2868f0f51014e5e98351267a00440298a3d17d623dc5f4823317c2046c16ec13317a908ce2b88547068a13d401f8bdf176e48bc45c916d0b6a1b34119839d056a1cc490882e903ba1dc2119c34517aa0e646fc870d0055014e2cd8beb002223dc5f4854700a62dcc11983b517b908ce2b883f117be22e41e084f517c2046c5ea40538ae223dc5f48be5068a058cacf8bb70ad63c5c91380bf02362f7c083811717aa56241ce82b50d9a4f5c17493d9000208cc16e814912be014c998459b802223dc40c8be517d22f842a39575117245b4122846d176d0666906819886a34cf41a8858117ce00440bf812b17d2166c5db856b1e2e489c5ef81070bf1166e2a383890c322fac2b8945b0b0e03645ea88b917be0ad419b916d0242166a30cc34329a5)) (q (ReplayFast.packedGroup 6 0x14c0d38be7125e2f7c015858b1186218c19f8bd700ae13d4446405791aa0b72008d3410056015c0a481a1073602f4008854717ea069c62c819502323af20d3c5470ae20f2a008c011007e04ac1da41958056015c0a48195034215c42c388c310c622dc8b5803f047a307a0cac39b034215ac0ca85470b7a15ac2c0811b1816060c1aa8c58832b06843f48c5a8293015c01f80bd18061fa46438547125e31a40a48bd104fa06544468c5d0c1213cc61f4195807e24bc634854708a232142808c3f0c1231720a4c03f125e31a42a3808d005616042b5882b0306114462e87cd187e32142dd81198cc61c3a02bc03f16220e6ca228b0f0a8e19e475e402b807e07044cf80570ad600ac2b8811902922edcacf8be8829300fc0f785470769046600881950abe4722015c0570ad600fc5e8811900560d446434119807e2524282402b807e2fac02b856b038220c45e8802b008e036c3e680dd0d4e514480182291991015e0ca8011007e15b402b88e300a6237c46a8b730b162f544618863067e2f5c1ce81cb17d2567c2288bb717ce02fc9138119053e3c8c120895f06d6085c0d38148839700fc2c588b722d61bc45f382b31181015e01f805706c2300a02bc03f17d6065400881c111be2e2c2c588b9118620ec8b68863067e30b402b8c870c7a0e142288bd1190a02fc913810702320a7c791824112be0dac1b28217032e069c0a4952b183105260e581492abd015e2c588bd0fc222dc8e7803f11be2e2c0b18285099216043be857f00ae31720cac0110382065410d805317be04ac4978be8832b06540158011007e31a4601892f0256321a0cac361032a1fa418981ef00a62fa43038bde843707bc0d0854318a106562b6803f18d2300c303871f190e2e2c4048194838300fca808b0b15ee2c442518eb2837f0334213416d8e022c12085c4df161d0426143828d179503f64c38afc80af15842c094b70cd6015c04d856f07ba10e449c40ef81fa04a204ec4cd113100fe99e83610fd20274077858b1172004401f8c0105920a548d08b7481df4d04a22809d06c2086c3308bb8813b1fa4077846d01de15ac01f801104260a54084854708a255d445c8f230139042601f80ef002215ac46f82c9171103be01f9511043603bc18d83f081df042c00480ef0212320c5e783330b160a2c45c88bd117620ec3e087bf241a305c1ac8c67037e1c342d78663291205b20dfc75b0c2605b62798c3c821703bc161856d0216567c317410b81de042426482c3007e18bc641828b06661c0c0a18c17026e1522084cb0d06362c3a077c21b0c0a31fa04ecc8323422e1a01fc7e9007d015e142866b296e15bc04d84390a4a14fa01fc0bd043600fc02b8c0117fa182c2368bb880af00fc02980bd0022086c6008af917fe2ff4142860b0b162ee445e88bb0ad61f043f9856d0cca015c04e9227020e21d4067d51d17d902762c588b90ff626642a38b7511d616e4ac2816d1bb6193432286cf0216042404e845280af01f40678936807f015c2368057007e00242b68011043616040778547035e06fc22e84512aea02fc30288b7239e31945f3897118b2555433587ce837f00fc396800881df00fc00488df00222c3c2c588bb0fe62e245f48c83244e0ccc0838875182e0cf42854057843606fc40c80090ada03bc2a381af00ae55d445c916d0382097c2188bb7050a2edc5e186090a022efa0e0c21b18c6160406d8687296a40aa02bcb0b15ea2bdc02b8b0281df06fc40c80090e9a17c45878bcf17d20a2c2c588bd0f821f8445b91cf104e316c39b866b0c361a2c2c180ef04ae1a94327807d038117c610d8c7e837f086c0df860506362f342f88c588c0b31f4a18891d1116245462b41bf843631fc5878c8317d20ccc5e78c5b0a1619ac19e81be8a17036c39b901888bb237c2288b8684370e8441a87e904364d0401f88850546160400887f703e61bf435b430586c22be210dc21b130a0a74342858100221bf4359421b86c2036c10d805300220c1490694290cc62be45fa8bb90b062fb2182caf917ea0344285421ba6820e84398920d285215f433187ab0e1a1cec10d8775070a11745f38c59182a0c145e6421ba6821cc41d0857d0f561c3439d8c830436137e39b8be884374d0410d856728521a7c2d283a10afa1eac906836101b6058c199901909be0eec3028629045e1adc9bd872502f11cee587845d16191cc606d888d00221cb4398873b0a17142c23f902a8e772fa422889708e630044398873b131240aa39dc45120561cde0688c5a8e6311fc285c5810a151cb6587845116191c7e4ad94f88e3b0cbc3bc4719937a55d2304c0810c1119b63368b6c8cf319e4581470f854a4fda182c2ab072e0c12380c97f17bd1bfe03381408dfb11fc285430581a2083413e8305105116b614b91ae81c70fdc9e585ad01c51bd637a8d590e2e349a0abc13702ad147628e84728ce330ac1988c8285670acc3538be48c7f24c466b83971a4d0da61b482e6896b153425a456f8ade18fa1c1c7990ce1044e1c1811289b315cc26c41e3a70e078a19dc54d06751bd6264888687c3153ca5242c18a9a0f8211fc12b047d02f616180bc80570b0c015410382060b02379c26b13751b7e18487368daf15344bd46ab82ca249a07dc16501f507562bb87d8806f00dc0ea462f977218bc5e745958b2a) (q (ReplayFast.packedGroup 6 0x2ec20e5c003175507060018c54837b000c63c41b3800631ea0d5c0031a19069e7e190f903ee435a0d0c38b070a2baa0cac07500ce10da0c9c057086d008e149802322c5023e2c7853e80af13f49c14023884e023c0ca8163004622d402b4023832a064c0118341084e49e4036806502e605820c9c3a30426058c42a9547116a064a011c42726ce07141d182770526543401180092a8e198c0d081a703560de419786d1189e321caa08c80835730b4aa386630ce2309c6148c1d2a4e466c46041a797de300c1ca8bfd18021b9c5f941a195fa2be458683311621008e0ca821302c60694213808f0526551c0e28959257223c403291a50476008c0f981608047019403889a1067a1b7c0c184f109ee164c0f1802303a506563b0842682f31e043c1805e82a70e9c9c8414980062fea015c02b18d1051e0a38bf70db230020a3c6db136d04f602a8bba82774f9449688630759047e2a684e282372444641411980062f8c6238c7b0fa23152071c003028d033e2a6957c817b000c5e48c4726fe3152051c3f70bf6038a046cddd24aa0cea041c0030145014e65b86530ca232aa023c3271ae100fe2fe866c802319a48184003a68216040c18011007e0234023881106c2000c5dc87e918020e242a3839f180615c406781190106161c45e87e100a622342798bf1032a03349d080bd106a2ffa05ec00306c200fc60185710b0e22dc8b5808d0ace0044a2d8bed023605e408f80bc823702ec05ec9590561014e008803f011a011c408836100062ee43f48c01180615c42a38587117245b42da86cd117a1f8445b88a30712020c14e80cf02321604264811b17da3a045ff871317ea014c5f8819509b2033409680bc819f0464008803f011a011c408800306c2033c6018bf7177215c41ca854306f61ae2067c011007e0234023881100060d845f78c0317ee2ee41cf87e90ae248bc60088b9071245b441a8672808f1604a3e813b00060d84023857117fa2fbcacf8bb90ad6046c067413b80060d84600803f011a159c8e4411980060c12023c00306c200fc601402b98c63d4c628400380224cf41cf8003106a004401f808d000604f4446813b0232011c1c28149034e151c4088c15179a2c344ee8c590732245475e88b9117a37e48b687e110fe1c6c279878b0f1a30ec370802b032a11c4207413d8232052402381a7267a0044001839f11aa20d460a413b8292011c0d3892f267a0044001839f106a319208cd33d0266000a029c76b260e45542634047a67a004400187e9007e02341cf81490ae2159c023883519060ccc2c588b7117645ac3f993ab182e0ac4096813d0276195c0aa40478fd2052444688d5182e4cf4446801100060a743f481490ae23a04641858b116e45ac46082b10cc60f9490a944a8007000c497854700a64cf40a48571007e02340088587116e22e445e916b22da1f04164804702322234218827f09ea07040d54119808e004401f808d267a000c0a482c90ae2151c2c388b922da235413f40478006151c0a485710b0e22e48b68011007e023499e82c9034e011c0a9888d09ea04620a9d33d0292014c00181a7002200fc04683850592011c2a385710b0e22e48b6878b11761fcc45b916b0f0a046428081a102a61a620d0c011007e023499e8003029215c42a38587117245b41c282c900a622dc3c588bb0fe645ac5df8153837a054a08cc92f0861011e2b88bcd2b3e31f2001c1a1029204640018c13008e06ae0d98c7c800704640d08003008f1bc463f400380224cf408c8053029215c41b081ab000631f463f8333008e162c45b88bb22d61fcc14c82b1067a07140968ce303fd06ae99e8119111a547463e8c7f02921c4c99e8361008e0ccc008858b11761efc14c833d038a14b43ad4119834205242c588b722d604640d586f10d1d06ae08c80530b1622f43e088b722d606840a481ab0383000c2838c0b1776305433393e5051652242798dfa8357052444688d50b1622dc8b58c150e26466460541a180a6004499e839f029215c41b0803f0342000c0d58c7f18c6011c2a18111245e0a640e5950f078106ae0d08053023207042c588b9107622dc8b580030292086c088850703563054605838103dd086e01f83fe83df4f9419986dd2819072e45d87f3116e45ac14c833d0562071409694c103fd06ae5e18bc5179a4f9408883330dba0d34a0641a18292223446a81190356202460b411982324cf2029d33d029200fc046801100a60b242b885470b0e22e48b68af5048a2c2a029c05303421bc458741a18342014c0a483610b022c3c5858af516062c34023858b0cce22dc45e916b0f82230444684f309162bfc853861329120894350405380a6070699e95110021014e58681a10292162c57a8381117220ec45b916b06662c0c5828b0b02221b7402941a1807e02341e28010832b02041134149802205240ca933d073e20d401f854712920f2c64241958292151c3c2803f267a06542b58949034216220cac03f0ada0654acf8c80832b004401f808d059206520d0c8b922da18f40cac03f17a1054e0408719059a054a0a4c7e9007e321a08cc703002102f614c833d2a11015e10983a310aa061414b8213074616b44cb823a80a750349f2402b8b4e1072008c03f0022014c5f58af70ae200ac5b988df0ad651545db402b802200fc5f587e917d2) (ReplayFast.packedGroup 6 0x143c288842709e2301c26b8c3482bf2efc57f947d02421d5c8e5815f16f606c4154947d187230f4146837f01ae216c41d916d158630bc0679227017e30ec08383351bba30cc7ab940482bf51f409091cb0eae2bfc61c828d231630f42aa920517e104860018c3e81af51f413d83b3180e0cd420d8c3a80072bfc06b8003072a2efc61894350385035e001839528fa0ea457f8bbf1862070c2bb885922d6035c60393ad1c4230ec27c889881af0e546188577007a2bfc0018bbf038621648b587a10cc611d45ec83af18721c341d180d705360714a0c836b0432465419040d7875e512c61c403d84b230f2001c259187a2bfc1d7815f16f6000c61c8c31102211d45ec400382be2dec0b1802915fe0e5406b8003180e21c415a833907ba4f8409086cd007a35ac1408bd8807b15342a88d5c8007035c0af8b7b075e211c194885922d638840018c39185e30ec15085510c620d1c01e872a81af035c5f8415f81ae2bfca3e850b180e0f1c61d83550a0a06ac150863102d20d1c1af8ed905be01a4a99815e86ab142c60383c71876035c1d7839507522ff40d1837529660d521e3c37f072a51f41d4832b078e34fca328575113213c46af450b8a16035c57f947d0542141c28a8c3b0c621d7c0d5c1ab1a11145628386eb072a51f41d4885910b645ac8b693e322e6226427893d28a17035c1d78bfd0a0f0ce438845058902260a06bc259187a2bfc06b8bd908ea30c206bd30916f60c5c61983af18720e5406b885b22da51f44088c2f0aa2219427f8c3a89eb472ca3e43af875e04ac57f8c3d06fe54ec61843af872a09641d7828d01610ebe34b839516a62d341bf8f09003e247c5918b1510c6008c1d78329180d0d661bf835880070b0c0018395066a34fc1d4889909e230ca180c74d0602050c3a2930f21410976834906b0e9e418a0d5c37d1b961fec42d8395038625cc2a9825d180e1b540d58cc31922472c011422182f60882246caeb127e2e5223dc47b13e9106620c89bf160111de2ad94a684b31e148e5848a81a3164c3c282110af650f420d837f180e0ca41c88c2f15fe2f6414083ab10b6207c4268983177d033e20d8c0706520e4427c84ff111a04dc0688259108e21743f98155020e489c61980cf177d09660958c3c81a313e420d857b02864c3c61c8aff287a12045ec8c3101b603447fd42118836301c1c88c3d187230bc3738afe816330f400f8c2e815b4dd4ab4407f81a23d3c42f87c10fc221648e7882705020e4c37387c70cd62b1412c866508ee1f8c03f8211016202b223ac97927910d662ba8358884f058c15a90db1ead08ae8b68653201215346198515103e0dfc1c9820d282608ac04d8f5717e10c9e19a8393051a2fc421387cb0db62dec289850f0ea2489c0838c31091a034423a4033872a00ca180c3011a52358a180c7130e2e34c2091d2b525ed011e38a83990eee0c9c155916b1082011c424879d06020b24091820b28650f6628c83d910f10dd62aa837d076235ac42d86cd0ff60dd4369442f97fa10bc6c786e31b0d0e262aa838889b30ac40e9871503fd131e16480d1038112fe10d827d0591092e106824a8947111c26e4097812e0dda245d4a7037911c6041822888d746e430e44638152095a22ec0e31615056e2e2882481330864a2f809904de46948d3815a88a736446c58d4088a304dc6054441976a1b745d744318b4a1892217c6db0dba3622213d4fd17e110862f79320883b17440cf440f8c4219221ffc705024e25ac494906887e30a343e143e7a1ca43ac2028fac87cb22fc5a383291679057e0d1823b1bd653940af403386f600cc1d743dd867212fa1e5d09b1f8a052c83143c187be4a7a1dac4212601015e02b91fe875b161462243898ca22864214438399ca199c67c438186e2196a10bc57b06ca084c10b895d27210d861fb93cb0c0200921acc33501931c4c1ca94168027004c28780c886ab2d4466d82811a890d061c186f51aa50b76ace944d025109ee1c883290dc909c619c844080a7014c65c412385320a9409180e305b9048e14c81230f2a0a942c980dd056644fa091c11305322fa2089c299053e2edc14c811302f62bdc77b8b7282270a641528be48117051c08d4071a16e41cc26890c080df22545e08653189901b613d8c48809f059c0b2829915d2009c037807100ca01b46eb957101160e7c1b882711eea058c295840b2a2247240bf804f0cba098406a86290d520f9c4b08b8d169903562c986b6809f55c429e852b241611ac476804e80db0e7c1b8829902ce0594574802700de09c4032807100da058c29985392992030c11d88b5032e068c091817f239651fc19e834903e61d7c08984ef01aa1ccc8d341138646002408985ff0ec6375c74a814b026e36cc7338c170db62fb2089c0090a7a058c299852b0f56375c3e4846306823a5498781371b660f746068b7702262fb21a8c13718250d06040803f1eb500061b7800105cd0cfe9ce87868663175435b431b8ca20b82189c3f71cc6269211bc42f00860fa2001c003046d0c160019446858f000c16342dd80062c9a164c00317c50ac60018ba2853b000c69d4297800634f2142c00318c109fe0018d3284bf000c61b42578006311a122c003182108f60018c768453000c58442278006346a10dc003179107fe0018bb283df000c5cd41d38006))))) (q (q (q (ReplayFast.packedGroup 6 0x1f6c1298e372032198c3eb87a700364bcc60682fb200108664a080bf054224ea103cb05050a00cc634875717be0a046fe40b3850a00cc6348757160a2f7c140828518a205b406d8f4b040e02042ec8bc480670ea40be80b3053600cc621944518ce0dfc0108dfd10b245ac70e8c5f066a314443094ab0aee198c60693fd07460714a2587e70e1a4b141b5821912b20c82059d44518ce0e345824021960a0a1c1408021178a2f7c4088b8080672c14142844900660a1c1408bc517be472c0118c67181a0dfc1958c5080672c141ca83350c6a2e042248dfd10b645b41d88c67006615444328bc511ba2fdc36694691e3e02cc97543b1960a0e5419a8635288a2e02010cb05050a0a34143828118c62f145ef80210eae31a21c6cbdf08ea314216fc17b1701008614291cb18ce0e541f383c318860ec413c8c67072a008448f91730d9a0e3431a8b048043218c40180211bb60c8c04d82de87870ec413c83ef18ce0e541fa83f3124a24b44318f2b00422fdc19183c287eb319c142809b160a0a046ed8bdf1006084c282891f12aa022c8b943f3850a1204233824118a24dd42bb87a10cc61ac21d8c3ef18ce15541bf8395160a17241d88bc510b2216c8b587fb1bb6314404d93c9087e2f7a1f7cc6318ce0f8e1f1828d16090f9e2988bf687c70dfc6548c5086b70d6c3d643e187024442064c57501910f56200861687a710041f94003881a000a1e6c41100050f1e2048002875f0f5400143ab880e000a1c1c40500050e06201800286fb184c001437b86f21c72091c5e902450cae195946486e70dcc1c0413b872a04ea025c7990095035e1a180d683a315440e84375845a0d8202dc05b08410d7e150955c846f55ac31f42338baa08da0c7c18f04650d5600b8522868f10f45d6433b8f2a0022116c4f904590c9e9ba811286274a2437d4301a3920022176c0e30451011e01e850f0a361e2c02389128573084c1cf8376853b190429f40818102000a037c3cd06761b642a6834d113a24643c5406d80de01b213dc47b0919097e4b88b0c84570e0c33485ce844f0f9c0014221a6020c4a108c55308d506ae1f78002831b0cc41f5415f807e2c1a0adc29d064a089a090c0752671044e21b8521000503461e98002819f0fd456140c583da0ef203fc5750e26507a01ec3990a89000e001825f007a01fc5bd80c5187a53ec5f8949b020e38a461984ff1876033c61f8ddb01360e2c57f8dcb014a30bc5df83dd0b3e034427f84f1259903462cf92330bfe0e843bf86ef05720bb417581f307761d7cab89592819f1e6401e807f16f6031461e8e29186653ec5f88ddb04be033c61c8aff014a2efc15184f111f60c02067c0c5187a01fc5bd803d1bb6026ca4d810729f62fc457f8ef7177e0d0c14f89b0818b00f403f8b7b018a2fc43c98c33021e04ac61794a115fd031601e807f16f622bc2a9812b185d00f601e8bf104be03143ca8c3f135e4cfc366855b0ffa1efc44e87f922d601fc5bd94070f2630ec619810f0a9e12c4a6285170922102c5ec93cf019e301c0998eb31871033e38a941b065a1e8c3ac86750cde056a062cc3d04be033c27880c51006247c068803d17e2186412f859f246617fc1d0807f16f630e44598bbf042e0f8c2c98f6081a330fc12f80cf09e200f461e8bf1018a30ec3fc916b04be30d41809487022623ea067c0c5187601fc5bd8c3d276a30ca062c03d17e2097c3fc80c50ffa22744518c3d019e13fc6198121177e102c5ec80d1187218640998c3f031a301a090c34501af0a7c0d1958e81a301fc5bd838b0ffe20843299413014a2bfa067c07f16f61b3437c80d0818b002427c825e807b031412f87fd113a035c61e803d186a0b0406740d7818a00f43fe889d04be01fc5bd933f0de21b3461a80d187c230ca062c03d04be1ff461d80c5187a1e5461f87bf267e1b3426a8c34818b200c48f807f23262dea01ec07f16f61ff441e80c5180e00f461d861d04be1b3436d933f187900f640c80c5180e00f43fc916b187230fca778c30818b097c27c82c300fe0314093825f044230ec199833d20950316278825e807b04cc01e8c070ffa20f403f8b7b018a30ec36d861c818b097c3fe883d018a033e27f8c32818b301c03f8b7b0dc61872058d5332a99000e0018c1a80ff000c60d817b04bd000e0018c3f11fa13d4062869728fa01fc108947d019e01fe61d816909ea04841c980c501ae2c8c19a83b310b2216c42e91cf22da1fcc0588aff01a230f40af8f1717e20c9c432851300fe30c20afc0c5187a08ac5df412181ae2f62062c0d717b251f40628c3901ae036c2408aff126630c2068cc3d0dae30ca062c0d1187603145bd8aff066a035c5ec8c2f07260a04a228c3d0aa234fc6fe87cb1866217c5f88f570fc2026ca5b8c30818b2bfc6178121180e0df40688c3b284a1fec42d815f018a0e4c14083350755031606880d70006337c0628cda82bf5094401891f01a230ec06b86f719ba47f48c98c8b0a0e330a090c37d0722034461d832b02420a041d5885b0ff65094617412181a230ec195839101ae18d466c40d191fa0484a3e80cf0242096461e80d128f90316062920d0a11035e0018c3f02be51f43ab8c3905120e9c3bf837b15fe13d461e865323fa3bdc6178b7b01ae033c42c885b1876228c40f916d0c7637743c68bf11866) (ReplayFast.packedGroup 6 0x13c40c0420d8b26030e314930480ef083449440538892079c0fc81fd0bae18a43168487214e014c10f844b00ee3254402869101860ae415182ab8b46168415542b98b4616847d48383219a0aaeabb91e92b521372061c62d0c5207f40fc805329fe112424385a10aba030c8f482b10c5a18a4224848703fa16840fc94ff018647a42eb90a7043e3254402869103ce0a8e07288b525f503960728fb51f4a4d447de40e58706095c2f690b480a7175c2248487214e03442e985a101ca4cfc2278449090e034432e82ab0546031c029822505633ea41c190cc80a71574224865d090e0c2c02984f1060206ac0408fb485570fec8f494dd0cf503968698fbb055255dc1fd91e909e2408ca6e80e50b2a2c6a154d11d07063eea151cf8707063f92142c6db1319054e012815325f509f60689114828b15340a24263a22a3f0c1e3913684c34154167912084bb43947d683c721dd095e1c1911e83331dbc0cc4253a2423efc1c1911084a34cdc9e587ae849b11045cf4097812e14fa124d0a7275e00ec7d8415782ae1ec211fc329066a32820ffc35b0f5507be087811116e9074e5d7810d0397345c0878b9e83834474a739092837b205c98583be82eb43bc872838121d5056e01e86b6823308f41228471029206cc24580478e2a1b6c1c2804681ff0a0c18940e3854a038a05ec33302b502c67e18383224901ee242803d890611fc05e863300f6120c23f82a100ee092408c839f047e12dc8c488350046122c01e81750cfe1dcc22588b5296605c4a7586f301620ae40f8823d0cbe03fc36186c71f5641f40a5825c807b477426c81cb0562074c0ff81ef0db615dc01e4119890601ec11482a1019b131ca27407b80f61054124407b890609142418471029206f4241848b08fe08a40e0807b04ae086c21d84630e4101ee241847f00f609240de822904f205d406d84c702320e84a14824d05920b1c0a180cc8233120c114807b02ea11fc08c424d891609e441a82c9047a095c2a883cf036652f4a1487a9058e050c9918ffe82eb05d444185e08383120c0e041bd837a120c2388148837b120c24586db0dc608f428080a480f7120c12481bd049a11fc11486190cc61a140a4867d04f2036c26384150592070412b84bf047a122c122817f110a1b6c3c2838500f64f6c2b9800905ea0d7c05884f30a8202940888ff080f70aac1998891112620ec42282d505a601ec08881970012029411d857d0ac6124c1b9424d84f2552a0dec48308fe08a408c8249090611fca88817f08e20e7c13c83bd0646511411489b9047a02f42258213057208ec15481970292095c0de8551070a46c205ec229017a122a124c4830305091e889912307063f0200dc2f90cfa006a116c2091cc60c9a10cce6302250836217828d1299055e22981570e26350a058c1730161081e02c82ff120106e60b994e082df002c1f441578e2e114a066c0cd02ae0934123907082af3fdc1248ffc819b41b483c82511ff102ce24a80cd05d5029e1a282a314520d8c4428b6908e205ec28184ff0b22164c05680a7016503a61fe8112819b4ef496140b386c6210c35b85a90ed20baa053c75f0b1a187c3d240a5850a008461080cd18ce05ec5c080a5178a0a7c0088c6529fa2fdc1a181a3277502960668c67014e0834582827d04860084610828502f62e042aa80a502de194c63182a504c202040b680e8814f0a14053802118422f7c0088b05050a1e140bd840b1702022c782401180423084142801118d215ec3ca817b05fa08b46338b81181a317c2aa80b317be102c0ab8bf6816700846108285002231a40bd8b810f2a319c582846d178a15ec17e8c0d2466198c121827d072e05b49394011850a0044053d1cb18cd00460108c21050a0b7c0538c630f3200846108349160a3bdc5e294a317be037406d816d0021029e0108c2106920a14582825918ce05ec5c080b31886527405387ff0fc222240dc8483010231440758f4102da528c5e241b98042308415294ba81670a140108c21054a18c43af4021850a00ac63280b318c609643188c67040e310c240802109f2317c10c8c69072a06e42ba885922d61e8433186ac843300ac63280b318c60a141038c4309f2317c24087570a0631441ba80db02da06ac80f420784b2319c582820723fa2f12103c0b318c60a840158c6504b2319c1bf86310d5e198c628843b040e31a41ca886127820cbc0b6918917ed081e0598c630056319458282850eae106c1168bdf01b605b4606814318be0a0409b8ff881670a1410391cb0165081e095802b18ca2c141428c6706fe0f8c6348503010200ac6328285083608b46068c5f065253dc09b92ae819b472c14240b398862c1463386e723fa0e441c98bc5181a008c5ef402b960a0cd40198c63051a0ecc42c916b00562c140198c63051a0cd41d9885b22da1fec0598c43284a2b0c5c0944518cd02ce142857b160a00cc631828d066a0ecc42f87e10166033406d9437158a098c040847d21ad02ce142857b160a00cc631828d066a0ecc42f87c1016650dc33186a30d4a0df423e90d70526472c5e2865318cd02ce582803318c6314414683350766217c3e0828517be05b48ac902b08fa0df2019c335160a0a140198c690af61d5c5ef839311fa081c42d885f0fc202cc6218481288a319c3ba837f04322f1410680db02da)) (q (ReplayFast.packedGroup 6 0x1de0a480bd00ee0d2c2db90f880ef01dc05e829325de458a03bc047029213e40a180772a71059e0a1816080ef011ca228149017a0a4c0b38503086613f421a834b0b6e1adc861870500ee43d20b3c047052606940a480bd042612a4044924504e609bc035817b244e09d40b3859303060d2c3b3876d03e21d3427c90a71132065c0e0803b0b990706844911709a2441a0cbc197210e44140d9c1ab08a1065e1c09123211a098485a82ff17d90616843908d070242420c1c0470b2603620bfc5b7039905ee02383a706c6005c0d28149017a04a405784ff09e212e426185b706961d1436581cd00a6061490e416783ea52ca0aed3832965055e3a2814302ae420c86384cd051a0d420abc1430682055c39f828d20e900fe01f812f2105052602381490aba47220adc04709fe140c0f140e9808e164c3b2850301d105261e28022826713f4023411989e2011a066c593008d02f60bd8047808e08a2041d1d5022501ee029863680430c5c010404780f602f4023808305da060c152848b0f0a0524122823d0db604643428265285216640bf83050286056c0668f9f007a096c1034119817a04640c140cd83060bb415280470d0a1ad4a14815b058e050ca5e81fd1f3902f60c19511008f060c1768047054a0332023c047097d01ee17681330305011e1768183054a54341768047030605fc152883506ca3c8c318807b0d6d011e12282ed0916060c0418047096e0b2415294bd017a1dd40a4838502ba1a0c040817f01b6131c91387f71e46041c0cb81f1041636a4168415d85da011c25b807b01b6131c8154047848a020c0a4823d0366122c023818282b7056c0bd81c082b705ec0ae81670102056c0a182c703aa1174145821a83ab00f484c415b82f605740ad8083010200240a48143058e152405e83250a0207520b3c17b0102059c176829f2a2d07560a48297035e09fa071c17b01c505760ae84f3010105760ae84fb010105760bd850d01c605740b4c03d2a2d059e01e82ec82bb05ec176407b80f612220adc78502f6122a086c1a5038e009a05ec0bd0291039e152817c81ab0a840ad40d382ce059401340a78456039a050c25f2065017602991ac80230174114838b002202840538afb0e2a0cb49cb84f10149029e57d8b070f321d140af813702864282050c0111619017602e8b0b054a23ec0088b0d15f2464c48e915d014e028457b40a7854a23ec57c8b0d2326244c8b593c9160502860b48b01014219640fc8af4814305a417089f3021a259202ecb0116060e2c784891b0f82222448991cf22d619443ba855302ba10ec3338577071246640ea93c927b64fac42586a108e602841c084cb00ba034c3ee83d2802303540538b0b160200443788211020e04343138af88023004457d40d581aa05a44b58229014e2c2c5808211267e1b3410e8b07014a125c57c421d89f208a206ac0a716162c046f680a5021e0842053c229054a18c406a4011845213fc053801084230c6c58740a7821e08441a284a105e208a40b48b01081608740538835018e0d8c28180ad01a2089420c8fd2844b538431882a525fe01442e091e3089a500210ec21108162bdc1a284a102d22c045858225053e068c10e8240844b14bc57a4211844a2be410886e3161d08461088b00844b08a45808553267e1b342358af8841b538497f400780a6001a103c27303ca53aa0fcc24f294503960728970839b43ec874838121d9070609982ec837b476408941819cc606f20bbc4bb26f1025e04b829c82a73d4c333919c822b156443440f385de1cbc9f040b18d3602c2076c23b1f79014e10685d50c5218b4176805303d2479402d40b18562432a02dc0b12229014e10680530c5218b431585d7214e17542e985bf222a42ecac6803b033e201434880ed02a6016c97d82431d4a3a2c892405ba87244fc06d805b205503b634885d3228244ec2eb90a7030e16842df921d227e17bc31c805b0f6640ac35d83fb22864494ac889b281cb137c4c3802b9a7e00aa061c5f3040d014e07280c300a503962c980538302079c0fe85d70baa18a431690a70492014c15181cd100a1a44072405383f207f42ea841f00a605dc7d84053883e0fb40fc862d0b4203cc02981c10296416a029c1e7083e03cc0fc85d703fa175412490a70302174c316862b0b7e0734112880d10da020402983db0942142427380ed0956253a076d03f206e03b482e405380a608a2079c1f90bae07f42ea8249214e06042e98fbb1f7e3e547ce81cd044a0b3c25580f3101617ac3f5805323ba04520fcc1f90bae429c0c081fd0baa092431682a3039a2014348825685470aa488642578302079c0fe85d50c5218b4072c0e50c5a18a42ea818103ce095c85983832169095e2f6823b25f6090c75291248477095c88740e59f623ed47d280e51d4a090c97d41f98c5a18ac956841f0bae07f42ea8249214e06040f386290c5a18ac2d081f90892119cabb91e91d1608ec2df845d0a1a1284151828b04510a8e923880d10da0f6c7d890b3210e03b4889423b89e206e20fcc62d00520a8c2eb81f90ba618a41b889b91eea1e5c11d865c854718b4155418183f207f42ea862d0c5608348658edf1f523b84158841f20ee052c82292ad057217540fc81fd0c5a08348658fa90562107c83b814b208a168423381732aee47a41aa94e10686) (ReplayFast.packedGroup 6 0x80e10184d121c605348264203a1ce05348284003891e183418e8203095e227c43f81e9044e091c0a784d10005080e083814d03924d7c11341d383961da43068009020a056c0ae81d31cde226426680a5183a30ac24780d10a96081444f82c1095e080c5f7420590fe2bf404083cc83a7072c3b48009020a057410280a516f2043c3c881d318550816004815b1131074e0528b79183a123c2a68e2901a20c320e5c105016206ce0668248835302c408280cd0167016c0ad843d020a4912058c051020a05749ba800901624aec05994b9020a010c066815b11320224922806904ee44940d99098816702c40828043248a05740828043019a022445480d8816302c40668051020a093a058c15d25b208cc0d4816080a3056c0ae810502dd0026082815b02ba02cc0b780b100a2072c06681050012095a0c2c15b020a55da004c051039603340ae80091bda192c051c0bd024d002602880cd02b6041400480a3025e02047e140a3820a056c059815d0302028a059c051019a041402d810502ba4dd402881cb019a192c26280bd024e51cc93340b182b60414abb805103960334082805b25b20582028c10502b6057405980bd041a01440588a1d03ea0882058c15b020a02cc0ae80bd041a08140e580cd0e9a06143b48765046607d43c88009016200dc09b80a5035e2fb201bd095206e421c85390970d7612ac01b418582b60414059805102ba02f410681cb019a0614034820126ea074a0c2c08900860612028c06b0846398c02840b3840a04140e580cd02b60574152829903f608b405e80b3076a074a116c0bd02b604140fd815d041a0ed4110c1cb019a04140ae946124a60612102c1cb073a0814a4a81e111f5081605e815d024e072c0c141d3824e06161158175029a06120e5c15b020a4bb40ad80cd035204140a1839d04b6016a0d4c15b087a04140ae9191040902ce0ad815d24a64aec2d285a125f61dc40bf874a816302c406694ba81630334082815b02ba02c405994e125fe08b402840b382ba056c06680b3035223ec0a180d88353072c82f40b38586049c059905e816305743b48c7f01620b0c09380b32096088483440b3858604440e940b18c46014c3b2876901d2023c066815b020a05741348c012b1e28a40d481f506c60d9c05982eb00be53849de83fd28ce02c2134c0cd24a6464496c843d0c9508860ae810505860b2c166812704424dd481e4221819a08840fa90a6844303340ad81050442041402d4265a09e3e541c190548167537c05940a784be029c818420582ba4dd4102843d02860c54462877084c30a940f34249a22a092489b425b8ad2050c15d942a84af3e7484883c7210d094e08181fe849f44dc89283ab1f8509261c09124848b1c141294243a49e1ad2008cb11161e004457342418d263682061c74f018508f6066913a82df47ac1fb85a102dd08ee2168060827f15dc39140c38d76030a076d545057a04fa03dc5f700f502c607680b1054508ae1159058847344cc1f09120845741541c0904e84530a341418af6844b2e1c625873d18b104561fc8afa808f0454023401b8036011a10ec83f008d086e996804684330be402342178676011a109c361008d08461ba804684170b7402342078782011a0fcc217008d079e3af80468327064c0234025804a011a0f1c5cb008d0776321804683b34e4402341d58eae011a0e6c59f008d0726ac38046838f385c02341c1a59a011a0d2d29f008d065e3ca804682ff48cc0234171a3a6011a0aec4ff008d056e27c804682af13dc023410d8aae011a082c503008d040e2bd804681df11f402340e98b22011a05cc55d008d02662ac8046812b435c34e9136811f163c0234083a2263f041e3913480ef14fc25e80ee8093011c96c80492321015e02380770aba06940e281c7011e1d5c40880570af2020c04a94bf0b661e0404c84f10d5604a204cc0470f0216cc2bc88110aba561c35580b8812b18c439380e88107011c02b808f239601dc0e381a509e213e408187052a8a02e4094958680af011c047881100ee025449081dd03b6164c02b8082812b01dc0478095038a050c0e380b9008e472c1098099020752cc0ee80e9916a05c204cc49d057e1b2ca9a8105098609ac2ed8704812b011c40887570392071c14981c5034a084c0b187450e961e04363837704d61c1c044827501d1023e023808f09f2011c0478077038e0a4c0d2809509fe140c73180890a4e0fa4066805a812b01dc047821303ca07640f38239017e011c0ad85030b260862047c0770392071c14981c5034a02f410981630b6e0d2c0cb808f012a14d429b837704d21ce424d8101093a1d2c0ab4095808e02f4149819700ee07141a581c9038e069404a8745136636b427884f707d201ec0bf4095808e0d2c2db809502864784ac39227008e13c427b924509d2164c9c3807b0225025602381570af213bc27b808912d9023e023819700ee071405e834b0b6e07240e38293042615740b1836306de040c188815d1336043405c8099012a023a0aec04705260694ac3922701720afc3a1815709e2164c27b815d011201ec12e41579132055c01f4197808e01dc0e281631002040c0cb95872872011c2bd877f1159065e1d3877f00ee071c1498213133602e48b1417b983a19446134077808e164c03b41498e0a050c494812f2101))) (q (q (ReplayFast.packedGroup 6 0x4454018816d029e54e402c90f91152204c0f982c323f21074853416d819a4262022c0452aca03020b3c4252131053609b8c05030a0a34097414982e61d1a08ac6bf038104360018509022a0434180411f96022bd432c823c823703347e141158356004a085c713079201bc0a69396820715dc00940fd91f64aaa064c93b161502d61d9916710f5028e5a58b45168e2d2436c8713023d020e1a180a280a70d0c1528a1d03ea1ada012c05d00f60092028c0db204a44c4879913d0eaa097a00dc24d0e1611e45ce401380a2317400980c9054a046c3a680cd007a05fc0e681970a121a7c74583310c32014c00d8705016a08e200dc0cd01920a94009811b0e9a00f4284817f0d3e0cc40e68e8b017a186402981271a26080c5cb40138192020c30c8bf50192020c0e6870d023202f409981e3042e046c199801b01fa004c5bf401b82060a94066801b067a014c198817481fb114462940c9823605f408580c90232223408a944501f9045658180cd03aa042c064813302360cd4040816717b9042e06680511a962d0c0ea80db029103260be811b0e9a0cd408a803d03aa1424a22920d12fa042c04080c8822b046c19a817d00a235dc2fc94450229059e14081a681073174028c79902361d34041805118a61c4c2ee8c1f054a096462d94fd17ea23ec0a1874508a24282028c0830236046405293b500a1020e5bf80bd0105032606690f91f8607f401b4083983e046ca2280c9111a1d340414149930e40aa08dc00318b1042e5ad86e916bd03f660f8c5d01930cd4064837f18b5039e270814081ab000c61440bbaa3a2bd205ac6dd0db635d204bc25f066a261a03cc0db2026097c085816d130e03941fc839317a9017e6d98c6e807b18cc02f803d00f243e202fc03d0d6e0a94001805f15fa0cd4586405f80be00f435b8157042e0a9413c86ad0cc6040c0ea8003012e006c10380b501760cd41508bcc81770a941508bbc816b087c05a819f04b230aa05ac33508be2f9c62c824b1895025e0ea80db042e0a9400181430122261c266900081230ca419a8c1480eb08fc651832d1935017e01e86b701ce00f435b82a501aa1ab4472807902ae1a0433e8133000602e4a2292ef0122017c04280750b4a08640b34075810a00f40ce807502c1017e05d80b5288a4ce42ce809700be06741ef81ed0bbe0da438240978b4a127415f8219205d02460ea80db042e040c3bf9381282214fc362849f038e076491f86c9071e0bac2db814901ca406203cc03d0d6e01e4a2280e680f301e401e86b7054a1ab40ea877f00060a844728091012e0d2c94681c6812f00f435b80790006040c09986ad02ae0a8415292ef03aa024447281f701b60c8c19c81ff02860e3c04b8ff51f26052c800409781ca041203cc323007a1adc0ab82a504f21ab433e86630266075400182a103be07dc0d4944501b601e404b81c706721c3409980030e0a075406d803d0236022c813875101f9046e09980030e0a075406d803d04be046c81340978172058c191821702061dfc1a5814303920b8c08b82db03360e3c0ec86c5012d066e06d8105014a0394813819b0db230ac5f487db179d066e6d98ffa80f302e40ab8047034a104c1ef82190696050c03c819a835300f407386b6833f307c60e8bbd04da2f5a0cccc4f060631320c4cafd161a0c0c582416f813211a208acd3f1b0504160528b0f15fa045458640b3833e48041ea40b182660292041cc1f18b631641ca83351a7e0464019405184b2316a004c3350289000e06680030eda1d9c3b7810502b61d34004869700a202c473180b3010605bc0cc81a904ae3f0c1e38189216506a60e580b0833317142e191108313179430a925f00b105be001876f02bb033489b40b383ee01ac12140b180061dbc0288105036501460668003020a1dbc004803700a2093a01bc1f70d6d002606680030ede04140ad815d001206a489b8fc3078e05bc88a4009819a000c3b78105049e07dc04a8003020a03343b7824f03ee00a40ad815d011e0924004823b008616940448b0b0952005c1a4893b093e0a442304009849e494c1244003819a000c0ad8105031255dc05880b28007056c08281892aee1d94004889900060e1c83f4003816206240e981050eca0574001849903ea00240ad88992aee1da43a68037029a4154268905c800706240e981050c46014c0fa876900060264058815d03324b54a5c820d02c646d402f844302e61192102c1ef0149074e0ad8105031255dc058805a8313000c0588009020a056c0ae81d302260974731889911fe095c0a6814f026e192c8f593cb0422005c00594e10372020c18e87710416087405284cf1832305c36684390eee15346e281888407043c11541d382b60ed408280b10491000e0668002830b0d44636400383a60614082815b000602c40ae93cb1cc60c741d6827d0149074e00181cb820a23fa0d4c15b07690616082815b000602c40c283b5019a095a001c1a9019a426408280b1019a016c00180cd035204140ae820d01b1000e0e58765019a06a4058810502b60574052800301a20eb418e81e900b5000e0e580cd02ba056c0048899014a1da473781d30eca06a4058810504060eb4626854d0005080e058876502b6002444c8203020e0574052848f026e1da473781050a96000c60b84af113a246456186311825) (ReplayFast.packedGroup 6 0x33400a844301260bcc09586950c0217fc3018d850226059c0fb81ed010a009c06081ad063a00cc2db8012802b005400d4033871e115411b40138026003c152889905360a840058133007a000c0198af501462bdc3468b1080670a6c06d82a5001604cc00180e500d1006e00782a511320a6c15080e9001604cc01e8003019a00cc063941102e6014c0f081f703da009c0498055288a010400d831d0b6e01e401f40418536002c319803d00810156047836d05cd014e01982a1018e05cc00782a51132002c319869702da0f2c0b0813703be07ac02985e9254e206c46c83d50b8a171c8514053a086052c7d3403384b200ca020cc25012900ce0058033001e0a9444c82a104f204cc01e8003019a029402c8fef008202a457e815b0dd22c3a020c00b007a2f4470e8bbc80670a941508003179a00a603a8b0c8037002c319803d00064f3404a400f82ae002a006c15f0165002e005810d0149002e066801b0016003c00681fb00b50036019800f0016006c31086290052128400180cd001a0054221810b008205f409582f50d2a102c04582448083002c00680cd08ce006c01481fd03ea1d1c9dd817c802b033410d400d801a03a4019801b0c4218a40bc80151372010200ac00b019a09f4580400d811e03a4019800f0016006c310862902f200a425080cd0a6a14f4085946712a24e043558447001a0054092808904ca19ec0878b2b04b251a408f8af280671284064400f89420152005c0170052128400d922123224d0c019840f02fa002c007800304b2018c0a084eb0e0a03b2019c0cd088605ba00dc029094200cc00d806104c205f200dc029094200cc1068139006603f4250801b08ee1df406481b3265e01ac06585ab01120a4400684a28037006c01984a1000603346c2932f0491006e07e810f022200a401989910942083400180cd00a60a8412c84ed036a006c068911080a7128406680fd005200cc4c8820d114a09ec029817c81fb00a401980cd01fa119a09cc0cd20bd03f60a4874681974b8c0654055802e13a40644033894201549ba803323ca04e4014817c80ab03341314033819a093a014d445019a00cc040802900aa005ca6a8fc280570cd40154063854a03f2018c0630061040602a818e8167000c05940e78202039a024c42b0091059e07781ba813302649524115800604520a4c2a103cd047600181c0821703343594103819a1ad2056c6c102ed00e6001803880ab00f490680548053042c0868003014a00a4081811d0066000c08680a502ce05240e1885f0fc2216c44d828722e202040ba83d102fe072408389cb09660c8c048808b056a02b20bfc08102fd05d60198003021a02940b381490386217c3f08287010205d40bfc09b01e105d6066846682cf04340528003019a0a84081811d0fee3c8c9ba823482932f343748bce823b31343748c4a82070434066844901a2077488a4029800602f408680a5021600cc04080cd0d2e30b461489a7185605245f7802917ae040c6028339056a02b408e8bbd28ea09f460e411d9d5e004a081c54d0db20cb432a87150e46240c482939709c6145c8b5889b22da0d3c25686bd0f3a527c06883af0a3d00a605e810d014a000c614814917de00a408e8c0502061c8a08ec10d0746047406441498a9a0ccc08888650fe20562085c10d000602f41c7834d06ae02940148149185a30a461583990736042c36c93b9180a2f5c44c8919107a04744ba8bee823b071413b8339056a0d4c08e89588293000c1ca8981076e268c64383350e520c5c3868565180500ce05e80330292056e57e83951621052608680bd0006142490681048067000c08680bd161e00cc57e412fa5da005a079cafd161a03cc588407580ea30a2086c11900ab015408680cd224900ce58686e90065048e78d8ac281e70d6458740d9874a059a064c0030a1102c60a180b1002d02ce3a280cd228502be0a1816c80cb050c0328b06812f03340c64095819a1ab203acc8323fa312a034c08b20650196097816c80b3312c0cc8c1c80ab3e6c00b4027810e02140134031a4921a442fa80308083139400b40378b8e02ca018d31d026e0f4a00bc0cd002e00c401b81fb03ea07a402092ff00ca01ac8929115214e435c85d902b2b5e087c11181491fdd0106018803703fa036201bc031002e0924035808925fe4be402080d924c207dc0f285e2802f016401880cd0086105c04484a900d201540fb81fd012e01d40fe81f70086022400b84a9015e00dc1a1809525de032204bc03100864b44044407580ea429482b90b7204244ac8938097219d01d603a902b20be42ec8a090a721ae025e12092b280eb452481690bd2152418c86c8da10bea4d9202ac183098a00c4021808900d2005c02c80cd012e030c08c89fd037204a4001913b0f2202f407985b121f201d49cc80548187000c98c40978062010c20b84c500b2033496c803109521a5c0448069002e05b410082a50536030c086811902b604a487c85b107ca025c81540c3a14a43b485b91272256171c3aa812280b300c49ba81f10982060a018c0cd0062183412780591f8605b41e391151d16450c0618cb12281030e0ba80030a1213248f280c3217505d608c83f680b300c4306824f0b423f0c1e391151d3654da018cfc3226e00c496c95388063016c74591432aee04648f290bb23e6)) (q (ReplayFast.packedGroup 6 0x489c02f81630006004c0998093001e401c014405f8992030c109802504910086016800319062f34329823c803f004c016801f00063054625839100f20082014c05f015d007e0018013005a00dc1d480a1056a312c03a8b8704b2320c014801f179a117c0d889a280eb000c01680750041028605080031896028c01040a799523162051c003002600b401b801f00ea117c02b8b868143000c0098c4b179a01b4010404f82c602e43c18443009d001e07080068017002c0a6409f81c6001a012c00b004902762378006812f002c0bd40818102001a02ec00b00b902561f880068127002c0fc408f801604f2045c00b0212001a044c00b056501fe00582d880fb550c003407baa7e001a03cc6e7000d01de107800680eb53d400340718cf6001a036d1fd000d01ae77b800680d303c4003406580fa001a031c00b18fd01860058c8080b3002c60940558016309a029c00b17f9013e047853e8097002c5e5404180162e1201fc00b054d00f61458006806f0a34003403380160372017c00b189100b6001800b18f9004e0058013000631f2009c013017a0352011c143013a05b2009c17d000e000c5c38013179a3bdc010c2591905004e12c80070006320c11280210026036c12f80cd2055008600580030042001c0018c85190631645c38295234224943ef94ef182a134c5ff9525014a04cc0408773013606fc075402181b603740534013a94602dc00594a303f207343bf87b7009e200494686c7299e006c08e4011801601b2007cbff0042320a003c01315fa001c05e800f0f32004457380230016001c5808b0b160602ac05d402380062c343c886cd001e2bec1cc8715065a2c0c2bb941e801f2c44047800b001e008c9158663017a065c1d0800716022c2c5af8aef071610a48be891d04f245741de94fb06862cb2007c00b004600b40178023011e48ac33181cd0e1a02f40cb800b000e2c045858119160e15cc58781a11e12244c8e788a30266003a017c023017a065c00183ff0016008c016c0bd000e2c04585802d15ea02ac573402d80460e84016829f077900b61a1802395fa004e009802f15f6002c5858259005a0a2457a828315ee001c011402d8016001c5858b01024600b2018c37d02b900be0178785005900be005800716162c040678b0e805b0964587402ba48a005a006c1a3284d001e581800d005a004c0158259074e00bc57a800700162c2c5878009014900ae006801304b200aa017c02d02560034009877f00060ea401583a716062c3c00380a5020a4ed418b8ae7005e2be2003c00b002600b40018007161500be0b18870800f04640038b068057002c585802b06fa002c5858b03161e2bdc33580fe805704cc57b839300562c3a016c003161a002c0168b0b06fa00341d4802f113204640ad8b03014a2c4419a85290276054c5738af5078a08a2017c00b005a00341d4815b00062c2c586837d16220cd4487402d80062c34001800d02ae2c1c09983a902b62c440c48335161e0d7403f400f802e04b4007400d801a00b457e40078016023c3bf813306fa001c12881ab03663cf422b911a805b023c016920d017a48ac0e681970efe0e74001833d2a3a00bc09983ff056a102c6568597045e499c0228170805f0734386802e805b000c586802d026602f40528ae7276a04ac587402d962200b45838713073a0cf4017c00b0006033400b825b25da093c02e9142805b2c440ab80cd00162c2c1be800b000644dc03d833d0bc2012c89f400d801a2bf4588802d02ae0192016c065039a13ac00b401380062c32006cafd00062c340018799001a02f408c812b005a2bb40098b3a805b2c0c052813f161d006e0ab801680274ed459f400f8356147426d400b801e002c14d8168801f004ca22800f019a002c0ab843d028604cc319801b005a4cec07c9287025215a40ca82b50672064ca8282e8805b004c0e4801b001e03340058157087a04cc319816b0542040c04b819501ce023c06680131ec622b200dc00b007a006c3e6800b001e03340ab89092055006e0058633012a023c0078013019a002c05c8157121202f444c8163026600f40018121184a3d8c93193cd0a7e519c34a8d850036116c21680e103122c3a00dc0cd001e004c005815712121a0c05e8d1521ae04cc3198003032a044c0a0928703ee07b480a82c501160282009c00f0016055c0be82a52a1a050a007c00f02d2002a007c00b002610b408d816d019a053c00790f8802b30949e6400f811e00540b6814b0006003c005803d006610c41528899026204d400d8013085a0a4414d82a101d204cc31981df03d60ce41848307006200b41e58f6d005d00c604780e9001604cc81e88cb005f013403b822f07d500b60a5800b02661a5c0c3802f005a171c06f88d311a247e43448031248e027c82193331fb500ce0b6800b002610b4209800f054a22643198697031603640a7801509a2440c0ef81eb00e242b401888d1005900560b6814f0296006c0058013085a104c14d82a50266415c876804d0672049c09493332aae511400a401b8016004c2168413001e0a9444c8633007a000c3a2816d031603640a7873f054a002c0018697225a440c2f381eb069642b4161802f006d004e00d8013034a002a00ac00f1132002c01e8003019a0384079401380360a9414d82a1001604cc319803d0006) (q (ReplayFast.packedGroup 6 0x2047e14003800a000c47d800b000a0cf400640038016001400183bb001b02940068009019a411a006c005017a07ba001c003000a002419b8073056a0964007400b8646003400582590021002e12c800a8023000c15a800500124d1c007ccad03ae0efa006c32326960012005c00d0666029400280bd001d0026004800b024e04cc004800b00220d1c00b40118012002c08c8126801702f40024009800a02f4004800b002604cc00c82e500165384943801b008a005412c8010802b006417294e100360114002800b0816004c12c80148037001420580010f7a547414f84a4802b000c07794e1000200146c28015037a082472e926700720ee42d980fa80330014205800b002600043c880d7026653840229287002203bc0d2920b0132011c02680db0a76485c17b83b900e1005621581a48023000420c80111fae3e240a78fe08027000c00280c90982004c02e80250e6a006a009c005019212840d981810161002e0ab80810002046a004c343000900060048157001a004c0048085010e034c00280010f22002c00a814720d200140008009010a021c069800b002a02f40098204802b000c33b821506860a3c1b182530035002e00280bd0026000499d8015024e27f400582b700360ba41d080c4802b004c041800480170ad407a8816800300240ab8009026600140058115073a009c0008817066e0062000c0050016009c08a839d0dfe10f4033933b061e00740b2807300020bdc0f6958a801700140e6800b00360e7400a86ff05760cf418c801983c20ef200ac003002600140e6800b003600d4011401382660022005c1570013000c002801903ee07840fd8013073a00840049211063a4bb408c801f004600343c8814709d2033411c4009802600640f68005053e027c00a8119014a083403980270f2200240058c01177201ac5ba40278006008e12c8704802b000c010800500320a640fd801508620c7c0d990292576000c010800500320a64044804303ee07ec01380508043004c906812e803f00340028019013e046410680a5053207ec0f681f7039e1e4417780890066002c0a3837d228d006e059800d0006166c0c84019800a5434009d4d5002d003e60093b516e9002e0068041276a018a004c003001a0834052800505860ccc08886dd0e0a41240fe833d20c20df4020826700b1001600280078266020408c8012800b003437687f5014a001c0028009001e0104031802f0016058c374806d056a0e5403f804b10020182007c00d066a00dc04e800f10b2216c42e884122da1efc6ee8b890032006c0838021067207ac60b84a707b200a200dc00d066a027442e87f3001e05540108339182e04dc0144009801a001c05287f50dda30ac5bc8c1d012e1b642a6949f1232227400d9183001212ca00dc00d003600ac02a87f51856001c05286d9012e527c48d87e1000a1bb45bc810702a207241ee809b003e01a200dc00d00aa1fd46158007183a029436c8097293e246c44486ed16f2153419f837d0036041c0e4809b03a2307a00dc00d18561b6404b949f123222742a69183005100160068007014a1fd43768147000a30ac5bc8bef183a044425a81af001300a40684005801a00142a580090036018c6008037022200b4007401b801a0cd418b8ddd007a014a004cb75062e2e22003c0a50fea1bb4003800916ea2e2418b8b78801300343fa8007028e11240528009000b0014031831700a500160068335006e0274007885b10ba207c41d889b22da1fcc3df8ddd0eba2794600860f0c22044407b870906f20b5c0ac82ad055e3a9c01d806510ce21bc00287b30f76491c3238076801300343fa8007014a30ac5f780550a9a06bc1998285111a055c1be4007801a02943fa86ed0012001c5c48b79008200f46ee4007801a001c9138107046202943fa80cd003622640188023028602341eb816c806300c4004c003001a001c05287f50dda0c8c19a802b18562de41ee82b5046202fc1e2810727c23614066801b11320324056806f040e013c0808c2c800f003405287f50dda001c5b88b8916f20024020401f8116007a015c00d066a255a013c0ef0055002e006806300aa0fe402c40078fea08c4066801b000e05b40058027007e01ec0b9833902c100fe138803e804f001c11880cd00360324216804902e6045c10e8445004d002e0068899026e02943fa8023182e002c04783350169012619c8003056a0b9c65681db0639001e0018231019a006c0a182b5000e4cec0248339195a09542b281c7184a345404490dc800f08c4066801b0286001c0b9804926ce01f2024c003056a00fc19c8458800f06dc003401b82ae006c274924500b60124127400f801a020419a800f023607f4010403da2ce0272018c339004100b61bd88a12aa200a60ab888c8043033487c401f807a2ef200cc0cd21ad004e00b92ed0235003e018800d80260ea40be82590006004c006802d006e320c642837f014d003600983a900422264906800300322f3400f9227017e004c6418c590752008444c877f02c600b401b8c1501220e444238859104e00a400783c5001a1cbc12f8be706ee19aca424029805a000c00f80131e2e015c279825f0102025200cc02d0006320c00983a90042226401b8019012205140144019936a198c00c854d0053046405240218992007c00180cd0042) (ReplayFast.packedGroup 0 0x19a00240009539000600040a181570009000e0038002800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33188 : (runProg 6 (evenMask 217) (s33188,get4 s33188 0) p33188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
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
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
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
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [12] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h40 h64 h72 h76 h79 h80 h84 h94 h103 h108 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33188 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R (R Z7067 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u84 Z1037 84),Z4334,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1818,(R (R Z5245 u15 15) u79 79),Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z6088,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3658,Z7350,(R u12 Z159 12)⟩,⟨Z1209,Z4577,Z1209,Z1209⟩,⟨Z2070,(R (R Z5309 u15 15) u79 79),Z2070,Z2070⟩,⟨Z2818,Z6258,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z447 65),Z3857,(R (R Z7731 u64 64) u128 128),(R u65 Z447 65)⟩,⟨Z1382,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1382,Z1382⟩,⟨(R u108 Z2282 108),Z5595,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2993,Z6512,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4179,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1505 29),(R (R Z5066 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z5836 u103 103),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6706 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R (R Z7144 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z1096,Z4407,Z1096,Z1096⟩,⟨(R u108 Z1853 108),(R (R Z5261 u15 15) u79 79),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u84 Z2661 84),Z6134,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z256,Z3715,(R (R Z7397 u64 64) u128 128),Z256⟩,⟨(R u84 Z1240 84),Z4620,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2136,Z5451,Z2136,Z2136⟩,⟨(R (R Z2861 u40 40) u64 64),Z6362,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z504,Z3880,(R Z7773 u40 40),Z504⟩,⟨Z1412,(R Z4811 u72 72),Z1412,Z1412⟩,⟨(R u45 Z2312 45),Z5653,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3021,Z6548,Z3021,Z3021⟩⟩,⟨⟨Z908,(R (R Z4206 u15 15) u79 79),Z908,Z908⟩,⟨(R u93 Z1583 93),Z5132,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),(R Z5935 u118 118),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3235 u64 64),(R (R Z6778 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z7224,(R u65 Z64 65)⟩,⟨(R (R Z1147 u94 94) u118 118),Z4458,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨(R u45 Z1885 45),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2726 113),Z6172,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3763,(R (R Z7632 u64 64) u128 128),(R Z294 u72 72)⟩,⟨Z1304,Z4684,Z1304,Z1304⟩,⟨(R u108 Z2177 108),Z5505,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2927 113),(R Z6420 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z3996 u72 72),(R (R (R Z7816 u40 40) u64 64) u128 128),(R (R Z560 u76 76) u79 79)⟩,⟨(R u84 Z1448 84),(R Z4848 u72 72),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2329,Z5702,Z2329,Z2329⟩,⟨Z3046,(R Z6582 u118 118),Z3046,Z3046⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4226 u15 15) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5213 u15 15) u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z5994,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3335,(R Z6861 u40 40),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,Z7280,(R u1 Z103 1)⟩,⟨Z1181,Z4504,Z1181,Z1181⟩,⟨Z1968,(R (R Z5293 u15 15) u79 79),Z1968,Z1968⟩,⟨Z2759,(R Z6216 u118 118),Z2759,Z2759⟩⟩,⟨⟨Z354,Z3811,(R (R Z7687 u64 64) u128 128),Z354⟩,⟨Z1348,Z4730,Z1348,Z1348⟩,⟨(R u108 Z2219 108),(R Z5560 u103 103),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2964,(R Z6464 u40 40),Z2964,Z2964⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4130,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1483 29),(R (R Z4882 u72 72) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2361 109),Z5777,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u108 Z3081 108),(R (R (R Z6626 u40 40) u64 64) u128 128),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4243 u15 15) u79 79),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1751,(R (R Z5229 u15 15) u79 79),Z1751,Z1751⟩,⟨Z2575,Z6038,Z2575,Z2575⟩,⟨Z3395,(R Z6987 u118 118),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,Z7107,(R u1 Z18 1)⟩,⟨(R u84 Z1041 84),Z4346,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1834,(R (R Z5249 u15 15) u79 79),Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3675,Z7356,(R (R Z189 u72 72) u76 76)⟩,⟨Z1216,Z4583,Z1216,Z1216⟩,⟨(R (R Z2080 u72 72) u103 103),Z5418,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2831,(R Z6276 u118 118),Z2831,Z2831⟩⟩,⟨⟨(R u12 Z460 12),Z3861,(R (R Z7740 u64 64) u128 128),(R u12 Z460 12)⟩,⟨Z1393,(R (R (R Z4779 u15 15) u72 72) u79 79),Z1393,Z1393⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5608,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z2997,Z6522,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4187,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),(R (R Z5071 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5848,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3180 u64 64),(R Z6726 u118 118),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3538,(R Z7150 u40 40),Z35⟩,⟨Z1114,Z4416,Z1114,Z1114⟩,⟨Z1857,(R (R Z5265 u15 15) u79 79),Z1857,Z1857⟩,⟨(R u84 Z2667 84),Z6146,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z263,Z3721,(R (R Z7556 u64 64) u128 128),Z263⟩,⟨Z1254,(R Z4644 u103 103),Z1254,Z1254⟩,⟨Z2154,Z5469,Z2154,Z2154⟩,⟨Z2872,(R Z6382 u118 118),Z2872,Z2872⟩⟩,⟨⟨(R Z509 u76 76),Z3884,(R (R (R Z7790 u64 64) u118 118) u128 128),(R Z509 u76 76)⟩,⟨(R u12 Z1419 12),(R Z4822 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2316 109),Z5666,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3029,Z6556,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4210 u15 15) u79 79),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1606,Z5163,Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z5957,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3259 u128 128),(R Z6821 u40 40),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7245,(R u65 Z68 65)⟩,⟨Z1155,Z4466,Z1155,Z1155⟩,⟨Z1924,(R (R Z5281 u15 15) u79 79),Z1924,Z1924⟩,⟨Z2742,Z6184,Z2742,Z2742⟩⟩,⟨⟨Z298,Z3769,(R (R Z7642 u64 64) u128 128),Z298⟩,⟨Z1321,Z4709,Z1321,Z1321⟩,⟨Z2189,Z5522,Z2189,Z2189⟩,⟨(R u113 Z2939 113),Z6434,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4016 u72 72),(R (R Z7841 u64 64) u128 128),(R Z564 u79 79)⟩,⟨(R u84 Z1457 84),(R Z4857 u72 72),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2333 45),(R Z5730 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3050,Z6596,Z3050,Z3050⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4231 u15 15) u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5217 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),Z6008,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3351,(R (R Z6882 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R (R Z7291 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1191,Z4512,Z1191,Z1191⟩,⟨(R Z1974 u118 118),(R (R Z5297 u15 15) u79 79),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2796,Z6224,Z2796,Z2796⟩⟩,⟨⟨(R Z374 u16 16),Z3823,(R (R Z7696 u64 64) u128 128),(R Z374 u16 16)⟩,⟨(R Z1355 u94 94),(R Z4753 u72 72),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2224 108),Z5573,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2975,Z6478,Z2975,Z2975⟩⟩,⟨⟨Z671,Z4144,Z671,Z671⟩,⟨(R u93 Z1492 93),(R Z4899 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2365 109),Z5798,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u108 Z3092 108),Z6668,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4247 u15 15) u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1762,(R (R Z5233 u15 15) u79 79),Z1762,Z1762⟩,⟨(R u49 Z2579 49),Z6052,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3403,(R (R Z7011 u40 40) u118 118),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,Z7119,(R u65 Z22 65)⟩,⟨(R u29 Z1056 29),Z4368,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5253 u15 15) u79 79),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2639,Z6114,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z226 65),Z3682,(R Z7371 u40 40),(R u65 Z226 65)⟩,⟨(R Z1224 u20 20),Z4595,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u45 Z2089 45),Z5433,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2837 u103 103),Z6288,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z475 12),Z3868,(R Z7745 u40 40),(R u12 Z475 12)⟩,⟨Z1400,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1400,Z1400⟩,⟨(R u45 Z2298 45),Z5618,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3003,(R (R Z6530 u64 64) u128 128),Z3003,Z3003⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4196 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),Z5111,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5870,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R (R (R Z3206 u94 94) u118 118) u128 128),Z6746,(R (R (R Z3206 u94 94) u118 118) u128 128),(R (R (R Z3206 u94 94) u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,(R (R Z7169 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1121,Z4428,Z1121,Z1121⟩,⟨(R u108 Z1861 108),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u84 Z2672 84),Z6156,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z272,Z3737,(R (R Z7587 u64 64) u128 128),Z272⟩,⟨(R u29 Z1267 29),Z4662,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2159 u44 44),Z5479,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2889 u118 118),(R (R Z6400 u64 64) u128 128),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨(R u12 Z516 12),(R Z3980 u72 72),(R Z7804 u40 40),(R u12 Z516 12)⟩,⟨Z1426,(R Z4835 u72 72),Z1426,Z1426⟩,⟨(R u109 Z2320 109),Z5671,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3035,(R (R Z6565 u64 64) u128 128),Z3035,Z3035⟩⟩,⟨⟨Z927,(R (R Z4215 u15 15) u79 79),Z927,Z927⟩,⟨(R (R Z1630 u16 16) u64 64),Z5184,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z5968,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3317,(R Z6840 u40 40),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z7255,Z88⟩,⟨Z1167,Z4478,Z1167,Z1167⟩,⟨(R Z1945 u40 40),(R (R (R Z5285 u15 15) u79 79) u103 103),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2748,Z6194,Z2748,Z2748⟩⟩,⟨⟨Z310,Z3793,(R Z7661 u40 40),Z310⟩,⟨Z1328,Z4715,Z1328,Z1328⟩,⟨Z2209,Z5528,Z2209,Z2209⟩,⟨Z2949,(R (R Z6445 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u12 Z579 12),(R Z4036 u72 72),(R (R Z7850 u64 64) u128 128),(R u12 Z579 12)⟩,⟨(R u29 Z1470 29),(R Z4864 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),Z5740,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3056,(R (R Z6612 u40 40) u118 118),Z3056,Z3056⟩⟩,⟨⟨Z979,(R (R Z4235 u15 15) u79 79),Z979,Z979⟩,⟨Z1712,(R (R Z5221 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z6016,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3359,(R (R Z6900 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,Z7328,(R u65 Z127 65)⟩,⟨Z1196,Z4548,Z1196,Z1196⟩,⟨Z1996,(R (R Z5301 u15 15) u79 79),Z1996,Z1996⟩,⟨Z2803,(R (R Z6231 u64 64) u128 128),Z2803,Z2803⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3830,(R (R Z7707 u40 40) u118 118),(R (R Z379 u16 16) u40 40)⟩,⟨Z1360,(R Z4761 u72 72),Z1360,Z1360⟩,⟨(R u108 Z2269 108),Z5580,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2984,(R (R Z6489 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z696,Z4152,Z696,Z696⟩,⟨(R u93 Z1496 93),(R (R Z5058 u15 15) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2385 45),Z5807,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3100 u128 128),(R Z6676 u118 118),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z4252 u15 15) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1788,(R (R Z5237 u15 15) u79 79),Z1788,Z1788⟩,⟨(R u49 Z2589 49),Z6062,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3433,Z7050,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R (R Z7127 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),Z4384,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1849 108),(R (R Z5257 u15 15) u79 79),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2652 u20 20),Z6124,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z244,Z3707,(R (R (R Z7376 u40 40) u64 64) u128 128),Z244⟩,⟨(R u84 Z1232 84),Z4614,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z2121 109),Z5442,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,Z6350,Z2841,Z2841⟩⟩,⟨⟨Z492,Z3876,(R (R (R Z7762 u64 64) u118 118) u128 128),Z492⟩,⟨Z1408,(R (R Z4805 u72 72) u103 103),Z1408,Z1408⟩,⟨(R u45 Z2303 45),Z5638,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3011,Z6536,Z3011,Z3011⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4201 u15 15) u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1566 29),Z5120,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2493 49),Z5902,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3211,Z6766,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,Z7185,(R u1 Z44 1)⟩,⟨(R Z1142 u94 94),Z4442,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1871,(R (R Z5273 u15 15) u79 79),Z1871,Z1871⟩,⟨(R u49 Z2682 49),(R (R Z6166 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z290,Z3759,(R (R Z7607 u40 40) u118 118),Z290⟩,⟨(R u93 Z1287 93),Z4667,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2166 108),Z5492,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2893,Z6410,Z2893,Z2893⟩⟩,⟨⟨(R Z538 u15 15),(R Z3990 u72 72),(R (R Z7808 u40 40) u118 118),(R Z538 u15 15)⟩,⟨(R u84 Z1441 84),(R (R Z4841 u72 72) u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2324 109),Z5697,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3042,(R Z6570 u40 40),Z3042,Z3042⟩⟩,⟨⟨Z954,(R (R Z4220 u15 15) u79 79),Z954,Z954⟩,⟨(R u80 Z1640 80),(R (R Z5209 u15 15) u79 79),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2518 113),Z5989,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3325,(R Z6857 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R Z7266 u40 40),(R u1 Z92 1)⟩,⟨Z1172,Z4494,Z1172,Z1172⟩,⟨Z1954,(R (R (R Z5289 u15 15) u79 79) u103 103),Z1954,Z1954⟩,⟨Z2754,(R Z6202 u40 40),Z2754,Z2754⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3800,(R (R Z7677 u64 64) u128 128),(R (R Z349 u72 72) u103 103)⟩,⟨Z1335,Z4722,Z1335,Z1335⟩,⟨(R Z2214 u44 44),Z5542,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2958,Z6454,Z2958,Z2958⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4048 u72 72),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1474 29),(R Z4874 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),Z5751,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3076 u44 44),(R Z6620 u40 40),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4239 u15 15) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1736,(R (R Z5225 u15 15) u79 79),Z1736,Z1736⟩,⟨(R u113 Z2556 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3373,(R Z6963 u40 40),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,Z3651,Z7339,Z139⟩,⟨Z1201,Z4564,Z1201,Z1201⟩,⟨(R Z2001 u40 40),(R (R Z5305 u15 15) u79 79),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2807,Z6244,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R (R (R Z7711 u40 40) u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1370,(R (R (R Z4771 u15 15) u72 72) u79 79),Z1370,Z1370⟩,⟨(R u108 Z2274 108),Z5585,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2988,Z6496,Z2988,Z2988⟩⟩,⟨⟨(R Z722 u94 94),Z4162,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1501 29),(R (R Z5062 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R Z5824 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6692,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u84 Z1033 84),Z4322,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1813 u103 103),(R (R Z5241 u15 15) u79 79),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),(R Z6070 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3451,Z7056,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3458,Z7091,(R u1 Z8 1)⟩,⟨(R u84 Z1038 84),Z4336,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1821,(R (R Z5246 u15 15) u79 79),Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z6090,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3660,Z7351,(R Z164 u20 20)⟩,⟨Z1210,Z4578,Z1210,Z1210⟩,⟨Z2073,(R (R Z5310 u15 15) u79 79),Z2073,Z2073⟩,⟨Z2820,Z6260,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z452 65),Z3858,(R (R Z7732 u64 64) u128 128),(R u65 Z452 65)⟩,⟨Z1383,(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),Z1383,Z1383⟩,⟨(R u108 Z2285 108),Z5601,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2994,(R Z6516 u118 118),Z2994,Z2994⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4180,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1506 29),(R (R Z5067 u15 15) u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z5837 u103 103),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6708 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3533,(R (R Z7147 u40 40) u118 118),(R u65 Z31 65)⟩,⟨Z1107,Z4408,Z1107,Z1107⟩,⟨Z1854,(R (R Z5262 u15 15) u79 79),Z1854,Z1854⟩,⟨(R u84 Z2663 84),Z6136,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z259,Z3716,(R (R Z7530 u64 64) u128 128),Z259⟩,⟨Z1242,(R Z4628 u103 103),Z1242,Z1242⟩,⟨Z2144,Z5461,Z2144,Z2144⟩,⟨(R (R Z2864 u40 40) u64 64),Z6366,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R Z506 u76 76),Z3881,(R Z7774 u40 40),(R Z506 u76 76)⟩,⟨Z1413,(R Z4816 u72 72),Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z5657,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3023,(R Z6550 u118 118),Z3023,Z3023⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4207 u15 15) u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1590 93),Z5133,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z5942,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3237,Z6809,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R (R Z7226 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1148,Z4460,Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R (R Z5278 u15 15) u79 79),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2731 u118 118),Z6178,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R Z295 u72 72),Z3764,(R Z7635 u40 40),(R Z295 u72 72)⟩,⟨Z1307,Z4688,Z1307,Z1307⟩,⟨(R u108 Z2178 108),Z5511,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2928 113),Z6428,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4002 u72 72),(R (R (R Z7817 u40 40) u64 64) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨(R u84 Z1450 84),(R (R Z4851 u72 72) u103 103),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2330 45),Z5704,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3047,(R Z6584 u118 118),Z3047,Z3047⟩⟩,⟨⟨Z962,(R (R Z4227 u15 15) u79 79),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5214 u15 15) u79 79) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z5996,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,(R (R (R Z6862 u40 40) u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R (R Z7282 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1184,Z4506,Z1184,Z1184⟩,⟨(R Z1971 u118 118),(R (R Z5294 u15 15) u79 79),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2787,Z6218,Z2787,Z2787⟩⟩,⟨⟨Z356,Z3813,Z7688,Z356⟩,⟨Z1349,Z4731,Z1349,Z1349⟩,⟨(R u108 Z2220 108),(R Z5561 u103 103),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2965,Z6472,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4132,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R Z4886 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),Z5778,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3082,(R (R (R Z6628 u40 40) u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4244 u15 15) u79 79),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1759,(R (R Z5230 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u49 Z2576 49),Z6040,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3397,(R Z6993 u40 40),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R Z7110 u40 40),(R u65 Z19 65)⟩,⟨Z1042,Z4356,Z1042,Z1042⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R (R Z5250 u15 15) u79 79) u103 103),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2626,(R (R Z6100 u64 64) u128 128),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3677,(R (R Z7361 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1217,Z4584,Z1217,Z1217⟩,⟨(R (R Z2081 u72 72) u103 103),Z5421,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2834 u103 103),Z6278,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z470 12),Z3863,(R Z7742 u40 40),(R u12 Z470 12)⟩,⟨Z1394,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1394,Z1394⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5610,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z2998,Z6524,Z2998,Z2998⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4188,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1510 29),(R (R Z5072 u15 15) u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z5857,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨(R Z3181 u64 64),(R (R Z6730 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,(R (R (R Z7151 u40 40) u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1117,Z4418,Z1117,Z1117⟩,⟨(R u108 Z1858 108),(R (R Z5266 u15 15) u79 79),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u84 Z2669 84),Z6148,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z267,Z3722,(R (R Z7565 u64 64) u128 128),Z267⟩,⟨(R u29 Z1255 29),(R Z4646 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,Z5474,Z2156,Z2156⟩,⟨Z2876,Z6392,Z2876,Z2876⟩⟩,⟨⟨(R Z511 u76 76),Z3885,(R (R Z7795 u64 64) u128 128),(R Z511 u76 76)⟩,⟨Z1420,(R Z4829 u72 72),Z1420,Z1420⟩,⟨(R u109 Z2317 109),Z5668,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3031,Z6558,Z3031,Z3031⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4211 u15 15) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1627 u16 16),(R Z5167 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2511 113),Z5958,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3260 u128 128),(R (R Z6828 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R (R Z7247 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1157,Z4468,Z1157,Z1157⟩,⟨Z1930,(R (R Z5282 u15 15) u79 79),Z1930,Z1930⟩,⟨Z2743,Z6188,Z2743,Z2743⟩⟩,⟨⟨(R Z299 u72 72),Z3771,(R Z7644 u40 40),(R Z299 u72 72)⟩,⟨Z1322,Z4710,Z1322,Z1322⟩,⟨Z2203,(R Z5524 u103 103),Z2203,Z2203⟩,⟨Z2942,Z6436,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z567 12),(R Z4023 u72 72),(R (R Z7842 u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R Z1462 u76 76),(R Z4858 u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2334 45),(R Z5731 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3051,(R (R Z6598 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4232 u15 15) u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5218 u15 15) u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6010 u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3352,(R (R Z6883 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R (R Z7292 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1192,Z4520,Z1192,Z1192⟩,⟨(R Z1975 u118 118),(R (R Z5298 u15 15) u79 79),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2797,Z6228,Z2797,Z2797⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3826,(R Z7697 u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1356 u94 94),(R Z4755 u72 72),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2225 108),Z5576,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2976,Z6480,Z2976,Z2976⟩⟩,⟨⟨(R Z693 u16 16),Z4146,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1493 93),(R Z4901 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z5800,Z2382,Z2382⟩,⟨Z3093,(R (R Z6670 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4248 u15 15) u79 79),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1763,(R (R Z5234 u15 15) u79 79),Z1763,Z1763⟩,⟨(R u49 Z2586 49),Z6054,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3417,(R Z7012 u40 40),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7120 u40 40),(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z4374,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1846 108),(R (R Z5254 u15 15) u79 79),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2645,Z6118,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z227 65),Z3683,(R (R Z7372 u40 40) u118 118),(R u65 Z227 65)⟩,⟨(R u84 Z1228 84),Z4606,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2110 109),Z5434,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2838 u103 103),(R (R Z6289 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z478,Z3873,(R Z7746 u40 40),Z478⟩,⟨Z1403,(R Z4800 u72 72),Z1403,Z1403⟩,⟨(R u45 Z2299 45),(R Z5625 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3005,(R (R Z6532 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4198 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),Z5117,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5878,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z6747 u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R (R Z7171 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1122,Z4432,Z1122,Z1122⟩,⟨(R u108 Z1862 108),(R (R Z5270 u15 15) u79 79),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u84 Z2673 84),Z6160,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z281,Z3741,(R Z7589 u40 40),Z281⟩,⟨Z1278,Z4663,Z1278,Z1278⟩,⟨(R Z2160 u44 44),(R Z5484 u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z2890 u118 118) u128 128),Z6402,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨(R u12 Z520 12),(R (R (R Z3982 u15 15) u72 72) u79 79),(R Z7805 u40 40),(R u12 Z520 12)⟩,⟨(R u12 Z1429 12),(R Z4836 u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2321 109),Z5688,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3037,(R (R Z6566 u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨Z934,(R (R Z4216 u15 15) u79 79),Z934,Z934⟩,⟨(R (R Z1631 u16 16) u64 64),Z5186,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z5974,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3318,(R (R Z6847 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3596,(R (R Z7256 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1169,(R Z4483 u103 103),Z1169,Z1169⟩,⟨(R Z1946 u40 40),(R (R (R Z5286 u15 15) u79 79) u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2749,Z6196,Z2749,Z2749⟩⟩,⟨⟨(R Z321 u15 15),Z3794,(R (R Z7662 u40 40) u118 118),(R Z321 u15 15)⟩,⟨Z1329,Z4716,Z1329,Z1329⟩,⟨(R Z2210 u44 44),Z5529,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2952,(R (R Z6446 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4039 u72 72),(R (R Z7852 u64 64) u128 128),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1471 29),(R Z4866 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2338 45),Z5742,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3061,(R Z6614 u40 40),Z3061,Z3061⟩⟩,⟨⟨Z980,(R (R Z4236 u15 15) u79 79),Z980,Z980⟩,⟨Z1723,(R (R Z5222 u15 15) u79 79),Z1723,Z1723⟩,⟨(R u113 Z2550 113),Z6020,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3361,Z6907,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R (R Z7331 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1197,Z4550,Z1197,Z1197⟩,⟨(R Z1998 u40 40),(R (R Z5302 u15 15) u79 79),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2804,(R (R Z6232 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z408 1),Z3832,(R Z7708 u40 40),(R u1 Z408 1)⟩,⟨Z1364,(R Z4766 u72 72),Z1364,Z1364⟩,⟨(R u108 Z2270 108),Z5581,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2985,(R (R Z6490 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R u80 Z708 80),Z4155,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1497 93),(R (R Z5059 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),Z5809,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3105,(R Z6680 u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u84 Z1030 84),Z4314,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1789,(R (R Z5238 u15 15) u79 79),Z1789,Z1789⟩,⟨(R u49 Z2590 49),Z6064,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3434,Z7051,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,Z7134,(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),Z4388,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1850,(R (R Z5258 u15 15) u79 79),Z1850,Z1850⟩,⟨(R Z2653 u20 20),Z6128,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z247,Z3708,(R (R Z7387 u64 64) u128 128),Z247⟩,⟨(R u84 Z1234 84),Z4615,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 Z2122 109),Z5443,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2844,Z6354,Z2844,Z2844⟩⟩,⟨⟨Z495,Z3877,(R Z7770 u40 40),Z495⟩,⟨Z1409,(R Z4806 u72 72),Z1409,Z1409⟩,⟨(R u45 Z2305 45),Z5644,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3012,(R Z6538 u40 40),Z3012,Z3012⟩⟩,⟨⟨(R Z905 u20 20),(R (R Z4202 u15 15) u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1568 29),Z5122,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2499 49),Z5906,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3232 u64 64),Z6770,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R (R Z7187 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R (R Z1143 u94 94) u118 118),Z4444,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨(R u45 Z1873 45),(R (R Z5274 u15 15) u79 79),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2705,(R (R Z6167 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨Z291,Z3760,(R (R (R Z7611 u40 40) u64 64) u128 128),Z291⟩,⟨(R u93 Z1292 93),Z4668,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2172,Z5499,Z2172,Z2172⟩,⟨(R u49 Z2895 49),Z6412,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,(R Z3991 u72 72),(R (R (R (R Z7811 u40 40) u64 64) u118 118) u128 128),Z554⟩,⟨Z1443,(R Z4842 u72 72),Z1443,Z1443⟩,⟨(R u109 Z2325 109),Z5699,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3043,(R Z6572 u40 40),Z3043,Z3043⟩⟩,⟨⟨(R Z957 u20 20),(R (R (R Z4222 u15 15) u79 79) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u80 Z1649 80),(R (R Z5210 u15 15) u79 79),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2519 113),Z5990,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3328,(R (R Z6858 u40 40) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R (R Z7267 u40 40) u118 118),(R u1 Z100 1)⟩,⟨Z1173,Z4498,Z1173,Z1173⟩,⟨Z1957,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1957,Z1957⟩,⟨Z2755,(R Z6204 u40 40),Z2755,Z2755⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3803,(R (R (R Z7681 u64 64) u118 118) u128 128),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1336,Z4723,Z1336,Z1336⟩,⟨Z2215,Z5547,Z2215,Z2215⟩,⟨Z2959,Z6456,Z2959,Z2959⟩⟩,⟨⟨Z618,(R (R Z4122 u15 15) u79 79),Z618,Z618⟩,⟨(R u29 Z1475 29),(R (R Z4876 u72 72) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2358 109),Z5752,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6622 u40 40),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4240 u15 15) u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1737,(R (R Z5226 u15 15) u79 79),Z1737,Z1737⟩,⟨(R u113 Z2557 113),Z6030,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3375,(R (R Z6970 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3652,Z7341,Z141⟩,⟨Z1203,Z4568,Z1203,Z1203⟩,⟨(R Z2002 u40 40),(R (R Z5306 u15 15) u79 79),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2810,Z6248,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z440 65),Z3849,(R (R Z7722 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1374,(R (R (R Z4772 u15 15) u72 72) u79 79),Z1374,Z1374⟩,⟨(R u108 Z2276 108),Z5587,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2989,Z6498,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z819 80),Z4163,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1502 29),(R (R Z5063 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),(R Z5827 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6696,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z1034 84),Z4326,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1814 u103 103),(R (R Z5242 u15 15) u79 79),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),Z6078,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3452,(R Z7060 u40 40),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3488,Z7096,(R u1 Z11 1)⟩,⟨(R u84 Z1039 84),(R Z4338 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1822,(R (R Z5247 u15 15) u79 79),Z1822,Z1822⟩,⟨(R u113 Z2615 113),Z6094,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3671,(R (R Z7352 u64 64) u128 128),(R u84 Z177 84)⟩,⟨Z1211,Z4579,Z1211,Z1211⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5311 u15 15) u79 79),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2822,(R Z6264 u40 40),Z2822,Z2822⟩⟩,⟨⟨Z455,Z3859,(R Z7733 u40 40),Z455⟩,⟨Z1388,(R (R (R Z4777 u15 15) u72 72) u79 79),Z1388,Z1388⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5605,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2995,Z6518,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4183,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1507 29),(R (R Z5069 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z5845,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3158,(R (R Z6712 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,(R Z7148 u40 40),(R u65 Z32 65)⟩,⟨Z1108,Z4411,Z1108,Z1108⟩,⟨(R u108 Z1855 108),(R (R Z5263 u15 15) u79 79),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u84 Z2664 84),(R Z6138 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z261,Z3718,(R (R Z7538 u64 64) u128 128),Z261⟩,⟨(R u84 Z1245 84),(R Z4636 u103 103),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2145,Z5464,Z2145,Z2145⟩,⟨(R (R Z2865 u40 40) u64 64),Z6368,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z507 u76 76),Z3882,(R (R (R Z7775 u40 40) u64 64) u128 128),(R Z507 u76 76)⟩,⟨(R u12 Z1416 12),(R (R Z4818 u72 72) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2314 109),Z5660,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3026,(R Z6552 u118 118),Z3026,Z3026⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4208 u15 15) u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1592 93),Z5150,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2508 113),(R (R Z5950 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3254,(R Z6810 u40 40),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R Z7230 u40 40),(R u65 Z66 65)⟩,⟨Z1149,Z4462,Z1149,Z1149⟩,⟨(R u109 Z1906 109),(R (R Z5279 u15 15) u79 79),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2736,Z6180,Z2736,Z2736⟩⟩,⟨⟨(R Z296 u72 72),Z3765,Z7640,(R Z296 u72 72)⟩,⟨Z1309,Z4697,Z1309,Z1309⟩,⟨Z2182,Z5516,Z2182,Z2182⟩,⟨(R u113 Z2933 113),(R Z6430 u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4006 u72 72),(R (R (R Z7836 u64 64) u118 118) u128 128),(R Z562 u76 76)⟩,⟨Z1452,(R Z4852 u72 72),Z1452,Z1452⟩,⟨(R u45 Z2331 45),Z5713,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3048,Z6588,Z3048,Z3048⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4228 u15 15) u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5215 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),(R Z5997 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3339,(R (R Z6873 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R (R (R Z7286 u64 64) u118 118) u128 128),(R u65 Z115 65)⟩,⟨Z1187,Z4508,Z1187,Z1187⟩,⟨Z1972,(R (R Z5295 u15 15) u79 79),Z1972,Z1972⟩,⟨Z2794,Z6220,Z2794,Z2794⟩⟩,⟨⟨Z359,Z3816,(R Z7689 u40 40),Z359⟩,⟨Z1353,Z4732,Z1353,Z1353⟩,⟨(R u108 Z2222 108),(R Z5563 u103 103),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2968,(R Z6474 u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4136,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),(R Z4887 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),Z5787,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u108 Z3086 108),(R Z6654 u118 118),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4245 u15 15) u79 79),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1760,(R (R Z5231 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u49 Z2577 49),Z6046,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3399,(R Z7001 u40 40),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,Z7114,(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z4362,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1842 u44 44),(R (R Z5251 u15 15) u79 79),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2628,Z6104,Z2628,Z2628⟩⟩,⟨⟨Z218,Z3679,(R Z7362 u40 40),Z218⟩,⟨Z1221,Z4586,Z1221,Z1221⟩,⟨(R Z2082 u72 72),Z5422,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2835,Z6280,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z471 12),Z3864,(R (R Z7743 u40 40) u118 118),(R u12 Z471 12)⟩,⟨Z1395,(R (R (R Z4781 u15 15) u72 72) u79 79),Z1395,Z1395⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5612,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z2999,Z6528,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4194 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1526,Z5089,Z1526,Z1526⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z5859,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨(R Z3182 u64 64),(R Z6740 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,(R (R Z7162 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1118,Z4420,Z1118,Z1118⟩,⟨(R u108 Z1859 108),(R (R Z5267 u15 15) u79 79),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u84 Z2670 84),(R Z6150 u118 118),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z268,Z3733,(R (R Z7566 u64 64) u128 128),Z268⟩,⟨(R u29 Z1260 29),(R Z4648 u103 103),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2157 u44 44),Z5476,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2887 u118 118) u128 128),(R (R Z6397 u64 64) u128 128),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z512,Z3886,(R (R Z7796 u64 64) u128 128),Z512⟩,⟨(R u12 Z1423 12),(R (R Z4830 u72 72) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2318 109),Z5669,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3032,Z6560,Z3032,Z3032⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4212 u15 15) u79 79),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1628 u64 64),Z5175,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2512 113),Z5962,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3261 u128 128),(R Z6831 u40 40),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,Z7248,(R u65 Z70 65)⟩,⟨Z1158,Z4470,Z1158,Z1158⟩,⟨Z1931,(R (R Z5283 u15 15) u79 79),Z1931,Z1931⟩,⟨Z2745,Z6190,Z2745,Z2745⟩⟩,⟨⟨Z300,Z3773,(R Z7652 u40 40),Z300⟩,⟨Z1323,Z4711,Z1323,Z1323⟩,⟨Z2204,Z5526,Z2204,Z2204⟩,⟨Z2946,Z6440,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z568 12),(R Z4030 u72 72),(R (R (R Z7847 u64 64) u118 118) u128 128),(R u12 Z568 12)⟩,⟨(R u29 Z1468 29),(R Z4859 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),Z5735,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3052,(R (R Z6600 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4233 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5219 u15 15) u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6012 u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3353,(R Z6893 u40 40),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,Z7320,(R u65 Z125 65)⟩,⟨Z1193,Z4538,Z1193,Z1193⟩,⟨(R Z1976 u118 118),(R (R Z5299 u15 15) u79 79),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2801,(R (R Z6229 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3827,(R (R Z7704 u64 64) u128 128),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1358 u94 94),(R Z4756 u72 72),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2235,Z5577,Z2235,Z2235⟩,⟨Z2978,Z6484,Z2978,Z2978⟩⟩,⟨⟨(R Z694 u16 16),Z4148,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),(R Z4902 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z5804,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u108 Z3094 108),(R (R Z6672 u64 64) u128 128),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4250 u15 15) u79 79),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1765,(R (R Z5235 u15 15) u79 79),Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6058,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3424,(R Z7013 u40 40),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,Z7125,(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),Z4378,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,(R (R Z5255 u15 15) u79 79),Z1847,Z1847⟩,⟨(R Z2650 u20 20),Z6120,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,(R Z7374 u40 40),(R u65 Z233 65)⟩,⟨Z1229,Z4608,Z1229,Z1229⟩,⟨(R u109 Z2115 109),Z5439,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2839 u103 103),(R (R Z6290 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z484,Z3874,(R (R (R Z7747 u40 40) u64 64) u128 128),Z484⟩,⟨Z1406,(R Z4803 u72 72),Z1406,Z1406⟩,⟨(R u45 Z2301 45),Z5633,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3006,Z6533,Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4199 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),Z5118,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),Z5886,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R (R Z3208 u94 94) u118 118) u128 128),(R Z6756 u40 40),(R (R (R Z3208 u94 94) u118 118) u128 128),(R (R (R Z3208 u94 94) u118 118) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,(R (R Z7172 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1127,Z4434,Z1127,Z1127⟩,⟨(R u108 Z1864 108),(R (R Z5271 u15 15) u79 79),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u84 Z2674 84),Z6164,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z282,Z3756,(R Z7597 u40 40),Z282⟩,⟨(R u93 Z1281 93),Z4664,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2162 u44 44),(R Z5486 u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2891 u128 128),Z6404,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u12 Z521 12),(R (R (R Z3983 u15 15) u72 72) u79 79),(R Z7806 u40 40),(R u12 Z521 12)⟩,⟨(R u12 Z1432 12),(R Z4837 u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2322 109),Z5694,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3038,(R (R Z6567 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨Z936,(R (R Z4218 u15 15) u79 79),Z936,Z936⟩,⟨(R (R Z1632 u16 16) u64 64),Z5190,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z5980,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3319,(R Z6848 u40 40),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3602,(R Z7257 u40 40),(R u1 Z90 1)⟩,⟨Z1170,Z4486,Z1170,Z1170⟩,⟨(R Z1948 u40 40),(R (R (R Z5287 u15 15) u79 79) u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2750,Z6198,Z2750,Z2750⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3797,(R Z7663 u40 40),(R (R Z347 u72 72) u79 79)⟩,⟨Z1330,Z4718,Z1330,Z1330⟩,⟨(R Z2211 u44 44),Z5531,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2953,(R (R Z6448 u64 64) u128 128),Z2953,Z2953⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4043 u72 72),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1472 29),(R Z4869 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2339 45),Z5747,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3067,(R Z6616 u40 40),Z3067,Z3067⟩⟩,⟨⟨Z988,(R (R Z4237 u15 15) u79 79),Z988,Z988⟩,⟨Z1726,(R (R Z5223 u15 15) u79 79),Z1726,Z1726⟩,⟨(R u113 Z2551 113),Z6024,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3363,(R Z6909 u40 40),Z3363,Z3363⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,Z7332,(R u65 Z129 65)⟩,⟨Z1198,Z4556,Z1198,Z1198⟩,⟨(R Z1999 u40 40),(R (R Z5303 u15 15) u79 79),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2805,Z6238,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z414 1),Z3835,(R Z7709 u40 40),(R u1 Z414 1)⟩,⟨Z1368,(R (R (R Z4769 u15 15) u72 72) u79 79),Z1368,Z1368⟩,⟨(R u108 Z2271 108),Z5582,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2986,(R (R Z6492 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u80 Z710 80),Z4156,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1498 93),(R (R Z5060 u15 15) u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2394 45),(R Z5821 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z6686 u64 64) u118 118) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1031 84),Z4316,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1791,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1791,Z1791⟩,⟨(R u49 Z2591 49),Z6066,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3437,(R (R Z7052 u64 64) u128 128),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,(R (R Z7136 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1091,(R Z4392 u103 103),Z1091,Z1091⟩,⟨Z1851,(R (R Z5259 u15 15) u79 79),Z1851,Z1851⟩,⟨(R Z2654 u20 20),Z6130,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z249,Z3710,(R (R Z7394 u64 64) u128 128),Z249⟩,⟨Z1236,Z4616,Z1236,Z1236⟩,⟨(R u109 Z2128 109),Z5445,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2847,Z6358,Z2847,Z2847⟩⟩,⟨⟨Z502,Z3878,(R (R Z7771 u40 40) u118 118),Z502⟩,⟨Z1410,(R Z4809 u72 72),Z1410,Z1410⟩,⟨(R u45 Z2306 45),Z5645,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3016,(R Z6540 u40 40),Z3016,Z3016⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4203 u15 15) u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1580 93),Z5124,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2500 49),Z5910,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3233 u64 64),(R Z6771 u40 40),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R (R Z7214 u64 64) u128 128),(R u65 Z62 65)⟩,⟨(R (R Z1145 u94 94) u118 118),Z4448,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨(R u45 Z1879 45),(R (R Z5275 u15 15) u79 79),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2719 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z292,Z3761,(R (R Z7622 u64 64) u128 128),Z292⟩,⟨(R u93 Z1293 93),Z4670,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2175 108),Z5501,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2916,Z6414,Z2916,Z2916⟩⟩,⟨⟨Z558,(R Z3992 u72 72),(R Z7812 u40 40),Z558⟩,⟨(R u84 Z1444 84),(R Z4846 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2326 109),Z5700,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3044,Z6578,Z3044,Z3044⟩⟩,⟨⟨(R Z958 u20 20),(R (R (R Z4223 u15 15) u79 79) u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5211 u15 15) u79 79),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u113 Z2521 113),Z5992,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3331,(R Z6859 u40 40),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R Z7270 u40 40),(R u1 Z101 1)⟩,⟨Z1175,Z4502,Z1175,Z1175⟩,⟨Z1961,(R (R (R Z5291 u15 15) u79 79) u103 103),Z1961,Z1961⟩,⟨Z2756,Z6210,Z2756,Z2756⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3808,(R (R Z7684 u64 64) u128 128),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1341,Z4724,Z1341,Z1341⟩,⟨(R u108 Z2217 108),Z5549,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2962,Z6460,Z2962,Z2962⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4123 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1476 29),(R (R Z4879 u72 72) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2359 109),Z5754,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z6624 u40 40),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4241 u15 15) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1749,(R (R (R Z5227 u15 15) u79 79) u103 103),Z1749,Z1749⟩,⟨(R u113 Z2558 113),Z6034,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3385,(R Z6974 u40 40),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3653,(R (R Z7342 u64 64) u128 128),(R u12 Z146 12)⟩,⟨Z1204,Z4575,Z1204,Z1204⟩,⟨Z2067,(R (R Z5307 u15 15) u79 79),Z2067,Z2067⟩,⟨Z2815,Z6252,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R (R (R Z7726 u64 64) u118 118) u128 128),(R u65 Z441 65)⟩,⟨Z1375,(R (R (R Z4773 u15 15) u72 72) u79 79),Z1375,Z1375⟩,⟨(R u108 Z2279 108),Z5592,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2991,Z6500,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4164,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1503 29),(R (R Z5064 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2420 109),(R Z5832 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6700 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z1035 84),Z4330,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1815,(R (R Z5243 u15 15) u79 79),Z1815,Z1815⟩,⟨(R u113 Z2605 113),(R Z6082 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3454,Z7064,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R Z7099 u40 40),(R u1 Z16 1)⟩,⟨(R u84 Z1040 84),(R Z4340 u103 103),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1828,(R (R Z5248 u15 15) u79 79),Z1828,Z1828⟩,⟨(R u113 Z2616 113),Z6096,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3672,(R Z7354 u40 40),(R u84 Z183 84)⟩,⟨Z1215,Z4580,Z1215,Z1215⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5312 u15 15) u79 79),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2828,Z6272,Z2828,Z2828⟩⟩,⟨⟨Z459,Z3860,Z7735,Z459⟩,⟨Z1390,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1390,Z1390⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5606,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z2996,Z6520,Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4184,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),(R (R Z5070 u15 15) u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5847,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3179 u64 64),(R Z6723 u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z7149 u40 40),(R u65 Z34 65)⟩,⟨Z1111,Z4414,Z1111,Z1111⟩,⟨Z1856,(R (R Z5264 u15 15) u79 79),Z1856,Z1856⟩,⟨Z2665,(R Z6140 u40 40),Z2665,Z2665⟩⟩,⟨⟨Z262,Z3719,(R (R (R Z7545 u40 40) u64 64) u128 128),Z262⟩,⟨(R Z1251 u72 72),(R Z4643 u103 103),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2153,Z5468,Z2153,Z2153⟩,⟨(R (R Z2866 u40 40) u64 64),Z6378,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z508 u76 76),Z3883,(R (R Z7786 u64 64) u128 128),(R Z508 u76 76)⟩,⟨Z1417,(R Z4821 u72 72),Z1417,Z1417⟩,⟨(R u109 Z2315 109),Z5662,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3028,Z6554,Z3028,Z3028⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4209 u15 15) u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1594 93),Z5158,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z5954,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3258 u128 128),(R (R Z6817 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R Z7240 u40 40),(R u65 Z67 65)⟩,⟨Z1154,Z4464,Z1154,Z1154⟩,⟨(R Z1920 u103 103),(R (R Z5280 u15 15) u79 79),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2738,Z6182,Z2738,Z2738⟩⟩,⟨⟨(R Z297 u72 72),Z3767,Z7641,(R Z297 u72 72)⟩,⟨Z1316,Z4704,Z1316,Z1316⟩,⟨Z2187,Z5521,Z2187,Z2187⟩,⟨(R u113 Z2934 113),(R Z6432 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4012 u72 72),Z7837,(R (R Z563 u76 76) u79 79)⟩,⟨(R u84 Z1454 84),(R Z4856 u72 72),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2332 45),Z5714,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3049,Z6592,Z3049,Z3049⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4230 u15 15) u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5216 u15 15) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),(R Z5998 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3341,(R (R (R Z6877 u64 64) u118 118) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,Z7290,(R u65 Z116 65)⟩,⟨Z1190,Z4510,Z1190,Z1190⟩,⟨(R Z1973 u118 118),(R (R Z5296 u15 15) u79 79),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2795,Z6222,Z2795,Z2795⟩⟩,⟨⟨Z365,Z3821,Z7695,Z365⟩,⟨(R Z1354 u94 94),(R (R (R Z4751 u15 15) u72 72) u79 79),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2223 108),Z5570,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2970,(R Z6476 u118 118),Z2970,Z2970⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4140,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),(R Z4888 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),Z5788,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u108 Z3088 108),Z6660,(R u108 Z3088 108),(R u108 Z3088 108)⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4246 u15 15) u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1761,(R (R Z5232 u15 15) u79 79),Z1761,Z1761⟩,⟨(R u49 Z2578 49),Z6050,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3401,(R Z7010 u40 40),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R (R Z7117 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u29 Z1050 29),Z4364,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5252 u15 15) u79 79),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2633,Z6108,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z221 65),Z3680,(R (R Z7369 u64 64) u128 128),(R u65 Z221 65)⟩,⟨(R Z1223 u20 20),Z4588,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u45 Z2084 45),Z5427,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2836 u103 103),Z6284,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z472 12),Z3866,(R Z7744 u40 40),(R u12 Z472 12)⟩,⟨Z1396,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1396,Z1396⟩,⟨(R u45 Z2297 45),Z5614,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3002,(R (R Z6529 u64 64) u128 128),Z3002,Z3002⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4195 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,Z5093,Z1553,Z1553⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5869,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3183,Z6745,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3543,(R (R (R Z7166 u64 64) u118 118) u128 128),(R u1 Z38 1)⟩,⟨Z1119,Z4422,Z1119,Z1119⟩,⟨Z1860,(R (R Z5268 u15 15) u79 79),Z1860,Z1860⟩,⟨Z2671,Z6154,Z2671,Z2671⟩⟩,⟨⟨Z270,Z3735,Z7567,Z270⟩,⟨(R u29 Z1261 29),Z4659,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2158 u44 44),Z5478,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2888 u118 118) u128 128),(R (R Z6398 u64 64) u128 128),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨(R u12 Z515 12),(R Z3979 u72 72),(R (R Z7803 u40 40) u118 118),(R u12 Z515 12)⟩,⟨(R u12 Z1425 12),(R Z4831 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2319 109),Z5670,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3034,Z6564,Z3034,Z3034⟩⟩,⟨⟨Z926,(R (R Z4213 u15 15) u79 79),Z926,Z926⟩,⟨(R (R Z1629 u16 16) u64 64),Z5176,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),Z5964,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3263,(R (R Z6838 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3594,(R Z7249 u40 40),(R u65 Z71 65)⟩,⟨Z1161,Z4476,Z1161,Z1161⟩,⟨Z1943,(R (R Z5284 u15 15) u79 79),Z1943,Z1943⟩,⟨Z2747,Z6192,Z2747,Z2747⟩⟩,⟨⟨Z306,Z3774,(R (R Z7659 u64 64) u128 128),Z306⟩,⟨Z1327,Z4714,Z1327,Z1327⟩,⟨Z2208,Z5527,Z2208,Z2208⟩,⟨Z2947,Z6444,Z2947,Z2947⟩⟩,⟨⟨(R u12 Z573 12),(R Z4035 u72 72),(R (R (R Z7848 u64 64) u118 118) u128 128),(R u12 Z573 12)⟩,⟨(R u29 Z1469 29),(R Z4863 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2336 45),Z5736,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3054,(R Z6606 u40 40),Z3054,Z3054⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4234 u15 15) u79 79),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5220 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z6014,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3357,Z6898,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,Z7323,(R u65 Z126 65)⟩,⟨Z1195,Z4546,Z1195,Z1195⟩,⟨Z1989,(R (R Z5300 u15 15) u79 79),Z1989,Z1989⟩,⟨Z2802,(R (R Z6230 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3829,(R Z7706 u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R Z1359 u94 94),(R (R Z4760 u72 72) u103 103),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2241,Z5579,Z2241,Z2241⟩,⟨Z2982,Z6488,Z2982,Z2982⟩⟩,⟨⟨(R Z695 u16 16),Z4151,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),(R Z4903 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2384 45),Z5805,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u108 Z3098 108),(R Z6674 u118 118),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u84 Z1028 84),(R (R Z4251 u15 15) u79 79),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1770,(R (R Z5236 u15 15) u79 79),Z1770,Z1770⟩,⟨(R u49 Z2588 49),Z6060,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3432,(R (R (R Z7015 u40 40) u64 64) u128 128),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,Z7126,(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),Z4382,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,(R (R Z5256 u15 15) u79 79),Z1848,Z1848⟩,⟨(R Z2651 u20 20),Z6122,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3688,(R Z7375 u40 40),(R u65 Z239 65)⟩,⟨Z1231,Z4610,Z1231,Z1231⟩,⟨(R u109 Z2116 109),Z5441,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2840,(R (R Z6292 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z491,Z3875,Z7757,Z491⟩,⟨Z1407,(R Z4804 u72 72),Z1407,Z1407⟩,⟨(R u45 Z2302 45),Z5636,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3009,Z6534,Z3009,Z3009⟩⟩,⟨⟨Z883,(R (R Z4200 u15 15) u79 79),Z883,Z883⟩,⟨(R u29 Z1564 29),(R Z5119 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),Z5890,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3209 u94 94) u118 118),(R (R Z6763 u64 64) u128 128),(R (R Z3209 u94 94) u118 118),(R (R Z3209 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,(R Z7180 u40 40),(R u1 Z43 1)⟩,⟨Z1133,Z4436,Z1133,Z1133⟩,⟨Z1867,(R (R Z5272 u15 15) u79 79),Z1867,Z1867⟩,⟨Z2675,(R (R Z6165 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z283,Z3758,(R (R Z7604 u64 64) u128 128),Z283⟩,⟨(R u93 Z1286 93),Z4666,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2164 108),Z5490,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z2892 u118 118) u128 128),Z6408,(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z3984 u15 15) u72 72) u79 79),(R (R (R Z7807 u40 40) u64 64) u128 128),(R u12 Z522 12)⟩,⟨Z1440,(R Z4838 u72 72),Z1440,Z1440⟩,⟨(R u109 Z2323 109),Z5696,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3041,(R (R Z6568 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨Z953,(R (R Z4219 u15 15) u79 79),Z953,Z953⟩,⟨(R u80 Z1638 80),(R (R Z5208 u15 15) u79 79),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2517 113),Z5988,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3320,(R (R Z6855 u64 64) u128 128),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R (R Z7264 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1171,Z4492,Z1171,Z1171⟩,⟨Z1951,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1951,Z1951⟩,⟨Z2752,Z6200,Z2752,Z2752⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3799,(R (R (R Z7666 u40 40) u64 64) u128 128),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1333,Z4720,Z1333,Z1333⟩,⟨(R Z2212 u44 44),Z5541,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2956,Z6452,Z2956,Z2956⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4044 u72 72),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1473 29),(R Z4872 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),Z5750,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3075 u44 44) u64 64),(R Z6618 u40 40),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4238 u15 15) u79 79),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1735,(R (R Z5224 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u113 Z2552 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3368,(R Z6927 u118 118),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R Z7335 u40 40),(R u65 Z130 65)⟩,⟨Z1199,Z4563,Z1199,Z1199⟩,⟨(R Z2000 u40 40),(R (R Z5304 u15 15) u79 79),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2806,Z6241,Z2806,Z2806⟩⟩,⟨⟨Z429,Z3843,(R Z7710 u40 40),Z429⟩,⟨Z1369,(R (R (R Z4770 u15 15) u72 72) u79 79),Z1369,Z1369⟩,⟨(R u108 Z2273 108),Z5583,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2987,Z6494,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z712 80),(R Z4160 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R Z5061 u15 15) u79 79),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u45 Z2396 45),(R Z5822 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z6688 u64 64) u118 118) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z1032 84),Z4319,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1812 u103 103),(R (R Z5240 u15 15) u79 79),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),Z6068,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3439,Z7055,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3528,(R Z7137 u40 40),(R u65 Z29 65)⟩,⟨Z1095,Z4394,Z1095,Z1095⟩,⟨(R u108 Z1852 108),(R (R (R Z5260 u15 15) u79 79) u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2659,Z6132,Z2659,Z2659⟩⟩,⟨⟨Z250,Z3712,(R (R Z7396 u64 64) u128 128),Z250⟩,⟨(R u84 Z1238 84),Z4618,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2133,Z5448,Z2133,Z2133⟩,⟨Z2853,Z6360,Z2853,Z2853⟩⟩,⟨⟨Z503,Z3879,(R Z7772 u40 40),Z503⟩,⟨Z1411,(R Z4810 u72 72),Z1411,Z1411⟩,⟨(R u45 Z2310 45),Z5652,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3018,Z6546,Z3018,Z3018⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4204 u15 15) u79 79),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1581 93),Z5125,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),(R Z5922 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3234 u64 64),Z6776,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,(R Z7219 u40 40),(R u65 Z63 65)⟩,⟨(R (R Z1146 u94 94) u118 118),Z4454,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨(R u45 Z1880 45),(R (R Z5276 u15 15) u79 79),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2720 113),Z6170,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z293,Z3762,(R (R Z7631 u64 64) u128 128),Z293⟩,⟨(R u93 Z1299 93),Z4671,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2176 108),Z5503,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2921 113),Z6416,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z3994 u72 72),(R (R (R Z7814 u40 40) u64 64) u128 128),(R (R Z559 u76 76) u79 79)⟩,⟨Z1446,(R Z4847 u72 72),Z1446,Z1446⟩,⟨(R u109 Z2328 109),Z5701,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3045,Z6580,Z3045,Z3045⟩⟩,⟨⟨(R Z959 u20 20),(R (R (R Z4224 u15 15) u79 79) u103 103),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1659,(R (R Z5212 u15 15) u79 79),Z1659,Z1659⟩,⟨Z2522,Z5993,Z2522,Z2522⟩,⟨Z3333,(R Z6860 u40 40),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R (R (R Z7271 u40 40) u64 64) u128 128),(R u1 Z102 1)⟩,⟨Z1178,Z4503,Z1178,Z1178⟩,⟨Z1963,(R (R Z5292 u15 15) u79 79),Z1963,Z1963⟩,⟨Z2757,Z6212,Z2757,Z2757⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3809,(R (R Z7686 u64 64) u128 128),(R (R Z352 u79 79) u103 103)⟩,⟨Z1347,Z4727,Z1347,Z1347⟩,⟨(R u108 Z2218 108),Z5550,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2963,(R Z6462 u40 40),Z2963,Z2963⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4124 u15 15) u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1477 29),(R (R Z4881 u72 72) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),(R Z5761 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3080,(R (R (R Z6625 u40 40) u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4242 u15 15) u79 79),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1750,(R (R Z5228 u15 15) u79 79),Z1750,Z1750⟩,⟨(R Z2574 u118 118),Z6036,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3393,(R (R Z6981 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3656,(R Z7345 u40 40),(R u12 Z152 12)⟩,⟨Z1205,Z4576,Z1205,Z1205⟩,⟨Z2068,(R (R Z5308 u15 15) u79 79),Z2068,Z2068⟩,⟨Z2817,Z6256,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z446 65),Z3855,(R (R Z7729 u64 64) u128 128),(R u65 Z446 65)⟩,⟨Z1380,(R (R (R Z4774 u15 15) u72 72) u79 79),Z1380,Z1380⟩,⟨(R u108 Z2280 108),Z5593,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2992,(R Z6504 u40 40),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4175,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z5065 u15 15) u79 79) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z5835 u103 103),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6704,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z1036 84),Z4332,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1817 u103 103),(R (R Z5244 u15 15) u79 79),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),Z6086,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3455,Z7065,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33188 ok33188)
