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
private def s14091 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 9372081032898448162936) (lf 548871) (lf 548871)) (lf 1135012671294636188) (lf 1957999) (lf 14362001475)) (node (node (lf 918828891447050372) (lf 9002758786880050085908) (lf 918828891447050372) (lf 918828891447050372)) (lf 13758980235) (lf 9372063017957968232630) (lf 16912449552)) (node (node (lf 15033958556) (lf 1071971073677705284) (lf 15033958556) (lf 15033958556)) (lf 16711950551) (lf 3309861) (lf 9150503880653881835548)) (node (lf 62126769446957) (lf 15906709733) (lf 3482023) (lf 138552156323916))) (node (node (node (lf 2483101701) (lf 101164197019656) (lf 2483101701) (lf 2483101701)) (lf 565315) (lf 62129722695729) (lf 918828892922937388)) (node (node (lf 1224988445433233416) (lf 9003056024455457079316) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 8707800064226900869260) (lf 1024123) (lf 1116991671687872528)) (node (node (lf 11208532105) (lf 15973613678) (lf 11208532105) (lf 11208532105)) (lf 8389402717) (lf 3350935) (lf 105564793733166)) (node (lf 64324987412517) (lf 16040927463) (lf 3383707) (lf 139652339056726))) (node (node (node (lf 4764803079) (lf 6789194529629104635916) (lf 4764803079) (lf 4764803079)) (lf 7822338331541218279556) (lf 66528305913909) (lf 1080980466318344259)) (node (node (lf 954862087519248530) (lf 9002803831672416895012) (lf 954862087519248530) (lf 954862087519248530)) (lf 14430134419) (lf 140204243271902) (lf 116553870327824)) (node (lf 1044931881714614408) (lf 8523604055) (lf 3457353) (lf 139650057355316)) (node (lf 1107986675685179542) (lf 132506789388489) (lf 774708756574732316) (lf 1080958476085739564))) (node (node (node (lf 4899086345) (lf 9002803819577788989454) (lf 4899086345) (lf 4899086345)) (lf 57729259970569) (lf 69826975031351) (lf 1116978477548142608)) (node (node (lf 153935386165256) (lf 127555160834096) (lf 153935386165256) (lf 153935386165256)) (lf 1761367) (lf 3277077) (lf 131951865233436)) (node (lf 1433647) (lf 1990885) (lf 3440987) (lf 123158187999296)) (node (lf 16711622837) (lf 68727060930605) (lf 11678277678) (lf 954862082686828596)))) (node (node (node (node (lf 1138821) (lf 114362497417243) (lf 1138821) (lf 1138821)) (lf 8523341879) (lf 69826438094895) (lf 16107462768)) (node (node (lf 43431850270727) (lf 936849887495389204) (lf 43431850270727) (lf 43431850270727)) (lf 12249124504285601153092) (lf 66528440393833) (lf 918828887084204048)) (node (node (lf 1368227) (lf 1044949476047650886) (lf 1368227) (lf 1368227)) (lf 136353804878024) (lf 3326247) (lf 9150548916650155622428)) (node (lf 12953460911) (lf 16443613413) (lf 3449251) (lf 16643981390))) (node (node (node (lf 2483200005) (lf 1044949471886901256) (lf 2483200005) (lf 2483200005)) (lf 1614019) (lf 132507192107185) (lf 1116987276527599660)) (node (node (lf 10134659219) (lf 135249863294996) (lf 10134659219) (lf 10134659219)) (lf 61028197523471) (lf 1711436586065756268) (lf 1116992771199516688)) (node (node (lf 15637733513) (lf 135255500439656) (lf 15637733513) (lf 15637733513)) (lf 6241820701) (lf 3473729) (lf 117659421818926)) (node (lf 11363716797751741530132) (lf 16040911047) (lf 3539327) (lf 139654620758136))) (node (node (node (lf 9597689991) (lf 936849886958518284) (lf 9597689991) (lf 9597689991)) (lf 1630279) (lf 139104664576213) (lf 1144030862041055299)) (node (node (lf 5838659591) (lf 135250937036836) (lf 5838659591) (lf 5838659591)) (lf 64327135043605) (lf 3219847) (lf 1117009263874179088)) (node (lf 3020251147) (lf 17114587351) (lf 3490125) (lf 12214452278)) (node (lf 66524279136309) (lf 16712081641) (lf 864780749122306076) (lf 7379508373079091216430))) (node (node (node (lf 109960357789828) (lf 936857583674245134) (lf 109960357789828) (lf 109960357789828)) (lf 110514274869385) (lf 140204444672231) (lf 11677319184)) (node (node (lf 1279038238836817932) (lf 936857586492817464) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 12618104422856248672326) (lf 3424537) (lf 9150359765465805717532)) (node (lf 91277957943850287122169870) (lf 1892515) (lf 3473761) (lf 112163608428616)) (node (lf 516139) (lf 139104396091627) (lf 12215148598) (lf 9298276005921082507318)))) (node (node (node (node (lf 1204359) (lf 936830095480487944) (lf 1204359) (lf 1204359)) (lf 1441187619047669808) (lf 132507192058031) (lf 16912449571)) (node (node (lf 95667109314694) (lf 936856484565254164) (lf 95667109314694) (lf 95667109314694)) (lf 130305886871749) (lf 1693419988264484920) (lf 1135001672419213328)) (node (node (lf 12148121765) (lf 13960265798) (lf 12148121765) (lf 12148121765)) (lf 761931) (lf 3359023) (lf 95669054717996)) (node (lf 16174686381) (lf 15369543845) (lf 3375485) (lf 123159530176596))) (node (node (node (lf 11074084997) (lf 1107999866670202888) (lf 11074084997) (lf 11074084997)) (lf 1613893) (lf 1085497268139327664) (lf 1116992771199623222)) (node (node (lf 3557007381) (lf 936856484699471894) (lf 3557007381) (lf 3557007381)) (lf 132505178579145) (lf 2089087) (lf 954868679756480528)) (node (lf 15637880997) (lf 15101305037) (lf 3178821) (lf 105565196386356)) (node (lf 1098979476296204436) (lf 1908841) (lf 94568939094032) (lf 7896017206044386557996))) (node (node (node (lf 10134610055) (lf 1098992667683880972) (lf 10134610055) (lf 10134610055)) (lf 963880284776317062) (lf 9298276040563618513076) (lf 1135043456478969976)) (node (node (lf 117657878806662) (lf 13960003622) (lf 117657878806662) (lf 117657878806662)) (lf 12544308434414017740820) (lf 3482023) (lf 1144050653250650128)) (node (lf 59926672416805) (lf 1843423) (lf 3391829) (lf 136351656640566)) (node (lf 4362543157) (lf 7449976939) (lf 954848888547205148) (lf 9298059828740921819182))) (node (node (node (lf 24740152582155) (lf 13959806990) (lf 24740152582155) (lf 24740152582155)) (lf 15638012101) (lf 140204310421719) (lf 13422362640)) (node (node (lf 1286293) (lf 1071971072872398904) (lf 1286293) (lf 1286293)) (lf 14967038151) (lf 3391773) (lf 7822230220953321111580)) (node (lf 96768768655502) (lf 8929278100447367282850) (lf 3178857) (lf 123158724870216)) (node (lf 1581213) (lf 139104396091621) (lf 13422362691) (lf 9298113881832055013440)))) (node (node (node (node (lf 1335435) (lf 6494001586253917896712) (lf 1335435) (lf 1335435)) (lf 175926222979120) (lf 1144046262788374758) (lf 17046683715)) (node (node (lf 26939175854093) (lf 1044949472692207636) (lf 26939175854093) (lf 26939175854093)) (lf 121509793800333) (lf 16712114409) (lf 1080959575597105168)) (node (node (lf 10847144912192639614982) (lf 1099005866386817128) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1827027) (lf 3424565) (lf 117659287601196)) (node (lf 3691421747) (lf 7047274535) (lf 3473789) (lf 139652204838996))) (node (node (node (lf 13221601413) (lf 936826797213990924) (lf 13221601413) (lf 13221601413)) (lf 117111747322053) (lf 135256306770130) (lf 1117002666804314179)) (node (node (lf 83418980840616371454885892) (lf 1098992668354969622) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 131956429430984) (lf 140204243271902) (lf 1080976068271767568)) (node (lf 15637815433) (lf 16980353237) (lf 3162439) (lf 117659824472116)) (node (lf 135801968320663) (lf 13282196226605860044900) (lf 116553870237712) (lf 9150449846254446313516))) (node (node (node (lf 13356032135) (lf 135249326424076) (lf 13356032135) (lf 13356032135)) (lf 1646665) (lf 2023543) (lf 810733698323546128)) (node (node (lf 3825393685) (lf 936857585955946544) (lf 3825393685) (lf 3825393685)) (lf 16443416773) (lf 3326217) (lf 109961632350236)) (node (lf 11068532859376786292748) (lf 876611) (lf 3408215) (lf 112163071557696)) (node (lf 12416639157) (lf 130857723322570) (lf 1134996726765027356) (lf 7822284277342989189172))) (node (node (node (lf 42334217805837) (lf 9002686729286012026900) (lf 42334217805837) (lf 42334217805837)) (lf 8560226109437932765320) (lf 140204310323383) (lf 14362001424)) (node (node (lf 1573020) (lf 135252279214136) (lf 1573020) (lf 1573020)) (lf 16577650839) (lf 3522845) (lf 9150404801462079504412)) (node (lf 26941189365777) (lf 7047258149) (lf 3285391) (lf 139651399532616)) (node (lf 2072757) (lf 132507057627309) (lf 639043) (lf 9371909871923351961676))))) (node (node (node (node (node (lf 548883) (lf 114358336315400) (lf 548883) (lf 548883)) (lf 4362592311) (lf 69826572574799) (lf 15033720928)) (node (node (lf 918828892453707914) (lf 91269397528596) (lf 918828892453707914) (lf 918828892453707914)) (lf 1053954476615417994) (lf 9150697582724241866934) (lf 17046683664)) (node (node (lf 303139) (lf 1098992671441977412) (lf 303139) (lf 303139)) (lf 15101239497) (lf 3326245) (lf 9371864809538799108124)) (node (lf 62125695672337) (lf 16443580645) (lf 3277173) (lf 139651667968076))) (node (node (node (lf 4630585349) (lf 936856483759947784) (lf 4630585349) (lf 4630585349)) (lf 581699) (lf 1657386792662171696) (lf 94568939372588)) (node (node (lf 1225005488064806920) (lf 127553281785876) (lf 1225005488064806920) (lf 1225005488064806920)) (lf 8707854109071898132620) (lf 1040507) (lf 1135006070465789968)) (node (node (lf 12416589991) (lf 16376266868) (lf 12416589991) (lf 12416589991)) (lf 6510321693) (lf 3375425) (lf 109962840309806)) (node (lf 64325255864357) (lf 16577798375) (lf 3441023) (lf 136355548954736))) (node (node (node (lf 2617368583) (lf 936845488911941644) (lf 2617368583) (lf 2617368583)) (lf 8412634141899923931268) (lf 68727329169461) (lf 1117009263874179139)) (node (node (lf 954862087049461892) (lf 108862657576996) (lf 954862087049461892) (lf 954862087049461892)) (lf 16309182611) (lf 3162371) (lf 131948912164880)) (node (lf 1044936279761125512) (lf 8523604047) (lf 3490121) (lf 105565330604086)) (node (lf 135252212498582) (lf 16175145189) (lf 774704902311346204) (lf 1135001672419491884))) (node (node (node (lf 9740205138888510980100) (lf 936849887092736014) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1477220814650114056) (lf 113038991888536552793096246) (lf 1134992876326060048)) (node (node (lf 153935386148872) (lf 7305793459875714990136) (lf 153935386148872) (lf 153935386148872)) (lf 65426781003799) (lf 3211543) (lf 136349911810076)) (node (lf 26941189316623) (lf 1876131) (lf 3473755) (lf 131954281152576)) (node (lf 16711688377) (lf 62129722466349) (lf 11677491246) (lf 9150449851752004452406)))) (node (node (node (node (lf 1204357) (lf 1703963) (lf 1204357) (lf 1204357)) (lf 8523341871) (lf 140203907735787) (lf 16107044931)) (node (node (lf 43433863553039) (lf 9002839851673342902292) (lf 43433863553039) (lf 43433863553039)) (lf 12249052438445024641036) (lf 66528440295481) (lf 954857684640038928)) (node (node (lf 10773348923200854310916) (lf 1062963874557165638) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 136354475966664) (lf 3391789) (lf 9371909845535072895004)) (node (lf 16174686383) (lf 15906676933) (lf 3539321) (lf 16912449614))) (node (node (node (lf 4630814725) (lf 1062963870396416008) (lf 4630814725) (lf 4630814725)) (lf 1630403) (lf 1085498367919587536) (lf 1135001675037114412)) (node (node (lf 14161207443) (lf 936845489583030294) (lf 14161207443) (lf 14161207443)) (lf 12322920488879339946054) (lf 1711436586065756252) (lf 1135007169977434128)) (node (node (lf 12416589989) (lf 134156257230956) (lf 12416589989) (lf 12416589989)) (lf 8389369933) (lf 3506497) (lf 136351119769646)) (node (lf 11363716797751741415444) (lf 16040911015) (lf 85766403489808) (lf 139654889193596))) (node (node (node (lf 10134560903) (lf 101164465455116) (lf 10134560903) (lf 10134560903)) (lf 47834058006599) (lf 139104933028069) (lf 1135024764781297750)) (node (node (lf 5838921751) (lf 936856485773213734) (lf 5838921751) (lf 5838921751)) (lf 12544308438262509879364) (lf 3350935) (lf 1135023662652096528)) (node (lf 1417261) (lf 1843297) (lf 3359055) (lf 116560447045686)) (node (lf 4362543159) (lf 16175145161) (lf 900809546141335580) (lf 819750794927980590))) (node (node (node (lf 9597722763) (lf 108861181181966) (lf 9597722763) (lf 9597722763)) (lf 15638012103) (lf 140204444672215) (lf 12080021520)) (node (node (lf 1279072873654468628) (lf 108863999754296) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 12618104422856248672278) (lf 3490073) (lf 9371720694350722990108)) (node (lf 131403519221927) (lf 1990891) (lf 3490145) (lf 13422411848)) (node (lf 11585104751532353863706) (lf 132507057873101) (lf 12214362166) (lf 9372080996614564446262)))) (node (node (node (node (lf 1335431) (lf 81372987424776) (lf 1335431) (lf 1335431)) (lf 175926223028280) (lf 140203907735727) (lf 16912769148)) (node (node (lf 11678113930) (lf 9076680871163843870740) (lf 11678113930) (lf 11678113930)) (lf 112713566560397) (lf 1693419988130267192) (lf 1144008871808172048)) (node (node (lf 8412526040113556504708) (lf 127556637229126) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 761883) (lf 3457327) (lf 105564659515436)) (node (lf 132504104607917) (lf 7449944167) (lf 3391869) (lf 131955623329876))) (node (node (node (lf 13221568645) (lf 13959757832) (lf 13221568645) (lf 13221568645)) (lf 46734412161093) (lf 7986913395) (lf 1135007172595253302)) (node (node (lf 5704491029) (lf 936857584211116054) (lf 5704491029) (lf 5704491029)) (lf 132506252353741) (lf 14093884496544902398014) (lf 1116998268757737488)) (node (lf 15637717129) (lf 16980386013) (lf 3195205) (lf 109963242962996)) (node (lf 1499191) (lf 66528037642343) (lf 94562496643088) (lf 7084369473998944649260))) (node (node (node (lf 13355835527) (lf 13959790604) (lf 13355835527) (lf 13355835527)) (lf 1035937878814244998) (lf 9298276040563618382004) (lf 1144050653250650179)) (node (node (lf 117659959222418) (lf 127554489745446) (lf 117659959222418) (lf 117659959222418)) (lf 12544308438262509764628) (lf 3514795) (lf 94568469331996)) (node (lf 59926672416781) (lf 1843421) (lf 3424597) (lf 138550679928886)) (node (lf 66524816023605) (lf 16040960235) (lf 1080949679992627228) (lf 9371846805035894243374))) (node (node (node (lf 24740957921293) (lf 127552879132686) (lf 24740957921293) (lf 24740957921293)) (lf 13490495625) (lf 140204310421687) (lf 13690830864)) (node (node (lf 1286285) (lf 1107999869891428408) (lf 1286285) (lf 1286285)) (lf 14967038103) (lf 3440925) (lf 9150395794262824747036)) (node (lf 130853696299174) (lf 1876069) (lf 3211625) (lf 131954818023496)) (node (lf 2072769) (lf 132507057823949) (lf 13691543628) (lf 9298276011418640646208)))) (node (node (node (node (lf 1597579) (lf 936839991085285384) (lf 1597579) (lf 1597579)) (lf 1581241) (lf 1080995317913796782) (lf 783720904101576748)) (node (node (lf 26939175854089) (lf 1062963871201722388) (lf 26939175854089) (lf 26939175854089)) (lf 130305886822541) (lf 16712114361) (lf 864790088797028368)) (node (node (lf 12282355879) (lf 1108013065641574504) (lf 12282355879) (lf 12282355879)) (lf 1827019) (lf 3522869) (lf 136350985551916)) (node (lf 3557187603) (lf 7449927719) (lf 3506557) (lf 131955757547606))) (node (node (node (lf 13221666949) (lf 936830095748923404) (lf 13221666949) (lf 13221666949)) (lf 125907840344261) (lf 2007157) (lf 1135017065582231619)) (node (node (lf 117110136348821) (lf 1107999867609726998) (lf 117110136348821) (lf 117110136348821)) (lf 5839167571) (lf 17114775790) (lf 1117004865827602448)) (node (lf 15637880969) (lf 16980353229) (lf 3375433) (lf 131953475846196)) (node (lf 101167352037526) (lf 13282160193960349040712) (lf 136347495456784) (lf 7822338316140471222316))) (node (node (node (lf 7305658333200028598407) (lf 936831195394785294) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 57729259987013) (lf 69827109511255) (lf 819740897712504848)) (node (node (lf 3825393673) (lf 108863462883376) (lf 3825393673) (lf 3825393673)) (lf 14295802005) (lf 3408145) (lf 10469621788)) (node (lf 15906218149) (lf 106994141370981130044981282) (lf 3490135) (lf 12885540928)) (node (lf 12953526455) (lf 1941613) (lf 1134992876326379548) (lf 9150449850652492824628))) (node (node (node (lf 112711552966797) (lf 82473304375316) (lf 112711552966797) (lf 112711552966797)) (lf 1663051) (lf 140204310192311) (lf 15033171984)) (node (node (lf 1835164) (lf 936857587298123844) (lf 1835164) (lf 1835164)) (lf 135804116066455) (lf 3178789) (lf 9371765730346996776988)) (node (lf 35737416622097) (lf 7315693605) (lf 3375473) (lf 116561923440716)) (node (lf 1417373) (lf 139104127590605) (lf 14228414548) (lf 1135023662652096590))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13153894427) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4362592303) (lf 69826572574767) (lf 15033172035)) (node (node (lf 918828892453707908) (lf 6789194534027151147028) (lf 918828892453707908) (lf 918828892453707908)) (lf 1679437) (lf 9372063017957162926262) (lf 810742494416699408)) (node (node (lf 319523) (lf 1107999870696734788) (lf 319523) (lf 319523)) (lf 16711950549) (lf 3162407) (lf 9150539909450900865052)) (node (lf 62126769446929) (lf 15638241477) (lf 3342711) (lf 14227767374))) (node (node (node (lf 2483134469) (lf 936857583271591944) (lf 2483134469) (lf 2483134469)) (lf 614467) (lf 1657386792662138928) (lf 954857689941966892)) (node (node (lf 1225005488064790536) (lf 9076897043945958047764) (lf 1225005488064790536) (lf 1225005488064790536)) (lf 8707854107422429315212) (lf 2072701) (lf 864791188308672528)) (node (node (lf 12416508041) (lf 16510484598) (lf 12416508041) (lf 12416508041)) (lf 6241820749) (lf 3408193) (lf 11677581358)) (node (lf 64324987297813) (lf 15638257863) (lf 3473791) (lf 138554572243056))) (node (node (node (lf 2617434119) (lf 9002803818478277361676) (lf 2617434119) (lf 2617434119)) (lf 8412670170696942895236) (lf 112434528969722038816768052) (lf 1135023665269669972)) (node (node (lf 954862087519248516) (lf 13959987236) (lf 954862087519248516) (lf 954862087519248516)) (lf 8929188018558074372242) (lf 3187075) (lf 138546787237904)) (node (lf 1044936280432230536) (lf 15101321431) (lf 3539273) (lf 109963377180726)) (node (lf 1515577) (lf 16712016101) (lf 783712101566103580) (lf 8855392013067104190508))) (node (node (node (lf 13490004103) (lf 101164599672846) (lf 13490004103) (lf 13490004103)) (lf 13490512069) (lf 140204444672243) (lf 1144000075715018768)) (node (node (lf 237595) (lf 936856486981173304) (lf 237595) (lf 237595)) (lf 65427317907479) (lf 3375385) (lf 138548935098396)) (node (lf 61026184060967) (lf 1925351) (lf 3318163) (lf 136352327729216)) (node (lf 1116998273120780468) (lf 68726792233005) (lf 12080930868) (lf 7896125297933001785398)))) (node (node (node (node (lf 1335429) (lf 936825697433911304) (lf 1335429) (lf 1335429)) (lf 1581121) (lf 132507192090799) (lf 16644333688)) (node (node (lf 95667109314694) (lf 101165002326036) (lf 95667109314694) (lf 95667109314694)) (lf 12249124504285601153036) (lf 66528306077753) (lf 1080958476085461008)) (node (node (lf 10773348927598900822020) (lf 1071971073811923014) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 778333) (lf 3457325) (lf 9298275991627431346204)) (node (lf 132504104607919) (lf 15906676901) (lf 3187075) (lf 17046683726))) (node (node (node (lf 9463472261) (lf 1071971069651173384) (lf 9463472261) (lf 9463472261)) (lf 1663171) (lf 1085498367919390896) (lf 1116988373153112110)) (node (node (lf 115458788458643) (lf 936849887629606934) (lf 115458788458643) (lf 115458788458643)) (lf 12322920488879339945998) (lf 1711436586065690716) (lf 1144014369366392848)) (node (lf 11879620745) (lf 6241755165) (lf 3522881) (lf 138550143057966)) (node (lf 12416622757) (lf 16577781959) (lf 1335312) (lf 7379481350381815316524))) (node (node (node (lf 11208302727) (lf 936856484028383244) (lf 11208302727) (lf 11208302727)) (lf 98531217821732469624815622) (lf 139104664461525) (lf 1117024657037197379)) (node (node (lf 10256777044238822162438) (lf 936857585284857894) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12544200348022960848916) (lf 3416479) (lf 1135039055815114768)) (node (lf 26941055131685) (lf 193520556818524) (lf 3457359) (lf 117659958689846)) (node (lf 66524816023607) (lf 16712016073) (lf 900805692213452828) (lf 7527172397661583638574))) (node (node (node (lf 13624254603) (lf 1062963870799069198) (lf 13624254603) (lf 13624254603)) (lf 13490512009) (lf 140204444672183) (lf 12214255632)) (node (node (lf 1279072873654468620) (lf 1044949475108126776) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 14430134471) (lf 3522841) (lf 7527082315773431414812)) (node (lf 131403519221903) (lf 1925283) (lf 3514795) (lf 116561655005256)) (node (lf 1581237) (lf 132507057873069) (lf 12886237248) (lf 1144019866924728384)))) (node (node (node (node (lf 1597575) (lf 936831194992132104) (lf 1597575) (lf 1597575)) (lf 175926223028272) (lf 140203773485231) (lf 16912449603)) (node (node (lf 11678113926) (lf 936857584076898324) (lf 11678113926) (lf 11678113926)) (lf 130305886871693) (lf 16712130793) (lf 900815587817930768)) (node (node (lf 10846928735012479320070) (lf 134153707094086) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 104576584825608356753915930) (lf 3522863) (lf 109962706092076)) (node (lf 16174817457) (lf 7986815079) (lf 3416479) (lf 136353669906516))) (node (node (node (lf 10000375941) (lf 127552476479496) (lf 10000375941) (lf 10000375941)) (lf 97926681079912863791333380) (lf 16577896691) (lf 1116998271643877440)) (node (node (lf 5704687637) (lf 1044949472826425366) (lf 5704687637) (lf 5704687637)) (lf 132506252353737) (lf 14093884496544365527102) (lf 1135012667535654928)) (node (lf 12416589961) (lf 15101304989) (lf 3293509) (lf 12080234548)) (node (lf 31339772698647) (lf 66528037642341) (lf 95668450738192) (lf 9150404810258172526636))) (node (node (node (lf 11208417415) (lf 127552744914956) (lf 11208417415) (lf 11208417415)) (lf 8486466154191170060422) (lf 9298262528114529304756) (lf 1144052852273938499)) (node (node (lf 117659959222406) (lf 936849889374437424) (lf 117659959222406) (lf 117659959222406)) (lf 14295916741) (lf 3547567) (lf 98966515908636)) (node (lf 59926403915789) (lf 1843409) (lf 3539285) (lf 139650191573046)) (node (lf 8120639541) (lf 15906726091) (lf 1116982328255512604) (lf 7084369478396991160372))) (node (node (node (lf 42333143965709) (lf 134149948997646) (lf 42333143965709) (lf 42333143965709)) (lf 128106595131529) (lf 135805995245751) (lf 638992)) (node (node (lf 14832345229) (lf 13960151096) (lf 14832345229) (lf 14832345229)) (lf 16577650887) (lf 3473693) (lf 9297969746852769595420)) (node (lf 1450033) (lf 7852597349) (lf 3342697) (lf 136352864600136)) (node (lf 1482925) (lf 132507057823917) (lf 13690830915) (lf 8855392030659290234956)))) (node (node (node (node (lf 1335443) (lf 936845488643506184) (lf 1335443) (lf 1335443)) (lf 1581233) (lf 1144045712696983726) (lf 819749701120606252)) (node (node (lf 26939175837705) (lf 1107999867475509268) (lf 26939175837705) (lf 26939175837705)) (lf 8707854109071898132676) (lf 16712016057) (lf 918833285130780688)) (node (node (lf 11745419399) (lf 15570960488) (lf 11745419399) (lf 11745419399)) (lf 1728715) (lf 3391803) (lf 138550008840236)) (node (lf 7717953587) (lf 7986798631) (lf 3539325) (lf 136353804124246))) (node (node (node (lf 13221798021) (lf 9002749775282748817420) (lf 13221798021) (lf 13221798021)) (lf 112713432342661) (lf 68727597867093) (lf 1135019264605519939)) (node (node (lf 810733704834072708) (lf 13959872534) (lf 810733704834072708) (lf 810733704834072708)) (lf 16309199059) (lf 17114775774) (lf 1135019264605519888)) (node (lf 828759099600830600) (lf 6510338127) (lf 3408201) (lf 136351522422836)) (node (lf 135252279746726) (lf 132506789404873) (lf 138546787147792) (lf 9150503889449974857772))) (node (node (node (lf 1122313) (lf 82472901722126) (lf 1122313) (lf 1122313)) (lf 40136939708425) (lf 69827109511223) (lf 864776894657298448)) (node (node (lf 3825377289) (lf 1062963873080770608) (lf 3825377289) (lf 3825377289)) (lf 134704470204565) (lf 3440913) (lf 116558702215196)) (node (lf 130303739076749) (lf 1892581) (lf 3359067) (lf 116561118134336)) (node (lf 16711622839) (lf 62129722712109) (lf 1144000075715338268) (lf 9298023803242437673012))) (node (node (node (lf 774704907278172292) (lf 90169885884436) (lf 774704907278172292) (lf 774704907278172292)) (lf 5302231115) (lf 9372063017957968363734) (lf 16107044880)) (node (node (lf 15033958556) (lf 1044949475913433156) (lf 15033958556) (lf 15033958556)) (lf 15101255893) (lf 3195173) (lf 7527136358968959959068)) (node (lf 62126769446959) (lf 7852564517) (lf 3408241) (lf 117661435084876)) (node (lf 2072749) (lf 9298240007368016167084) (lf 14227767363) (lf 1144030862041055310))))) (node (node (node (node (node (lf 1106053) (lf 13154345028) (lf 1106053) (lf 1106053)) (lf 8523358271) (lf 62129856700463) (lf 15033983072)) (node (node (lf 1171471) (lf 936845489448812564) (lf 1171471) (lf 1171471)) (lf 59928551661581) (lf 2039929) (lf 864785690750451728)) (node (node (lf 1351843) (lf 13960249412) (lf 1351843) (lf 1351843)) (lf 16711950537) (lf 3211559) (lf 9298113862040845713436)) (node (lf 11879702701) (lf 15638241445) (lf 3424633) (lf 14362001486))) (node (node (node (lf 4630618117) (lf 108860778528776) (lf 4630618117) (lf 4630618117)) (lf 680003) (lf 132507192107241) (lf 963864889196724268)) (node (node (lf 1543675923) (lf 134150351650836) (lf 1543675923) (lf 1543675923)) (lf 8707854109071898083468) (lf 14020088513050675347548) (lf 954863182198259728)) (node (node (lf 15637880999) (lf 134155988795496) (lf 15637880999) (lf 15637880999)) (lf 8389369941) (lf 3440961) (lf 116559910174766)) (node (lf 11363446580124630417428) (lf 16577847527) (lf 3506559) (lf 138555109113976))) (node (node (node (lf 4765048839) (lf 9076590794773249785868) (lf 4765048839) (lf 4765048839)) (lf 8412670172895966150788) (lf 139104933028083) (lf 1135023662652096579)) (node (node (lf 5838659603) (lf 127554355527716) (lf 5838659603) (lf 5838659603)) (lf 1744981) (lf 3195139) (lf 139646433083408)) (node (lf 3154485291) (lf 17114603743) (lf 3457357) (lf 112162400469046)) (node (lf 3825655861) (lf 15638241481) (lf 819744752848519196) (lf 9298113870836938735660))) (node (node (node (lf 13490004101) (lf 936856484162600974) (lf 13490004101) (lf 13490004101)) (lf 128106595147973) (lf 136905775538359) (lf 11543085072)) (node (node (lf 1286173) (lf 9076680890955053170744) (lf 1286173) (lf 1286173)) (lf 65426780905495) (lf 3408153) (lf 7084324429206577840156)) (node (lf 61026049777679) (lf 1990887) (lf 3408225) (lf 138551351017536)) (node (lf 516147) (lf 110016824881924623630630988) (lf 12080144436) (lf 9371864823832450269238)))) (node (node (node (node (lf 1138823) (lf 936826796945555464) (lf 1138823) (lf 1138823)) (lf 1441187619047669808) (lf 140203907735783) (lf 16643981379)) (node (node (lf 9597698182) (lf 7305793440084505690132) (lf 9597698182) (lf 9597698182)) (lf 114912724082885) (lf 1693419988264583224) (lf 1116987273641295888)) (node (node (lf 88255274414894044026257412) (lf 1098992671576195142) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 761939) (lf 3506477) (lf 9372062967922403770396)) (node (lf 12953460909) (lf 16443547845) (lf 3219847) (lf 117661971955796))) (node (node (node (lf 10000343173) (lf 1098992667415445512) (lf 10000343173) (lf 10000343173)) (lf 1728707) (lf 1085498367650955440) (lf 864790095440904244)) (node (node (lf 1220629) (lf 101165136543766) (lf 1220629) (lf 1220629)) (lf 123709085556937) (lf 139104597410012) (lf 105558351282192)) (node (lf 12416491657) (lf 8389369885) (lf 3547567) (lf 139649654702126)) (node (lf 12416622741) (lf 15503777959) (lf 548880) (lf 7527082324569524437036))) (node (node (node (lf 13355786375) (lf 1062963870664851468) (lf 13355786375) (lf 13355786375)) (lf 1035945575462789314) (lf 9298276040563618513108) (lf 1135039055815114819)) (node (node (lf 100065692762246) (lf 108862791794726) (lf 100065692762246) (lf 100065692762246)) (lf 12544308438262509879316) (lf 3449251) (lf 1135043453861691408)) (node (lf 26941055082509) (lf 193520556818524) (lf 3539279) (lf 131953610063926)) (node (lf 8120639543) (lf 9150666052579048063176) (lf 954852741669879836) (lf 8855337970971087274030))) (node (node (node (lf 13624270987) (lf 1098992667818098702) (lf 13624270987) (lf 13624270987)) (lf 14027399365) (lf 136905775440055) (lf 12885426192)) (node (node (lf 10537312397) (lf 1062963873617641528) (lf 10537312397) (lf 10537312397)) (lf 14430134423) (lf 3375389) (lf 810733700068573212)) (node (lf 131403384938639) (lf 1990819) (lf 3162467) (lf 117661166649416)) (node (lf 1581229) (lf 139104127639757) (lf 12885450816) (lf 9150539929242110165056)))) (node (node (node (node (lf 1204363) (lf 82472499068936) (lf 1204363) (lf 1204363)) (lf 1441187619047669808) (lf 140203773452463) (lf 17046986878)) (node (node (lf 9346855575561) (lf 108861583835156) (lf 9346855575561) (lf 9346855575561)) (lf 121510062301381) (lf 16712130745) (lf 95662746484752)) (node (node (lf 10847144907794593103878) (lf 135253218738246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1810635) (lf 3391797) (lf 116559775957036)) (node (lf 1080969475564880044) (lf 7047274567) (lf 3441021) (lf 138552693194836))) (node (node (node (lf 11074117765) (lf 135249057988616) (lf 11074117765) (lf 11074117765)) (lf 97926681115943859833552900) (lf 16577880275) (lf 1135012670153392192)) (node (node (lf 46732801187861) (lf 1062963871335940118) (lf 46732801187861) (lf 46732801187861)) (lf 131955422757064) (lf 115457101795695841518534718) (lf 1144019866924613648)) (node (lf 15637881009) (lf 14832804045) (lf 3342661) (lf 116560312827956)) (node (lf 65424633159703) (lf 66528037642313) (lf 98960543219728) (lf 7527136367765052981292))) (node (node (node (lf 13355901063) (lf 134149814779916) (lf 13355901063) (lf 13355901063)) (lf 1035945575395639430) (lf 9298276040562678857908) (lf 10469212176)) (node (node (lf 1543675913) (lf 936856486444302384) (lf 1543675913) (lf 1543675913)) (lf 14832803989) (lf 3383707) (lf 105563585773596)) (node (lf 11068532859376786292772) (lf 827459) (lf 3359063) (lf 109964048269376)) (node (lf 8120705081) (lf 16040943819) (lf 1116978477548462108) (lf 9150404814656219037748))) (node (node (node (lf 42334217707533) (lf 936831195797438484) (lf 42334217707533) (lf 42334217707533)) (lf 15638012041) (lf 140204310323415) (lf 14227767312)) (node (node (lf 15101075613) (lf 134152767569976) (lf 15101075613) (lf 15101075613)) (lf 14430036119) (lf 3490077) (lf 7896026204447548293148)) (node (lf 35737416622125) (lf 7047258181) (lf 3195245) (lf 138551887888456)) (node (lf 1482909) (lf 139104396091597) (lf 1335374) (lf 9150548943038434689100)))) (node (node (node (node (lf 7158066364012550996100) (lf 936849886690082824) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12953526449) (lf 1974385) (lf 900814494413422636)) (node (node (lf 10035244958226898321416) (lf 13959856148) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 8117504253868195217548) (lf 1121531563521933496) (lf 954862082686615568)) (node (node (lf 8486322024707295297670) (lf 15839395948) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 122060556353738) (lf 3506491) (lf 139649520484396)) (node (lf 1482805) (lf 6912794663) (lf 3359103) (lf 138552827412566))) (node (node (node (lf 2617319431) (lf 91268860657676) (lf 2617319431) (lf 2617319431)) (lf 8412670172896167502018) (lf 68727597867061) (lf 138546787237955)) (node (node (lf 954848892909928580) (lf 127553416003606) (lf 954848892909928580) (lf 954848892909928580)) (lf 16309215443) (lf 17114710238) (lf 1144026463994478608)) (node (lf 1044936280432230564) (lf 6376054863) (lf 3424585) (lf 138550545711156)) (node (lf 135252279746710) (lf 16175145191) (lf 10469531676) (lf 9371864818334892130348))) (node (node (node (lf 1140924423) (lf 936845489046159374) (lf 1140924423) (lf 1140924423)) (lf 57729259986953) (lf 66528440148023) (lf 954848888546885648)) (node (node (lf 153935386165268) (lf 13960085552) (lf 153935386165268) (lf 153935386165268)) (lf 9003002017000365523092) (lf 3457297) (lf 117658213859356)) (node (lf 1062946280693858444) (lf 1925349) (lf 3391835) (lf 117660629778496)) (node (lf 12953526453) (lf 68727060930637) (lf 11544059948) (lf 7822338320538517733428))) (node (node (node (lf 918820095354028164) (lf 936839991890591764) (lf 918820095354028164) (lf 918820095354028164)) (lf 15772262603) (lf 9372063017957968363702) (lf 16643981328)) (node (node (lf 1835200) (lf 1062963874422947908) (lf 1835200) (lf 1835200)) (lf 15101255881) (lf 3260709) (lf 7822338307344378200092)) (node (lf 35737416605713) (lf 6778560549) (lf 3457393) (lf 136353133035596)) (node (lf 2072733) (lf 9298226494919463764140) (lf 14362632278) (lf 1144052852273938510))))))
set_option maxRecDepth 524288 in
private def p14091 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x169e23084b28a9f082422e84b28517169c14544c5898a153a4cac4cf0b2d169e2a384f48ab7156c2d3459b8a92166a4c9c597099e124a4c8c283063d139e27884e6931f046c0b8498d80ae09422c6c39f022d014602880d087230d1c25e42f187220bc22acc55905d11366132858c804b0de4012422d80da08b2031c39704be00841bc806285e300f4122406389b2018a176c2f105da0c7a16ec03b05b9157614685470ab925de1cd897693170dfc11a498784fe0f6218bc0430ade058a012c025029e042a18ac55306290a9e023839f12ed0a861508317054d25ce1d5811e92db0d3428e856692d707c40f680a892b70ccc2574945869603fa49cc3a904ad1c0602289728b4303bc060429d86620a722cac76f01961d122c6c2db04891626019804f00d10b7616e89328b03013c128456d8096258400580d08ad7010c4b5456387520952042c94501090ebe1d78254806b00d44c3456180a21c0211bc4a112b503ae07280ea821b040c08640ed81ca03b2074c0e501d104561108236820b041408a424d8446093208bc105022d12de25184b68967128c25945578942155a297c4a1127112ae25084aa895b128425644b5894612d227cc52f09f113b629784ec8abf15b42b545498ada15222a1c56d0a8513ae2b684ea8a8f16042a345418b02150226fc58109bd14fe2c4853e8a33162428c451d8b2a1472261c5950985147e2d0851e800b163400243158ac20c522aec5630629147e2ae83148a3b157c18a41eb8a3e07aa261c51d03d50016261800492cf0dac1fe49598752093a2bac0470ae9094e1158252847f041c4b6422f845e259a116c22d12b108a6114823e850708b41414113820e044a120c2290481091e114824684ab08ac12a42c5845e0b1217dc3ad05f526260278952930f03bc05e8985802e01f24c1c04f0752254a121c38b04852606024806881ab0eb406a45518b2a15420b3c10502ce045a08cc105023125ce082839912e50806079820092ef04144bb497f85b60c224b5c39902c5253e02c894e89b313644b583ba84d7015c13542fb8456015c17d82548b1f039c2bbc20d01f114862c7857684e30e1416d827084cf0e941334163820a058a284c02f00d1118e23185210a110916114824488370d7c20d402d805a01a24b9c1b50231090e114803904850c2e07780f884d70e94115826a85af0d4c16b830a84d709ac4b942438536090a14cc29905260c7a133c38504cd161623283708a4314842c2426784ce0f3a4bec3d3083509c6114827092f704141ce81b7023109c601d82708aeb04141cf811884e309c4122416382c6045a1c7c5750a110b660038015071e0b64122497986d61072179c2f305de0c7a4bbc165022d25d61b5844e8b4b01642d24933845224ca2bac5210aea0ee24b9c2f704a925c60058007019d1c1600380d0849f08ac127425380a6094a06ac2f5049d034e06a801101a502a605480bc88af110c21f870488a7115c1b0845292df0abc19882a68b331284195807712b60f940ac85990a1b160428647f1887e11043f8496d8722044a0c1c1830621144e0b484a30a2525ae290857492d30e2c4a5448587a60ffa240c48106ce121215ec2bd0871160e00983708af313fc2bc858292cf02ac17782c48d47259c351843d0d3d259e21f84410d95259604a857092c70b2c4a6c5970aa716242a94931894224c22c3c22904e600cc122410f8206253408744cf899e161a11ac221046914e62c685388217040c0854961809601a2254c4a1095102161d083ce8107020c004808492bf0d2423d84bc92bb119425e444d840a0852224c44d08920dc24adc3e5095903161a384be8183030400580c48993005c008808e898f001426484c692b30f5c141431988ca12f418c843889d31624274423f870a08fa4abc1f101f51c06380808c92ab00ec0614701802e0342374c68f0e0201dc374456589fa15ca29ac5650a6913f62c784fc8a070e944a944cb8996140a128c22b04a1254e11582528b4b08ac4a944a78942129a2a6c5a50a9910661e9841892a70ebc129411f8212047a4a8c0e701f5095e1158256929f08ac1d78256853f0cc4157829e89c315e42704435886a113a28dc331053d135626a851a8a67163c299450b8b2a142a2adc56d0ab5253629a85650a011a5628c858909e505f60c2817d0d29252e1e983fc929314642c48596928f0e8c1e7447f86ba11fa4a2c35d06be10624a1c4d30b3515fe21184d189a215fa4a0c59f0b211ef625184030f791416282858d0a6124fe140831e926b128449a493d80a2023a49dc4a1065e24e621f84aa926f133410945938a4a13c62ca84f08a2f165428b457d845a08bc18f457b85760b3a2abc32f07c212b22a5c5930b2a139a26bc0e5065e03aa266c92f0a490c4625083e1084615ec2be84d7099a152c2c984ad061a0c42175c4d70aae0baa49ac32f095524ce1c782448adf13ec04ac58d0a09024e049800f012914b62d482110a2b135429644c589aa14521adc4c50ade0d6a289c513096916962c085a48a2716942c085128a2316842884931884612b42be892f8b2a164a2cfc5a10b3d0c4618882ac8f7b081c1a184b50d77085427bc59f0b42148a269c4d309ed136e278859509b51a3e35d87bd00ea1a3a35dc07300f21aea1a7c33d069d24b60be84070849085e0e58203042d) (q (ReplayFast.packedGroup 6 0x266a087c02b021d24de13089b489af24dc26b4a07830a08624e2c32f051227122bec35106a615f2145c075051527ae27985530599250e1038212926f250c4e246cd86f20eea1bdc37b0d9915ee49b89c489930eac20e431585760c542bd4051899201424eec2f71319267e1d3841c82c70e7c0b1856f0b051b360a8810a8d7b003c14146b98d7a1b341f286b88d7b0f8c1f086bc8feb07344f9410f86fe043a2bac1b30ae912ce1038341096627b23e2c7c507ca1fd2087c10f0229068e4628923034623d219bc011066d261e0c083e10b37166c10a4211830208421d2c3a5049d0fbe1f78986859f08fc22182ce8417082c4cf458d805216324e1c02111890bee02b82fa84ab0bdc12a40ed8b2603b201cc385007120362ad809b0132203212ac05704a91c46007800700f90a6e14d87108103005c0058080807300e4122484f82a2053c4274975871225d41ff46f7870a091230dc45d0ded018e1b08062827b041c09e45b580ea1b4a2d8c61b0b6a05dc2d8461b82fe05ec30d48ef86ba270a143c28711dd04f6084813c8e230e2c4ee444f8e22113a373c0750dcd27862668218889f1c4c39081790cdd0d9e1b3835d089d12ae4f584aa8ec324dc4cd47118ec21c440bd86668ec305dc0bf86688d4b01841314437839e1a921c6c9e1138102de22080b6802b281c00a837082270e34089408d81b2227a00dc57d086e0c7a00ac01500360232296c52d08dd168e2d18490896f082425b415987c21d820a4c14900e205620d0c5790341282e15f831e835302d40d44a0992ae03fa4bcc0b50af51d8621f84a889870d9c4bc41a192ae1d820abc92f0952142c26181a102ad217e0e889df133903ae00c801310bd02de05b80ea940f0064009808c940b01bc1414091802e00440484a03888215ea0d3c0b1034e26722ccc2070b312806161843893ff21c446f809b10650f361e6813c93fb06143de49fb906627e644f80d71179278e00b800b00fd25262218327016a252225bc341096d1a560bd89e287f7041c084813e816f02dc34a433b86760fea4fbc2b108970f2c21843fb87f6112c25749ef93de13ca442c14d13e9210621d849e829b13e42ce893a806b05344208035110927d6197899c81d70ca405b80ea93e7080c10949f188d2250c4c541a789e614640d346958d2a06a24edc207134926ee20a89da866f001c05f42df801e001c04042a5866e0a9418e82de89b3096426c44eb89d603824b8c97112c1085e101821708ba0d0c25945998b3212d242fc08f137512de23084b685730f1c15c455b903a217c04b884285d3156c17443cd879a01a24f7c4e901bd26ce03089b281eb03d40ac494b871a252a4f6c207042927ae266821489b702cc26d49e9879210c204fc073013d0e8e1d083a28b27164c10944e789ce038a4ecc32913b1279e0ff80fa8aff0f6c2bf49ad841226b24dac25b1049266603080e08b0b0cbc4da43a38746130226dc4d709f2266204fc58509b6027a4f2c401097d25ce02689728af3083407f447b8406072c10944458af211120afc47b09810446088819102bd278e4f08468933f0d0c4cf4117808a045a2ccc5990b510a1e14388e4936b12b44a18584836b234445e81b511e9143621e89a681eb143427a407b81ea01ec4da49e18b260852146c32b07ca0a3220dc35d083513ae275852a939b11e44e649df8b26086211bc17f046d277601c8246886f10dc1b849db882e0dc24e8c17b0899273623983709367022c051428d80ee0a32288c3e50a21166628a8212846f08dc2cc859d03d2145410a49ab8b3a14544e8498b87be26ca47ec32f11f915262ab832f128623f2288c07702b1143e2a4850e82d305a42888522881b103420883708b1b0df44e645138686144a0b1c04302c511be104846e89b300ac4c543af808e163211fc327135508ae01d84d881ab08ac06a4037871a00da02cc059075d00f601e823e93830cb44e049d9816603aa2d3c11b037511be1a085a688cf119c23789be93af0d04103845b096627424eac17f041d274e19488fc88d30cb423449d183ae08622c2c32f01d911a603a80ec82bb11a42c24037806e057408949cf81961d424e6c1a50219272e16c89528b0700ac1bf810a802b00542c149c9816a02cc32c469d83b603e20b5c429075605ac4be402f805e02fa342c68500f21a724e3c56f0215271619784ac8d1f1494107436b8d1e198208bc56f022d018e1b583fe8083010403149c386ca0ffa4bbc03f12ed270603c80ec937f0fac1f98370937b0f5c18f49bb821205c24dcc3f107d20dc2289c147011605e410584090a2523f603980ec905323f4414825d121126de1ea8282936b08b418f44c588d60d2425e4413882612fa259c4f709650bee17d83af03790b3e1678596855b05a426282ac93670cac25649b1891e168c25949af88da12f20b9c11b02e526b62cf89a4846f0cac11b43f583ce06a2146c27d05190b3e2a982ce87db11cc23c83f507da0dc24d1c341134526961a189a4933316744cc49ab888612aa4d4c38b0489269e1938995891e2654255459b899a12b2144c59b051125264a484aa8b1714542c549a5880612d24d1c45b0965265e22e854f087a265a4d0c3a708f90eb61d6824e933f102425a499d816203aa4a4c9490351266e193843d0955266621e8934932f123c2d1c4cf0b45) (ReplayFast.packedGroup 6 0x88411181ff08e2123c31c86310c5a018410181cb02f6098c1b8820e891f0c044af8345041a088c0eb81f706aa079447482f5097911c62dd85b906de16f2196c2fd06020a2424881ff0659119e23385d6865b0cb42e9440d881a0c1417e84558c1e1154300440d881a17f4226847088a311442d5440d891e103430a44918c9a19041b7864e891f0c0425184450442089c11182250b5e17c430a8601065601841a082630a76147c1aa880a865b113432040a580c2088411180a504c614fc26e42898442089419682890c290cb6196847183fe16fa1b8c5430a550cb61b8832d091d0dc6110822506e10cb6145832d03f207f4238448f851616f2238c5b30b6e060442f446b8bb61134323428986560a2222ac20705d1111618184550889119e226864288ab17f4226c221044e1132228c221044e16e4226c329016627ac4ec4445888a16fc224c1ff0c290fd628a84d507ea083a174c22704460d0422d82e9134511161838303081b17f41b7860e87fb0f6c21542ab840e17e44d2854d05550a261ef828913150db6110822706d90aae1a18223044a100c15543fb81ee16fa145c221044a11a4196828a87db039c07c43d983fe03e21e6c1d70ec105560c2815486e30f7c4e2436f8442089c21e832712c6266a1b6c0b305990b2e21e832705950b46168830f05a500fe0db803e86d30894113851c86c7071c0e587da82a7213c0a9434f82f2051c146850f0a2105561ef8154827b0694222810c801b003409e41bd801a06f200dc00d00350c86006857c854b00344e6421d801a0fb20aec00d02b9086e00684668343003420640fb801a26e2075c00d137d01160068448803f00341b8401d801a007a00ac04512f5003600e80fb002a07ec006401d81d60054006821b03ea07ec2bb81a10c6e0074152862e8437005410d41a18aee17220aac32b0b35005600a818b043a25140aa419787c224c20aac0150342062407585ed06da0d8c2bb81fb03ee0ff400e85df0c12184c1b1836f08a20f840aa892a831f07ec2bb4015832e063c07f8197002a087c084c1fb01f10056190834f01ee17b41b7836306da0da400a85ad021218340eb8864869f15dc10ec21d0bd90c860cb81f500390a964428634832f087407585ad0bda184c2f08175089a14ac2af836f06c60db41b48015041a065c2ef82370be604242fb82a50c060acc43842d5887e12aa152c321069d0a5e21783d308610a3e22d85a3134508c60a28031027d084e12f86cc83c30a5c14782d5063d06be0c089e10959054e303884280db0a5403640f1835e03c4060413d869211c425e411b80ea1612084c5f701161782075c1ff0aee07cc2f640bb83b2046a03ec347082500661ec81e7129100362d6813d043600340f0801d01fd003609e80eb079a054c006821b01f202ec0e2860d0bd207fc2fd82030ec2184a006c00d03f20f32009c48f0b160862006c153027a0f3407581c504360da4006836f00320fec00986510c5618cc0bf8109020201f42ec807305fa120c325845f108d04260fb83cc802718340a983cd01d604f40e280130c3a05fc10c852509e223f40fb85c6820f0acc218401382a604f40e280eb079a0fec1e681f702a61fd429384e90a521504292892f09e2080c09e81c5043604240068013020e0404118817f11fa0c0c03485cb028201844cc83b104262062118c00d003201f42e0857b01da24d41ed862108760c0c15282fd0c3e188c118862700c226ea1fdc1f707f618a430e862b08f618921fdc17f13be0fec4e985c70baa1764101876087f7173c47e8644879b03ac09e821b03c903ae0758153843617b2075c13d03b218340a980eb0b61054e10d80f9038a0d8c1b781ff08a207fc08385df0bca184c21f82190a4a24bc07981530951084e0db8212827b04f422a83fa8427084c2c5849082ab179421f860c82a70f340aa815311810f3641e81511089086e1e6845504360fea22ac00d002609dc03443cd843604f200ec01d043a00740f18109001a004c08383cd07f5007600e83050bf50076348800d003a0b1c061836306de0fa422a85e50bda184c221846b0c2e081c1ec446b82122204009801d08da033c2f48879019606dc2ff846b11490f661ec823e8d2302d42f2455b830a083a1f4c1ff13690f662ce851514190c6e1f484bf06360f620dec9cd0975046e08d81bc813b156c406880f013a20e2346c07700ea1baa344c6b90d121a341ef869081bb21ec40a88ad01ba21da43dc87b1022036c444487b81b2035c40f407f801e001c03f40ed865a01d4076447781ba036c43d447188ee11c41b849bb8496098a4a1c20703ae268c27b89428b27075c2c989d8932b10fc0e98994807f008401f89c7023111b6236839088f7266c266847a80db0f5403682828afb15f44dd49cd8afa27321f6c57d07d905762be815c88cf15f4233440d8afa10324dcc57d137126fe2be89be889315f422443718afa0dc200fc57d003d255616d8954848300cc1204a1d8e9e0f843a946cd872e1b3250dc3ab02df05bc20e470580161c1250cc17f0429285e154892089730d1c25c4a15832a10ba303c155029e23722bec34b0afa181a167c327057602d41674a13830a028a508c25f1045139e4ec80b309cd25161068944869725141a58956941f038c2748527042528360e88212936b07cc07c49419282))) (q (ReplayFast.packedGroup 6 0x103c0de447181961d1a235c0b113dd119e065874288cb110c4bc445d83b206ea22ac69b03aa1aca228c0cb0cd90f8e0f6866a871b117c3aa41e98196273c22d875481eb0f8c0c0838d03d203d2208c7c307be1f021dec4110779113610387a88893264c29740f5938201e407a444580ee16d21dec3bd085d10e6346866500f21a4a1e0c3c10d05063e0eb818e82cb06440b2426984d21622210c2050e55101610282070e5d0e4e3618697080a1b1a01fc39d007d0036205800c847b108448f4209841222ba0b2c3f913ed045e033823d04f1009646f8921117a214c48e88d1118a00941c98165022d0dbe1b7872a886f0f0c00f440d9122035c458440788821e5a1a4c863013221220afc34902bd0fee03789b687cf0d8423f43d78436142215fc2bf08ea10e21e0c78d01161cba18dc31b10e101fe03f802c874710bc14b841c86e3022c3c2436f81161e221b6c75b01161c821b4c19113d10d8e10382030ea90d6e10182050f950d6621e84aa86af13dc4e841a983aa06a2194c6a306521b221a6c9c90cbe02c434f434583ae10da19ec3d714090c8e1a28323067a1f8a112c2250f290d1619181d703a21f5a19ec1d50fa90ce606b88b8865b0cb43ed87f308861fba196c7f10fba10f43ec43298d9e110c3504323839e0d8a18dc8df0132214a160c08b10e10aae4148937142223ea04bc83310e2025c4294289857e10e2113c01705822642112c443087a1cf210dc011000e030a10ac00503e60662104c0d7111906860d0842c83e3214442682c9107502de0e989d3016e13c40f3868e83d70b442bf8528833303e40ff800482bb057425d419388ca0c820c7c441035103861b0896681471c2430d870a806b1fe43fb845d0fc900163cf8005031e028c01a8679141207ac38c867902fe064c3cd82b301c1064e0bf8193042a148c2cf819883d71c640bf81eb0a52134403e8347097e10043cd83e1084507ae10a81eb08da0892002c18f000a00d20f5c21903ae1e720c7c18f0069069e1a1859883331e844ed87868327081c3d040a3806a2824394867902f608144e8852909be064c3c3808b01461dbc3ce830303ae1d843c741938a52137c183878713661dba051c0610145001633c877d046e1c62000c0010009060e000835a813f000426340359412060c0cc86df006a0c1c10440358dbe00d40f68226806b28240d3809f03de19e436f832f094207b40c984f509be00d20c6c98501a1028621883db043607c201ac1ed00fa063433c87a10ede1c6439c806100e6028404381e3131e00d43a64193865e267447e87b0813f07ac50481a70dbe064c104867903de027a111c7110059027e39487870ede1c64111808b00c2027a0c9c2b30cf20a240c987290f0e1e8428987188327064c1fc89e885130acc1a380c507222574207849501d6065421841a7834e1b7a11cc1db0b4d089e3ce88850e71069e33c879b0a92069a104c3030f3a136c3c741eb8efa1b7c33c846909ea151c0f78719051a1e1a0d3c1ef0e3105e60bc81470a21066607c8183941203dc3af4169880e022c0c140e582f608140a3816913a900d64ce84d3016203941048199038e069c01a81ea844b080c3a642238e3205e43944221839e265a0f8c841094d039e103820b02ee1aea070c18b11bd00060f8800101c207c41918227044a07cc07384a101ca0a244b640e781c20aac0f880e106460d342b384f113b2191c2b485410442088c2de84690d4a18f411c863a8003039c00042e9878210c2168c339008a12ba0e4c199039202da165c40b0635099e10286948033074400c41af87c206ba11cc23904cd0aae19e863e85130cf42fc4001800204020f8c1f10b7d099e1108227044a201c402896c83e307c400080fe84c702d40e88a0e843f00cc4d440e180021812052c0b50149000600085ef01c218641c8845903e6087c30083fb0c2a039419784a104c60cfc2fc4263844e088c14440e1800217bc1fd80e103e6098c197861484c70394251821f088a08841138223044a18042f885af0682018428e853d04c5087e2d782fd0bfa087c133855509f2276410f426786520db210fc21f01c20c0422285d70b9a0d1429e855104ce07cc2ed42678442089c165421f81ee038600085ee819b050c10f8140814b1104168400387460f3a000c4450be2111405285f504ce0acc20f833101c2121c110800300020d5c1ac82231222241c06a89dd0b4a249445e88d1036e0e4430c820705d2115406682fd05da138c2fe82910a420dbc1f3891e84cf0384243860b076e0d5411082231222241c133891c81c302942fa80e10602183a070c5af01c20acc22282230be201844888581106503862d7860b0c1e0cb42f584450be2072c07082ab0c321314300432d88da0aac30c40e180c2032c1a280e109da1512145c24f075a0cb2052c40d0c3202942df828b0b5d0a261b48558814b0294144432d881e12e2052c347065a02942228309135e0d1c20985af0bc605ec1028371041e072c2f54371888a14a42a085f1068b088411186a4865b0cb4182860e865b11241a3832b03ee12f422c89950bcd0a26144860a814b0bf4180840d014a194c324844d06de17740ff8654814b0cb417e8301068a104c1b8845108ce0a2c22285d10b9a17141b7817b08d602940fe80770b850dc619683450826257c17e8301088a) (q (ReplayFast.packedGroup 6 0x55c3cc834700fa1c9c2bb81fb0e2e0dc44f280e482af055c0c5826103ae1e140d38217080205cc3a5415782ae19da130c67702fe097e084871682af1c9c0ab878484bb03dc36e425b84b6061433b425b8f7a1e1212cc2331205095e12c83ba846b096411a424d84b20932022c2610089092e12f8044848f0974022423384b6011210ec3b70089074e21c81d282b306440ac421187320e3a107c20704210816258839282cf131418640438086059a101c38504e902f600880bc81531c14054406180c201120f5c1f701f1074e20187be80eb01d418941cd88aa05f60e881d70d4105e61b7867e82bb0e2c2c34155849601120a6c48f048d051e168867881db282c07540e9877a095a05bc27905560112045c233008901ce1a0845b1361011602280b701161b64039877713ea03b2039c333016e022c36c80b101d207f40398714816f02dc076c1ed0e6501ce0398670816f03b423c841301161b640a680b681db03b405b84a5000a02dc279855305a61db2076c4790602022c36c80b709f2167449d8774816f07cc3bb4045808a1d5a045c0450eae03dc23c404587be1de42bb815d008a107c2bc80b702aa15e404580b78eea05740768045016e05f40eb82190a4a1ddc0a381f50921051e0228777028e1c520aec20d07b103b605b8722808b02dc3918579008a1dcc05b8093056619c4160876a808b05743ba80450db219c405b87230ed208140bd81ff0eee0cac16a84e2808b19c43b480ed0e8a05743ba846909e214940bc8045040a05ec0eb820e808b057405b83df0fa601143e7417988d213e42ce815d0eea02dc13387d1046e24ec3d681f50f9103b6101815d0eea0734076817b041e149427884690ed103b60ae8775039a080c05b80ed0f9905762bb846f0af2022c23783e90eee05e42bc4159868e0872022c04512be0c2205bc3df0ef212ac2bc807d0ee6060433880b70eee08dc2a487690db2111404585250eea24bc0ac84e2816f12ac2bc807d0ee606041a381ff03f212fc25e86d90e6610041d3841501ea1da40ae8775016e074c3b681eb043112ae38a84dd0af211bc0fe807d0ce21dcc0c281f50eee0cbc42f873288df0f7c3bc44458af212ac10c874503ae11b43ba43df888a081c2bc820d0ce21c543b58a190686148c2cf83df0e8a153c2378775060206621efc2070ed60d0c33884450e2a2864291859f096a10040ab872307be1dcc0c5817287f30fe4083436985660fe41b444458b1e1372209c3050ee90f7e33889fd0ed50d5e45388a90912228a199c1f90e650c4e32c84450dd901d603a868484170ccc4f3410183fe07cc4ad810082f312940aa834708260c0410a846d060a1d140e582030ed219c43b6872302f6083c292850b0aa205e4169871503ea1cca045c46d0e8a080c182808b041607ec3b683df0e29082e0ff877681170c04236834701a616543b9867108260acc391876b0126022c42d415588da1d1410187770ee61da40aa867082af0d5c1054147925e0f842568313040a051c0ab84e383ee1cca248c49109bb07ec36c438f871e1c02029c05312710ab60a382ac89ab0a0c17642cb88b60b2a269c0cb0e91131e38684410e0d1246442873285130a2450080d08807052c248840287a70f4c477841c82cf0e6c0b344bb86fe0432175c44505d601cc37e4437877e10da1a6c45301820d3419488a6868b0d1435981cb0d5112e61a6844508e912be45f883501ae228a238c26d0b010c3e238877c861b093c1d683a90971037e06f830d061d111e22385568957080c0e5855a86330c643e344a7880e0892248c43900e61c0a247c385071610c213ac275006609121a5c34b0f2111e61a5877088ef0d2c33d4473906623d409a88de80af015c025827888cb07bc07c410983de04220c9c3910326031222fc45f0f31101e2038737087a1cfa203c43f080d08464d285a90a2a0842112c2250f4d0f7e193898686331f141f083df0f750b46168831888bf1e4c4ed878486e30dc433b440f881e1a02221c36d0cdd103e396808b0f150fd60e883f485d71b9c3db40a385d6028a18cc3190da10dc61b8872687df0f0c1f741c78196071a1acc40f085d0bae175870f08be1bea11fc327047d0b4e1938464827b0c9c1ac4029805204f20a9c153118908fe221823f129a0b4a204c2070f190dae374836a880710e435f4393872610242018698888f26b42c8438d88b60e32175c46105d50c8647482e711e50ba641382e7106d0ac624c81b0841324a448982e7117d06861048320823b0ac41de80eb05d20682046c8bd011a23d202dc11d00ca016a1f7c3f3086101d603a80730f5d0cee21e86f0841311dc1044231827e08c40894321902e208406c881285d30ac4174431988be1ab2175c45b0df10b4622d84610d510b2e22f87ea837b1fe422f87e682af12840ab40bd800e02f2022c2cb037a011206fc0b101be0c3c17584e4857b0a0400e415d8676057415e832107de007a15ec447063105761b2841702b90a960e582bc808b0b2c168804507e20a9407d42bd840e14b2152c2a5057911ae1038941134508761c884bf043a11cc23c840b086e10c2225c2a507210df615a844a855b09f4045833f0559071e0e3830f88d62672175c30f05d504f61be813c837b0d740de447f81020b7c068447588ea1bb405a86fe88eb02c405987de837b) (ReplayFast.packedGroup 6 0x41a119c9070466247217dc2fb01a50bfe40a88b5008a22c2058c66101621b3a125c91d1222092c41942cb87aa0ffa119c2331221096e229825a831b0b2c0c642fd8ac610ba11dc23b054d0bd634080b10cad0bb62b7858c8137122404d42df826e247a0abc251049e0d740ab42d784e609020c9c3a1070225f40c9841884430d0c11042d58386079215fc98f133e263c26481c0813710cc04d40cf94020afc06742d38742049a160c2c11131096648c8259121d0b0644a82331121064e12f819300050ae60db893e856f11ec33642b5871210d2035c06b1411061e0c38a088567146c504429d853a2822158c3f9141105660ac8a0882cf059c5044107820e28220c9c19314110abe1be8a0885170a2c504407d80fa2822155c39114110a9e4b78a08818b031450442a5860a282214fc30114110a3617f8a0884d70c1c504425f868e2822129c2af141108f61a98a0884330cd450441b7866228220d6c8df047a24720d2c351141100f60a08145035a00f20d1c9051062011448d418d900211843f4407980f219720b9c0d3034105be0aa84d282c328241aa808c82a70c0c504415185fa282209bc3551411049e01f83ce822b0efc1ac410f82de08c207bc34911a901be07b8a0880d701bc035829e81fb065407c40bd807e251a058c67301620f940f786668163135c05883e281730cdc2844003807e000a042c153105900fe1598385078e282401f81290b4a010e0c68906807f0acc01f83c3078e0f141c388c5070a0e0c1b9890711a2068c015810d09f602540218391018a106c0b083af01aa2442021c0950706248c1c0891f070e2314081835d06e60214490839b07a2010c0c188710866094c49289110aea0f9a053c02b0229026e1ce8172807f026c158803e81370d5401fc0bd024e04ec1c3838507020f0c1e388c5043200fc146837b09f6025409b403f81fa04ec1c2826b007e1034411403f84d6092407e8381078e0d74053803f036e035c44d403f824e09ac05380fd070e04ec1c28219118a02f41c183c7078a0dcc1bd81510a0214d4030809b022a0b1c18482f5007e0b2419c403f90fe21dc01f889c8137026c23b40a781fa0e1c09d83850432231405e8381070620ac4178811102a0dec0a881a50592029c27f810f09c2026c4a880b881fb03f41c388c5017a04ec1c28219078e0e04146837b09f6025412f428d851a23fa12fc0bd024e04ec1c283c3078e04de09b83c707860e1405e812704be232c12388cc84bf25dc0a9841b02c20ebc488415384be240209bc823104a206c0a983af02c2106a07ec3c7078a0b5c1c28381078e0d7407e82a1074a254c50482fd02d903f61e382a4817b04dc09d8385078e0f1415988d7103a0aac13588ab01ae221c16b82a7070a04dc09d83c70566235c40e82ab04d622ac06b888707020d7415080ef074a254c05e833703be0bf407e42b386aa0ac61e182b8813704dc09d83c3078e042404d42a586be0d7415242a786be0d7440e824711b20a961d289530d7a0bb20a9c153104a206c153882c82a7091c12f89771199026e1c38285056e2314045838107060d7404d895b050a0adc045868902a60a940a882ab903a091c46c42a5850a1a2415b841106320bf410a815500c220920a9c25312a60b7c04e409b91ba20ac14683a504a6254c17e886d05be026c0a9868a851b242c123882a850f10fc22441bd88b606f213cc08b120d09d62178053016d06be19381ae84cf241c419804512390986472881f008a23b212fc2471219097624e82b084b7243c4178247120509564ac83ad0981091626386f4843323144e1802b1045085e143884883c7072c0eb87b483bb076422941c7816602d436a41b79216095445b41a791da239411988e8831b20cc123891081ff03fc15a895681ff0ad407f41878896102c25f4173802a06dc231416d81de0cda0abc0070489028638287110319021e0ab87970696021c3ae80f70dba02843ca888503da1cda0abc08703e61d72050c0870eba0d2c0508799068e07cc07b89af098a1e5c36e874b0f1e0cbc0f681c70e6d0286043875d014207cc3cb40a1810e1d741a5825d01421e4c043875d0cee15240ab40a1810e1d741a5867707d21e5c07b86dd01421dec23484f50a8e1e14146815783de1c5a050c3e90f2e0d2c043875d01ee1b7419781950792078c33b82b306020da4217878f0e2e100447e84ef09f2167c2ce84b701421d2a043c34b010e1e540b6879307d20f243cb81570ef60acc13083010f1e05cc3cc820713da0a9425983410a4614943a584590b3e24bc0ee849f096a10ec20083fd095105ce043879502da1e4c1a581570ef60c043c782b300fa0c1c3c2816701260dc40aa886882af0fa40ab416d810e1e5433b834b04b61e641838061010e1e541a5846d098a1d2c3c781cb13e6032c27541578cee1e5c11b825e810f19dc0eb80e50f26061410c85230b3e117c33b80e50f2606140eb82190a4a24bc27880870ef611a44c586dd03fe1e5a043c34b068e19dc0728793030a075c10c852909be055c0438093097e284c0b68061055e237a0abc34b068e19dc0728793030a075c10c852909a208340ab84bf0802108c212821d055e237c07c818703fe1c5c1f0879682af19dc07287930f0a06140eb82190a5213441a5872706e224b443882af043903960eb86770696)))) (q (q (ReplayFast.packedGroup 6 0x11640a8806f02a60a2c10a817903aa05640ab80df0db5056612f8195026e061c0ed803f091e069a0abc4d30f0d01f60bc817302ae054410a81590cea04dc03e817302ae054c0bc81d700c205ec3924173826e03643f686af00fa024c0e0415781f205e424381d702ae004c03e830903fe257c1ad817300c207420abc17903ae03e406c87fd081207fc0ab417b82f611ca0e9c78d01b305e40e980d90f0e250c3ad82010f1622140f68734840305e406c8787128607cc3ad40d983a603640bc8151010e136c4da878a83a71b6c06cc06f01b10746146813711ea20cc09d813501ba10bc4c1823281b31d6c0bc81ff1286085424380d883830db443841b783b60afa0bcc0290f1105ce36083cd0d8905663ad89430f1904b6009841c8243203c433824710d101e603c894303a5047e17780d0822b00a43b240ff888210fc3fd40f78536054c12140278052073407c826d04e609dc07f80f7004e214a07bc0ff1239009e07f891101fe241c1cb80ff083e0ddc01382570ae614cc27e823500ee160c462812d02420abc0fd8230806f23bc031847c802700a407f8013037e087c01b81e501ee097c0c383f102b2070207bc21f037e00a407f803703ca004c12f818700fa024c25f842905560fcc22c838907e205640a980f7065219cc33781b7089e21843358179132a103a07bc093063500de00980370852031201bc3cb043e06fc009807d005203fc0498115027e08c401b8159051a0c8c069821501ee080208ac28d079603fc08a842f043e054c03e81d1023e25cc10d817283a301f4049821f037e004c12f81530052061c15583f10712116411d81cd04a20744196887483a3075c0e8873c84a305e40eb836c8477024c4328179081e14341b842258552218a10fc1bf03d5080601480ff068a114445641e3939e1e720dfc1ed00de054c0b3815300de030401481f300260aac15a84a7114d004e1e581bf01fe004c47a41bf81fe10c40ca8029037e19bc0eb867e837f080407f8431051a08540ca81750856100412f807d0052078c0c3823b037e087c0eb81910e35087e0ca81910e2506fe0a5821f0eca07540df873103f21d9a10fc1d708421cac3c482ad0efd078e03e8093042a065401480d303960db4233885c8397072c0eb8750839f078c3dc81cf0f65080607f843101fb03cc07e41c183b20802009c1c501fe10c40ca8175005207040ff821f0556076422c81530052114c03e809301fe0894253886f0026110a112c1530052114c03e809301fe05e4112886e843f07dc0f241c181fe03f421841bf8eb61d64389834f0e4106de19583250d95068e3c1846b0f010686337867f08d619da03cc2eb0ce601e4343416d836e0a8a0abc7610ffd050e04386810cde0adc33f410d821a159412b40d98eb61e2c3c4820703ae1d840a880e480b3075c0d74029826e00a424d8497093a09ac14f848701b2107c0a1815700b205b40d181a10382087c17f8833008a06fc465421f8576055a0e0c37706ea240a0dfc3950772259400a41a1805212740b7c137123905b609a804f05f9055e014849d028609ac1864143826e00a4152826b093a036406e83070495037609a815d0861036609b8029093a09ac14f82a501ba03640a189a908e2099a0a1c26b053e001c12840d981b204dc1358029093a092a06cc0dd026e00a424e826b054a036206ec13700521274135829f054a03740df891d106601140ab890681bb04dc014849d04d6092c09a81ad005209ac09b849d049604d414f82a5034a08cc05782d700660d84034867d1302004418d82c50531036610f8232815f092c2c38232805304dc014829f04d602bc1d2814302dd00a614f826b015e0e9424a8305033200a419088ac8053050c05780dd04d61254152816d07ae04cc182829f03320e9424c84870052036444a82e7113905b605780dd04d604cc152825d03ee02e20b3c1c7010d037614f826b015e0e940a18042815f02bc0a1830504d60a7c15281a1016e098402c819913ba0bfc06c80db0196037412883ad02ce0cdc0b681a30382127c0ff82b3010e0b943aa8753087609ec251832710060c5213cc0b30581068614f847104d6050c11940af826e0b240d0826b053e02bc0a182a5075a01640e0830f04f2021a164c0af057709ac4ee41bf853e11c20d0c26b053e02bc0a182c908e204dc17f40af834204dc45e826b028604dc02180af026e068413582a501720232057c313092a04dc0d0814304d60a7c1528087015e022c18781c10252010a057c313053e12540d080af037e0c3a057c143092a0a7c1828199063202bc15280870576032c0ff8325037e1d4c16685530b2e262c1e4874e86330c6417388e301b2223a18cc8e701b2224a189c26b02860c3609b82328407022c47d41a1828609ac09b816f80860a7c382826b12c1050e1838305028606841358033026e0a7c0cc806912c2013422e891102de22f20d0c14304d600cc4b082a504d600cc09b8069043602320a1c143026e0c1c135824a82870a94138820302860682183c29f054a09ac0ab42c9853e09ac1d24029917221dc45888c5117610cc1648028860b07b403782a50182058414f826b0ada0a7c09b814304d60bec0214143853e1c1413582a50dee050a181c1ed01810c064488811048e22520a1c2a505e2050c38280d3037224cc24f4107832a) (q (ReplayFast.packedGroup 6 0x24007827304ca062c0ca8153112e23ac01d81d9018616840488042804b0024007827304ca00cc0ca81990796004c014848102f2082407480db03d206540048029083e245c47c839702560794464819f00420092007c19501f2003c07e8009032a00cc0cc82a707ee10a40fb803e808700cc0cc8009002600a409b8097023100fe0c58093032206540148137005a00fc04b81cc807f00340048153026e025c0048013005200fa016c195001204d41368027005900fe33380df0cd2039c341400f8322003c0798082801f00fc09b8853001200cc0ca8199002607fc007403f801200fc0198195033206440ba8153002600a409b80870092214c02180770cde04c41e6868080870024009871f13ae1c4a01fc195032200a438d80650cfd00e60048153079600a442c88550916122442581dd10ad00ce14680088063051c06a402f826e0c6a004c009021e021a007c195032200a403c836a801304dc0198039007e002409c8042801300fc01c8045058e00a409b800901f207cc0f684a704b5002601c8009026e003c150804508ca088a007c033084e00241df8039009e08f40078281007e04dc00a89110086012c047802e801f069409b80ed05390026004823d0062013a004c1a5047a013c01f803900660f0c02282c7026e0c74036813d137a0cf411682270506002400780bf00d20c0404e80b3139207e408881590cc501b6006803f007200cc09b814d136e0fec0368009001e01a40428121013a0aa41018672809f0b1c06e403f858e033201cc015008a0b1c01982290dee00e401f843701f2001c005802903e607b406882f908a6033a01fc13704fe0fac0b64033808a0b1c05d803f048200cc4d4810701f100fe02282c7017602e40a580bb015e0b1c01f820b01ba0c344c4804f06ca01a400484d4807f00fc05d82c7005204dc1b38989046500fe05780b3016a01141638029026e01d40fe81f508ea00fc045890280eb0b1c09b80af008a02ec03f80b903e201d40f680f8815f011416380bb026e039415083f3015d052e09b889e81cb052c11140cd802a0bdc06e40bb858e039417880bb0b4a033402280f881cb04dc13340bb826e092a022c1ff008902be06e801505ee02ba022c13701ca018405d8045002a25c441940af826e02ba08fc13704e9011e09b83a28047011c01140d580520352055c0ab023d00b609b802c82bb04dc1f7411784a6045a08ec18b0239053e09b83bc829b109c0c940a786fe029a0a5c1910561050e09b8296827b04dc216412f826e10ba022c01312be011205dc0bb01ca01840878029010e04bc0fd814302fe098c0fb873f027a1cf20a1c71b079a1c72097c02900de043c04380e500c21d943b3812f03ee1cc2097c32703aa02d4297854b01c502ee087802900de079c04380bb0eca1d9c21e899b0b2e14640fb81a90e6102ee014820706c6101422687ab03ae143400c845901761d02072c06f01ca04bc098c66f040e1a0a097c10f00de00a4184895f02850396014810f00de1a04072866e825315b400a41198cde19fc4a1868280cb01943b2410f82a20116022810f021b04dc48840e58cfe0f3407241019356262a07fc189131d03be0f4817881d30ba40b940dd80520c2206ac481026e2492026c0d3009a19e204dc137051a03a204ac1370299023609b842a80cf19fc38d80658f4e08dc3bf404d88a205e2024c77f03461d62022c98d002900760338065003900d63bf81bd0069008e29c8095073e008a018c2f3002900b600688e9044a23c2012c3790219008e08c80cb0499005609b8023002a009409c8133025200b42848049009e244448388c511be234443881630296053c0778852805b0054012813b0119009600a80230466013c0348509005a00c40468983026a0494012402f801a285c43840238046005409b803304d201a44c0804d005e04d409d809b008a04ec09a803300d200444c082db12aa057406e81df035a0c2c07f409b802a00cc16c8068808b01144618897119e21ac48a89130136236a022c04510e2227c4688923118a237c04dc2ed0ad50116493887311a6231c45188e10b1a0e7c18b402f82c20b7400a803300d201340088137008a026c0a8815d005e030c014891f020201bc0fa81bb11ea073c0da8a1c813700a44bf4045802a00cc13482dd004604dc13880151302107c034804d02f204fc0ca818b008a043c14f88f503760d141288870808b230c47588cf122624541bc848d0421008e00a82f1025e0b6c0b04015826e00541d8824b004620cc0bc8045120e0354492809b1396248a04dc13100520c2417085a501362342098c151049d008e00a83b104960d744198045120e08ac4fc40159066247400a827113f5005602180d5124a0e940a885a511a2140c483802302f2036c4fd801511ea086c2838131033e13f425d88c482f304dc45e417384de22f2077c0ef0445056633982cb0cce0f9416f410f821e08520abc1371065043e0aa800c81ff0c6c33e40df8d6e1ac435986b5087a116c4d340d9826e285203ec8ef021d00fe122845706761bca006c0d90f1a037c03e819502f2121c09b81bf018a0aac0f98309001a035424781ed007e055c22980ff04b1055e09b807d032a037c0bc8487037e0c24062800d091e0aac06a806f03da00fc06087e104f21bba06fc07d03da1cd403e81d30556) (ReplayFast.packedGroup 6 0x6840fe86808013001433e81810cfe275c34140078012001c3374003800a06940a9821d000609540aa830d03c22422003c00712be01bc0f9802903b600340a981ed069900361558459001d001e014867f001a054c03780870cae136c003400d8d06003433c845b03b6003e0028029026e005417d856d049602f4492400d834a1a0c1468137002a0bbc15c80050cfa005410e893d000a00a448e82d301fe0814490400980121a0c006828d0099003602682ab05f20052005c0290cfd002633780290cfe00a4258803100de054400581fd0012199a005c00d0cb6002c353400d8cea021c11086808017136c3554009800a19f432b86750cda111c003c1f30d01001600380090316001414680d300a2263a003c00703fe0044003800b001e07ec006806f026e00241468199000a15840a9802903ee114c0098097026a009c25388f6802700240098029026219bc0be832900e6019a008c007001e07ec037813700120a340028561063619a4333866f02ee237a007c00b000a04dc004828d0e0a054c1e5847f032204bc04a80570156003a006c00b000a04dc004828d0ac20f2c0098683001a11fc0c889ff009602ac097800f834a01ec003400d826e001c037800900261a0c005828d000a158418d8011012e10a409a82730f06085c0fb802680170024009800b078200240028137051a1584438400b834a0014003813700120864006816500de0f2c005808d001e004414a80f700ae02ac18f401180120f2c0978005026e001c1468561012e07dc016400f8cd2199c073866e801706940028007026e002410c828d0ac20594037819902a6004c01484c3045e113c18f88df0852002c1498273012e0684340400b800e002407982a6800f03e4004828d0012065415783cb01b226d400281530052034c38281db03da07bc4b58453046202840dc805507560a2407580070072001406981ef03b600241e58195055e07b411881b902a600a44da845301b20eac02a828901d602842b08137063602c2003c00902a60f2c014836b09720d5a002c00b01f200cc004800f0036002c0028137000e00444f18017002600a40ed8031011e0c6a002c00b000a03e411c80050016003c00482af000e006c0a78153004203e40f789e30076021a002c01b00120f2c0078143001604bc0198013005204dc0488047057e0e9c00281fd03e60072002c01b00120f2c0078143025e004c02383a701220afc09b8011006624e4006801f000900860fc80fb01820b0c056400b83fe002c01982150036004400b80090796003c0a1812f002600a409b800d011e24e415f80208017001c00d800b02120202005c06f001e001c00481530036002c04a80330796009408f8042804b00a403781f703ca00cc0038009001e0abc009812503f600dc0e1401b80120f2c007812f055e001c00d8109004a002400981ff07a50096012869d01f200940038109001200bc00782af0796050c097801303da07cc03e402f80120f2c0078143025e004c0db80f8804b00940fe802f00660014004802902a600d40bc80cb03c6119c3a980870396143201ac009002600cc002802901dd00be01981fd000a001c004800f055e0f6c009802900de03540188035031a046c05140258036001c0078009055e0f2c097801307d20f4a00ec01d028e0d14479401d801e001c041802e80370694003800f00120abc1e58143025e08f40098029029e00741fd8a1b004a07f40fc83f10462006c0f982d4804b0024019800f055e001c00e8013079604bc0a18a1b005200940e18109006d00960d280330012054c11e800f055e001c00e83fb004a018c162831e8077002400782af079604bc0038485071600a40a9897500660014009813700de07b406a80c1071a0dac0f840258012004c1e5812f0286286c157802902b607d409f81ef03c900760078033003a253c0b8401d82120072010c481003f00940048013005200cc2408007001e0abc1ed8917000a0cfc0048013005204dc01a82d1031a09f4250832b10d2202446c88b301320b8c2ae401d801e00744c78021003e0024009802902f207a448b4021803a00cc01d401f8066085200ec00f0012001c1578033002600a4240803704720f62003c1a5001e00241e58143025e08f4019813702ca057410a80070492045c00f8021029e0074012805b057a006a00ec0090796004c50d801d04e600f2010c00900660f2c007812f0042001c01dc215026e009200ec009079604dc05b806b0039007e0038009001e00cc10a83cb025e04dc00f83a7004b05e41738924803f0694019800704920024007815d0796050c11e8153002600a400f804705860c7c0568025090203c42d34007801e00241e5810d006609b4157821502ca00ec04d894f000e05040a2811303b200cc00483cb001e04bc029826d026e05e44ff84508077003c00483cb025e0ea40a1812c804b002408e800f055e0fdc1e58153005204dc1408291016e00745008453004707b40f540218012004c0148022801f0024007827302ae05e409b80db004223d2011c4c31341008601d817901ae00cc00481950332031c0648025001e09cc0a983cb024604ac0ec8023004203c425740238012054c078887c8043035c0048153083e040c010821306f201042b9857109fa027c011810b00e2220c2d0883e807705e406d80d7004a))) (q (ReplayFast.packedGroup 5 0x7cc2294005800a05440944005800201bc00081f30052001c043800d001602e400781c50012001409983670362004639f84db0da9003e0058001001e1b540ef801e801f021c02e84e6801b001c00784db0035002e01480070172021c000819f03aa02d42208453111604ec0ed88a1043a003c0e4801680030004001c153006a0544005400187da0f6404380010026000c0fb800e8007001c0eb80030a4a24bc4cd81f70dc90006003801d010e0f6420380010ece1cc43ac80b5047e0b3c010808a8003001c00083250022006c39f800d016a00940174011800e075c00c899b004e004200ec00707b200c42038285010e004c000c001003600640084001800e075c0068003005e1494293850b0a2e154449784e9099e266c24986110e7e0ecc1da80b5014a063c0d580e30336067426c802b003a14c429b80010306132c08583dd0059004e00383d90062021c3b3873100260c9c16781d5050e0854146821c806307d4003808707b20fb40fb86d30dca1b5c02c800e805f001c01a81d70012055c09d801e804f1334001402587ea15545018021851a085200fc13711e9002e00a856d02ad00260048007800e083407c81ff0052001c00f800b001a00da00fc029004e002c01487a7000e083400f8199001a00940e581af004100960af8401032e0c9c010c151010d007e0fd800b000e0034014802105c21e9c3c4871b00621cac01883e1050a04dc062891f11be0aac2008417005e05ac0128033062224c4241890711a2231400f83270366029c2828104804f07ec38d4021804200a43bf802703fa1e9a01bc7a90f7a1e22013c0290016009c0fd86e2804300a400580070efe1c6c07a80210dc607fc3d34003940e000a002c005024d00d6030800280670014070403182d2000a017c00512d100b60a48002804f27c40014025800a252a010c2370005007e0448002803b017c001401b800a1e9200bc0050e9d004e00287628023001439d400f800a1b82006c1850005002e01480050f45001e002800700521e8a003c00700de0452003c0f9000600a437181ef0e3615240f987a68007001c337800300de07cc17a40078016001433e800d000a000c33e86730202001a006c1810212199a004c21d02dd001e2bb81ff0d01000e33a8007041a002c1ec80090cce000c002867d0d020164043400983fa001c33a86810006021c00c81f50cd5000e002800b001200a433e8151000619e2004c0290cfe001433e8007041a00240cc8151026219d4043868303ae164c107865703f6199a004c0050012001c1068131005219f433f821d0d06075c14740098052001c14686790012199c0a9820d0d06) (q (ReplayFast.packedGroup 2 0x4dc444400b800201bc0e34007800207cc0f6800703aa021c000806f0021002601180090182054c0118009001602a400a400b804600240a880c0801301bc0004005800e0014000800903e6002c0f68407114e00040f6806f000a059a005c00100de001418140098052000400281ed001100160a980048013) (ReplayFast.packedGroup 1 0x4dc004800513f6000400280d3051a001a000c0030001001e01a8832800300040f680070002076c043800b0012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14091 : (runProg 6 (evenMask 217) (s14091,get4 s14091 0) p14091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h15 h40 h64 h72 h76 h79 h80 h84 h94 h103 h108 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14091 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z5872,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u94 Z1552 94),Z2787,(R (R Z4231 u15 15) u79 79)⟩,⟨⟨(R Z296 u72 72),Z7224,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u109 Z1906 109),Z3048,(R (R (R Z4782 u15 15) u72 72) u79 79)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z7744 u40 40),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,(R u108 Z2274 108),Z3495,Z5162⟩,⟨Z1216,(R u113 Z2549 113),Z3830,(R (R Z5283 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6838 u64 64) u128 128),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u49 (R u1 Z1669 1) 49),Z2853,Z4334⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z7280,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1973,(R u45 (R u29 Z3115 29) 45),(R Z4835 u72 72)⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z7814 u40 40) u64 64) u128 128),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u45 Z2332 45),Z3613,(R (R Z5224 u15 15) u79 79)⟩,⟨Z1316,(R u113 Z2602 113),Z3881,(R (R Z5302 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6971,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1760,Z2962,Z4659⟩,⟨⟨(R Z508 u76 76),Z7509,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u109 Z2122 109),(R (R Z3263 u95 95) u125 125),(R (R Z4876 u72 72) u103 103)⟩,⟨(R u84 Z1038 84),(R u45 Z2394 45),Z3656,(R (R Z5246 u15 15) u79 79)⟩,⟨(R Z1410 u89 89),Z2666,Z4130,(R Z5484 u103 103)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z7115,(R u12 Z159 12),(R u12 Z159 12)⟩,Z1834,Z3018,(R Z4765 u72 72)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z7677 u64 64) u128 128),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,Z2189,Z3417,(R (R Z5069 u15 15) u79 79)⟩,⟨Z1148,(R u113 Z2508 113),Z3737,(R (R Z5263 u15 15) u79 79)⟩,⟨(R u84 Z1454 84),Z2749,(R (R Z4198 u15 15) u79 79),(R Z5625 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6569 u40 40),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u29 Z1566 29),Z2807,(R (R Z4238 u15 15) u79 79)⟩,⟨⟨Z307,(R Z7240 u40 40),Z307,Z307⟩,(R Z1945 u40 40),Z3054,(R Z4804 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7770 u40 40),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u108 (R Z2292 u76 76) 108),Z3506,Z5180⟩,⟨(R u84 Z1232 84),(R u113 Z2553 113),Z3861,(R (R (R Z5289 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6857 u40 40),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u113 (R u65 Z1695 65) 113),Z2870,Z4358⟩,⟨⟨(R u65 Z434 65),(R (R Z7292 u64 64) u128 128),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1996,(R (R Z3180 u30 30) u64 64),(R Z4846 u72 72)⟩,⟨⟨(R u84 Z1025 84),(R (R Z7842 u64 64) u128 128),(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u45 Z2336 45),Z3617,(R (R Z5229 u15 15) u79 79)⟩,⟨(R Z1330 u30 30),(R u113 Z2613 113),Z3886,(R (R Z5311 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6984 u40 40),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1765,Z2978,Z4671⟩,⟨⟨(R u12 Z521 12),(R (R Z7566 u64 64) u128 128),(R u12 Z521 12),(R u12 Z521 12)⟩,Z2156,Z3320,(R Z4886 u72 72)⟩,⟨(R u29 Z1050 29),(R u109 Z2420 109),Z3677,(R (R (R Z5250 u15 15) u79 79) u103 103)⟩,⟨Z1417,(R u84 Z2672 84),Z4146,Z5511⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z7137 u40 40),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1848,Z3030,(R (R (R Z4770 u15 15) u72 72) u79 79)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z7697 u40 40),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R Z2210 u44 44),Z3434,Z5099⟩,⟨Z1172,(R u113 Z2514 113),Z3761,(R (R Z5268 u15 15) u79 79)⟩,⟨(R u29 Z1474 29),Z2762,(R (R Z4206 u15 15) u79 79),Z5705⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6756 u40 40),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1628 u30 30) u64 64),Z2820,(R (R Z4245 u15 15) u79 79)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z7249 u40 40),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1956,(R (R Z3077 u44 44) u64 64),(R Z4811 u72 72)⟩,⟨⟨(R u84 Z920 84),(R (R (R Z7775 u40 40) u64 64) u128 128),(R u84 Z920 84),(R u84 Z920 84)⟩,(R u45 Z2299 45),Z3536,(R (R Z5208 u15 15) u79 79)⟩,⟨(R u84 Z1240 84),(R u113 Z2558 113),Z3873,(R (R Z5293 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6861 u40 40),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1712,(R Z2892 u128 128),Z4503⟩,⟨⟨(R u12 Z471 12),(R Z7354 u40 40),(R u12 Z471 12),(R u12 Z471 12)⟩,Z2068,Z3211,(R Z4852 u72 72)⟩,⟨(R u84 Z1030 84),(R u109 Z2357 109),Z3632,(R (R Z5236 u15 15) u79 79)⟩,⟨(R Z1357 u89 89),Z2628,(R Z3990 u72 72),Z5437⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7013 u40 40),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1813 u103 103),Z2994,Z4722⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R (R Z7611 u40 40) u64 64) u128 128),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R Z2160 u44 44),Z3335,(R Z4902 u72 72)⟩,⟨Z1108,(R u108 (R u80 Z2468 80) 108),Z3708,(R (R Z5255 u15 15) u79 79)⟩,⟨(R u12 Z1425 12),(R u49 Z2682 49),Z4163,Z5549⟩⟩,⟨⟨⟨Z250,(R (R (R Z7151 u40 40) u64 64) u128 128),Z250,Z250⟩,(R u108 Z1858 108),Z3037,(R (R (R Z4774 u15 15) u72 72) u79 79)⟩,⟨⟨(R u94 (R u80 Z709 80) 94),(R Z7708 u40 40),(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,(R u108 Z2220 108),Z3452,Z5120⟩,⟨(R (R Z1195 u85 85) u95 95),(R u113 Z2521 113),Z3793,(R (R Z5272 u15 15) u79 79)⟩,⟨(R u94 (R u93 Z1529 93) 94),Z2771,(R (R Z4215 u15 15) u79 79),Z5736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6806,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R Z1632 u16 16) u30 30) u64 64),(R Z2834 u103 103),(R (R Z4251 u15 15) u79 79)⟩,⟨⟨Z356,(R Z7266 u40 40),Z356,Z356⟩,Z1968,(R u108 Z3092 108),(R Z4822 u72 72)⟩,⟨⟨(R Z960 u20 20),(R Z7805 u40 40),(R Z960 u20 20),(R Z960 u20 20)⟩,(R u109 Z2318 109),Z3566,(R (R Z5216 u15 15) u79 79)⟩,⟨(R u29 Z1255 29),(R u49 Z2579 49),Z3877,(R (R Z5297 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6893 u40 40),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1749,(R (R Z2942 u89 89) u125 125),Z4579⟩,⟨⟨Z484,(R Z7374 u40 40),Z484,Z484⟩,(R (R Z2081 u72 72) u103 103),(R (R Z3258 u125 125) u128 128),(R Z4872 u72 72)⟩,⟨(R u84 Z1034 84),(R u109 Z2361 109),Z3642,(R (R Z5241 u15 15) u79 79)⟩,⟨Z1406,(R Z2650 u20 20),(R Z4023 u72 72),Z5461⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7036 u64 64) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1818,Z2999,(R Z4755 u72 72)⟩,⟨⟨(R u12 Z568 12),(R Z7652 u40 40),(R u12 Z568 12),(R u12 Z568 12)⟩,(R u108 Z2176 108),Z3359,(R (R Z5063 u15 15) u79 79)⟩,⟨(R Z1119 u30 30),(R u49 Z2500 49),Z3718,(R (R Z5259 u15 15) u79 79)⟩,⟨(R u84 Z1441 84),(R (R Z2731 u85 85) u125 125),Z4182,Z5601⟩⟩,⟨⟨⟨Z267,Z7185,Z267,Z267⟩,Z1867,Z3043,(R (R (R Z4778 u15 15) u72 72) u79 79)⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R Z7732 u64 64) u128 128),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,(R u108 Z2225 108),Z3458,Z5135⟩,⟨Z1204,(R u49 Z2526 49),Z3823,(R (R Z5276 u15 15) u79 79)⟩,⟨(R u94 (R u93 Z1533 93) 94),Z2776,(R (R (R Z4223 u15 15) u79 79) u103 103),Z5806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5997 u40 40),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u29 Z1554 29),Z2795,(R (R Z4234 u15 15) u79 79)⟩,⟨⟨(R Z297 u72 72),(R (R Z7226 u64 64) u128 128),(R Z297 u72 72),(R Z297 u72 72)⟩,(R Z1920 u103 103),Z3049,(R (R (R Z4783 u15 15) u72 72) u79 79)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7745 u40 40),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u108 Z2279 108),Z3496,Z5164⟩,⟨Z1217,(R u113 Z2550 113),Z3847,(R (R Z5284 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6840 u40 40),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2864 u40 40) u64 64),(R Z4338 u103 103)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z7282 u64 64) u128 128),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,Z1974,(R u45 (R u29 Z3121 29) 45),(R Z4836 u72 72)⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z7816 u40 40) u64 64) u128 128),(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u45 Z2333 45),Z3614,(R (R Z5225 u15 15) u79 79)⟩,⟨Z1322,(R u113 Z2603 113),Z3883,(R (R Z5307 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6974 u40 40),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1761,Z2965,Z4663⟩,⟨⟨(R Z509 u76 76),(R (R Z7538 u64 64) u128 128),(R Z509 u76 76),(R Z509 u76 76)⟩,(R u109 Z2128 109),Z3317,(R (R Z4879 u72 72) u103 103)⟩,⟨(R u84 Z1039 84),(R u45 Z2396 45),Z3658,(R (R Z5247 u15 15) u79 79)⟩,⟨(R (R Z1412 u89 89) u95 95),(R u84 Z2667 84),Z4131,(R Z5486 u103 103)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z7120 u40 40),(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1840 u40 40) u44 44),Z3023,(R Z4766 u72 72)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z7688,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,Z2205,Z3424,(R (R Z5070 u15 15) u79 79)⟩,⟨Z1154,(R u113 Z2510 113),Z3738,(R (R Z5264 u15 15) u79 79)⟩,⟨(R u84 Z1457 84),Z2750,(R (R Z4199 u15 15) u79 79),Z5660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z6625 u40 40) u64 64) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u29 Z1568 29),Z2815,(R (R Z4239 u15 15) u79 79)⟩,⟨⟨Z310,Z7245,Z310,Z310⟩,(R Z1946 u40 40),Z3061,(R Z4806 u72 72)⟩,⟨⟨(R Z906 u20 20),(R Z7771 u40 40),(R Z906 u20 20),(R Z906 u20 20)⟩,(R u108 (R Z2294 u76 76) 108),Z3528,Z5182⟩,⟨(R u84 Z1234 84),(R u113 Z2554 113),Z3864,(R (R (R Z5290 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6858 u40 40),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u113 (R u65 Z1701 65) 113),(R Z2887 u128 128),Z4362⟩,⟨⟨(R u65 Z447 65),(R Z7335 u40 40),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1998 u40 40),(R (R Z3181 u30 30) u64 64),(R Z4847 u72 72)⟩,⟨⟨(R u84 Z1026 84),(R (R Z7847 u64 64) u128 128),(R u84 Z1026 84),(R u84 Z1026 84)⟩,(R u45 Z2337 45),Z3618,(R (R Z5232 u15 15) u79 79)⟩,⟨(R Z1333 u30 30),(R u113 Z2614 113),(R Z3979 u72 72),(R (R Z5312 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6991 u64 64) u128 128),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1770,Z2983,Z4686⟩,⟨⟨(R u12 Z522 12),(R Z7589 u40 40),(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z2157 u44 44),Z3328,(R Z4887 u72 72)⟩,⟨Z1095,Z2435,Z3680,(R (R Z5251 u15 15) u79 79)⟩,⟨(R u12 Z1419 12),(R u84 Z2673 84),Z4150,(R Z5524 u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7144 u64 64) u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u108 Z1852 108),Z3031,(R (R (R Z4771 u15 15) u72 72) u79 79)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z7704 u64 64) u128 128),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R Z2212 u44 44),Z3437,Z5101⟩,⟨Z1181,(R u113 Z2515 113),Z3762,(R (R (R Z5269 u15 15) u79 79) u103 103)⟩,⟨(R (R u29 Z1483 29) u30 30),Z2763,(R (R Z4207 u15 15) u79 79),Z5707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6763 u64 64) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2822,(R (R Z4246 u15 15) u79 79)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z7255,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,Z1957,(R (R Z3078 u44 44) u64 64),(R Z4812 u72 72)⟩,⟨⟨Z934,(R (R Z7786 u64 64) u128 128),Z934,Z934⟩,(R u45 Z2301 45),Z3540,(R (R Z5211 u15 15) u79 79)⟩,⟨Z1242,(R u49 Z2576 49),Z3874,(R (R Z5294 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z6862 u40 40) u64 64) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1723,(R u49 Z2895 49),Z4506⟩,⟨⟨(R u12 Z472 12),(R Z7362 u40 40),(R u12 Z472 12),(R u12 Z472 12)⟩,Z2070,(R Z3234 u64 64),(R Z4856 u72 72)⟩,⟨(R u84 Z1031 84),(R u109 Z2358 109),Z3633,(R (R Z5237 u15 15) u79 79)⟩,⟨Z1360,Z2633,(R Z3991 u72 72),Z5443⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z7015 u40 40) u64 64) u128 128),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1814 u103 103),Z2995,Z4727⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R (R Z7622 u64 64) u128 128),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,(R Z2162 u44 44),Z3337,(R (R Z5058 u15 15) u79 79)⟩,⟨Z1111,(R u108 (R u80 Z2474 80) 108),Z3710,(R (R Z5256 u15 15) u79 79)⟩,⟨Z1426,(R u113 Z2708 113),Z4175,Z5550⟩⟩,⟨⟨⟨Z261,(R (R Z7162 u64 64) u128 128),Z261,Z261⟩,(R u108 Z1859 108),Z3038,(R (R (R Z4775 u15 15) u72 72) u79 79)⟩,⟨⟨(R u94 (R u80 Z711 80) 94),(R Z7710 u40 40),(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,(R u108 Z2222 108),Z3454,Z5124⟩,⟨(R (R Z1196 u85 85) u95 95),Z2522,Z3794,(R (R Z5273 u15 15) u79 79)⟩,⟨(R u94 (R u93 Z1530 93) 94),Z2772,(R (R Z4218 u15 15) u79 79),Z5750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6810 u40 40),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u94 (R u80 Z1644 80) 94),(R Z2836 u103 103),Z4314⟩,⟨⟨Z359,(R Z7267 u40 40),Z359,Z359⟩,Z1969,(R u108 Z3094 108),(R Z4827 u72 72)⟩,⟨⟨(R u84 Z967 84),(R Z7806 u40 40),(R u84 Z967 84),(R u84 Z967 84)⟩,(R u109 Z2319 109),Z3570,(R (R Z5219 u15 15) u79 79)⟩,⟨(R u29 Z1260 29),(R u49 Z2588 49),Z3878,(R (R Z5299 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6909 u40 40),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1750,Z2946,Z4583⟩,⟨⟨Z504,(R Z7375 u40 40),Z504,Z504⟩,(R u45 Z2084 45),(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z4873 u72 72)⟩,⟨(R u84 Z1035 84),(R u109 Z2363 109),Z3652,(R (R Z5243 u15 15) u79 79)⟩,⟨(R (R Z1407 u89 89) u95 95),(R Z2651 u20 20),(R Z4039 u72 72),Z5474⟩⟩,⟨⟨⟨Z139,(R Z7060 u40 40),Z139,Z139⟩,Z1821,Z3005,(R Z4756 u72 72)⟩,⟨⟨(R u12 Z573 12),(R (R Z7659 u64 64) u128 128),(R u12 Z573 12),(R u12 Z573 12)⟩,(R u108 Z2177 108),Z3393,(R (R (R Z5065 u15 15) u79 79) u103 103)⟩,⟨(R u94 Z1139 94),(R u49 Z2505 49),Z3722,(R (R (R Z5260 u15 15) u79 79) u103 103)⟩,⟨(R u84 Z1444 84),Z2734,Z4183,Z5605⟩⟩,⟨⟨⟨Z293,(R (R Z7187 u64 64) u128 128),Z293,Z293⟩,Z1871,Z3044,(R (R (R Z4779 u15 15) u72 72) u79 79)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R Z7733 u40 40),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,Z2235,Z3488,Z5137⟩,⟨Z1209,(R u49 Z2529 49),Z3826,(R (R Z5278 u15 15) u79 79)⟩,⟨(R u94 (R u93 Z1534 93) 94),Z2777,(R (R Z4226 u15 15) u79 79),(R Z5821 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6565 u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u29 Z1555 29),Z2796,(R (R Z4235 u15 15) u79 79)⟩,⟨⟨(R Z299 u72 72),Z7227,(R Z299 u72 72),(R Z299 u72 72)⟩,Z1924,Z3050,(R Z4800 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7746 u40 40),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u108 Z2280 108),Z3498,Z5175⟩,⟨Z1221,(R u113 Z2551 113),Z3857,(R (R (R Z5285 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6848 u40 40),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u49 (R u1 Z1678 1) 49),(R (R Z2865 u40 40) u64 64),Z4342⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z7290,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,Z1975,Z3158,(R Z4838 u72 72)⟩,⟨⟨(R u84 Z1023 84),(R (R (R Z7817 u40 40) u64 64) u128 128),(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R u45 Z2334 45),Z3615,(R (R (R Z5227 u15 15) u79 79) u103 103)⟩,⟨Z1327,(R u113 Z2604 113),Z3884,(R (R Z5308 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6979,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1762,Z2970,Z4666⟩,⟨⟨(R Z511 u76 76),(R (R (R Z7545 u40 40) u64 64) u128 128),(R Z511 u76 76),(R Z511 u76 76)⟩,Z2133,Z3318,(R (R Z4881 u72 72) u103 103)⟩,⟨(R u84 Z1040 84),(R u109 Z2409 109),Z3660,(R (R Z5248 u15 15) u79 79)⟩,⟨Z1413,(R u84 Z2669 84),Z4135,Z5490⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z7127 u64 64) u128 128),(R u84 Z177 84),(R u84 Z177 84)⟩,(R u108 Z1846 108),Z3026,(R Z4767 u72 72)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z7689 u40 40),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z2208,Z3432,(R (R Z5071 u15 15) u79 79)⟩,⟨Z1155,(R u113 Z2511 113),Z3756,(R (R Z5265 u15 15) u79 79)⟩,⟨(R Z1462 u76 76),Z2754,(R (R Z4202 u15 15) u79 79),Z5674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6723 u40 40),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1606,Z2817,(R (R Z4242 u15 15) u79 79)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z7247 u64 64) u128 128),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,(R Z1948 u40 40),Z3067,(R Z4809 u72 72)⟩,⟨⟨(R Z907 u20 20),(R Z7772 u40 40),(R Z907 u20 20),(R Z907 u20 20)⟩,(R u45 Z2297 45),Z3531,Z5190⟩,⟨Z1236,(R u113 Z2555 113),Z3866,(R (R (R Z5291 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6859 u40 40),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u113 (R u65 Z1704 65) 113),(R Z2890 u128 128),Z4411⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R Z7345 u40 40),(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,(R Z2001 u40 40),(R (R Z3182 u30 30) u64 64),(R Z4848 u72 72)⟩,⟨(R u84 Z1027 84),(R u45 Z2338 45),Z3619,(R (R Z5233 u15 15) u79 79)⟩,⟨(R u94 Z1344 94),(R u113 Z2615 113),(R (R (R Z3982 u15 15) u72 72) u79 79),Z5421⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6993 u40 40),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1789,Z2989,Z4711⟩,⟨⟨(R Z538 u15 15),(R Z7597 u40 40),(R Z538 u15 15),(R Z538 u15 15)⟩,(R Z2158 u44 44),Z3331,(R Z4899 u72 72)⟩,⟨Z1096,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3684,(R (R Z5252 u15 15) u79 79)⟩,⟨Z1420,(R u84 Z2674 84),Z4151,Z5542⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7147 u40 40),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u108 Z1853 108),Z3032,(R (R (R Z4772 u15 15) u72 72) u79 79)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z7706 u40 40),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u108 Z2217 108),Z3439,Z5118⟩,⟨Z1184,(R u113 Z2517 113),Z3763,(R (R Z5270 u15 15) u79 79)⟩,⟨(R u94 (R u93 Z1527 93) 94),Z2764,(R (R Z4210 u15 15) u79 79),(R Z5731 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6771 u40 40),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1630 u16 16) u30 30) u64 64),Z2828,(R (R Z4247 u15 15) u79 79)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z7257 u40 40),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,Z1960,(R u108 Z3086 108),(R Z4816 u72 72)⟩,⟨⟨(R Z957 u20 20),(R (R Z7795 u64 64) u128 128),(R Z957 u20 20),(R Z957 u20 20)⟩,(R u45 Z2312 45),Z3543,(R (R Z5212 u15 15) u79 79)⟩,⟨(R u84 Z1245 84),(R u49 Z2577 49),Z3875,(R (R Z5295 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6873 u64 64) u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1735,(R u113 Z2921 113),Z4542⟩,⟨⟨(R u12 Z475 12),(R Z7371 u40 40),(R u12 Z475 12),(R u12 Z475 12)⟩,Z2073,(R Z3235 u64 64),(R Z4857 u72 72)⟩,⟨(R u84 Z1032 84),(R u109 Z2359 109),Z3639,(R (R (R Z5239 u15 15) u79 79) u103 103)⟩,⟨Z1368,Z2639,(R Z3994 u72 72),Z5451⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7026 u64 64) u128 128),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1815,Z2997,Z4731⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z7635 u40 40),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,(R u108 Z2164 108),Z3339,(R (R Z5060 u15 15) u79 79)⟩,⟨Z1114,(R u108 (R u80 Z2479 80) 108),Z3715,(R (R Z5257 u15 15) u79 79)⟩,⟨(R u12 Z1429 12),(R u113 Z2713 113),Z4178,Z5587⟩⟩,⟨⟨⟨Z262,(R (R Z7171 u64 64) u128 128),Z262,Z262⟩,Z1860,Z3041,(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103)⟩,⟨⟨(R u80 Z712 80),(R (R (R Z7711 u40 40) u64 64) u128 128),(R u80 Z712 80),(R u80 Z712 80)⟩,(R u108 Z2223 108),Z3455,Z5125⟩,⟨Z1201,(R u49 Z2524 49),Z3800,(R (R Z5274 u15 15) u79 79)⟩,⟨(R u94 (R u93 Z1531 93) 94),Z2773,(R (R Z4219 u15 15) u79 79),Z5798⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6821 u40 40),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u94 (R u80 Z1646 80) 94),(R Z2839 u103 103),Z4322⟩,⟨⟨Z365,(R Z7270 u40 40),Z365,Z365⟩,Z1971,(R u108 Z3098 108),(R Z4829 u72 72)⟩,⟨⟨(R u84 Z968 84),(R (R (R Z7807 u40 40) u64 64) u128 128),(R u84 Z968 84),(R u84 Z968 84)⟩,(R u109 Z2322 109),Z3591,(R (R Z5220 u15 15) u79 79)⟩,⟨(R u29 Z1261 29),(R u49 Z2590 49),Z3879,(R (R Z5300 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6956,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1751,Z2958,Z4615⟩,⟨⟨(R Z506 u76 76),(R (R (R Z7376 u40 40) u64 64) u128 128),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u109 Z2115 109),(R (R (R Z3260 u95 95) u125 125) u128 128),(R Z4874 u72 72)⟩,⟨(R u84 Z1036 84),(R u45 Z2384 45),Z3653,(R (R Z5244 u15 15) u79 79)⟩,⟨(R (R Z1408 u89 89) u95 95),Z2660,(R Z4043 u72 72),Z5478⟩⟩,⟨⟨⟨Z141,(R (R Z7067 u64 64) u128 128),Z141,Z141⟩,Z1822,Z3006,(R Z4757 u72 72)⟩,⟨⟨(R u12 Z579 12),(R Z7662 u40 40),(R u12 Z579 12),(R u12 Z579 12)⟩,Z2182,Z3394,(R (R Z5066 u15 15) u79 79)⟩,⟨Z1140,(R u113 Z2506 113),Z3733,(R (R Z5261 u15 15) u79 79)⟩,⟨(R u84 Z1448 84),Z2738,Z4187,Z5606⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z7214 u64 64) u128 128),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u45 Z1873 45),Z3046,(R (R (R Z4780 u15 15) u72 72) u79 79)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z7742 u40 40),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,(R u108 Z2269 108),Z3489,Z5139⟩,⟨Z1210,(R u49 Z2531 49),Z3827,(R (R Z5279 u15 15) u79 79)⟩,⟨(R u94 (R u93 Z1535 93) 94),Z2782,(R (R Z4227 u15 15) u79 79),(R Z5822 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6567 u64 64) u128 128),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u29 Z1557 29),Z2797,(R (R Z4236 u15 15) u79 79)⟩,⟨⟨Z300,(R Z7230 u40 40),Z300,Z300⟩,Z1943,Z3052,(R Z4802 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z7747 u40 40) u64 64) u128 128),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u108 Z2285 108),Z3500,Z5176⟩,⟨(R u84 Z1228 84),(R u113 Z2552 113),Z3860,(R (R (R Z5286 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6855 u64 64) u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u49 (R u1 Z1679 1) 49),Z2867,Z4346⟩,⟨⟨(R u1 Z408 1),(R (R Z7291 u64 64) u128 128),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1976,(R Z3179 u64 64),(R Z4842 u72 72)⟩,⟨⟨(R u84 Z1024 84),(R (R Z7841 u64 64) u128 128),(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R u45 Z2335 45),Z3616,(R (R Z5228 u15 15) u79 79)⟩,⟨(R Z1328 u30 30),(R u113 Z2612 113),Z3885,(R (R Z5310 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6980,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1763,Z2973,Z4667⟩,⟨⟨(R u12 Z516 12),(R (R Z7556 u64 64) u128 128),(R u12 Z516 12),(R u12 Z516 12)⟩,Z2136,Z3319,(R (R Z4882 u72 72) u103 103)⟩,⟨(R u29 Z1044 29),(R u109 Z2411 109),Z3675,(R (R Z5249 u15 15) u79 79)⟩,⟨(R u12 Z1416 12),(R u84 Z2670 84),Z4142,Z5492⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z7129 u40 40),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1847,Z3029,(R (R (R Z4769 u15 15) u72 72) u79 79)⟩,⟨⟨Z671,Z7695,Z671,Z671⟩,Z2209,Z3433,Z5091⟩,⟨Z1167,(R u113 Z2512 113),Z3759,(R (R Z5266 u15 15) u79 79)⟩,⟨(R u29 Z1473 29),Z2755,(R (R Z4203 u15 15) u79 79),Z5679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6740 u40 40),(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1627 u16 16) u30 30),Z2818,(R (R Z4243 u15 15) u79 79)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z7248,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,Z1951,(R (R Z3075 u44 44) u64 64),(R Z4810 u72 72)⟩,⟨⟨Z908,(R Z7773 u40 40),Z908,Z908⟩,(R u45 Z2298 45),Z3533,Z5191⟩,⟨(R u84 Z1238 84),(R u113 Z2556 113),Z3868,(R (R Z5292 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6860 u40 40),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u113 (R u65 Z1705 65) 113),(R Z2891 u128 128),Z4426⟩,⟨⟨Z459,(R (R Z7352 u64 64) u128 128),Z459,Z459⟩,Z2067,(R (R Z3205 u125 125) u128 128),(R (R Z4851 u72 72) u103 103)⟩,⟨(R u84 Z1029 84),(R u45 Z2339 45),Z3620,(R (R Z5234 u15 15) u79 79)⟩,⟨(R u94 Z1345 94),(R u113 Z2617 113),(R (R (R Z3983 u15 15) u72 72) u79 79),Z5434⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7011 u40 40),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1812 u103 103),Z2993,Z4715⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z7604 u64 64) u128 128),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R Z2159 u44 44),Z3333,(R Z4901 u72 72)⟩,⟨Z1107,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3688,(R (R Z5254 u15 15) u79 79)⟩,⟨(R u12 Z1423 12),Z2675,Z4162,Z5547⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7149 u40 40),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u108 Z1855 108),Z3034,(R (R (R Z4773 u15 15) u72 72) u79 79)⟩,⟨⟨(R u80 Z708 80),(R Z7707 u40 40),(R u80 Z708 80),(R u80 Z708 80)⟩,(R u108 Z2219 108),Z3451,(R Z5119 u103 103)⟩,⟨Z1193,(R u113 Z2519 113),Z3765,(R (R Z5271 u15 15) u79 79)⟩,⟨(R u94 (R u93 Z1528 93) 94),Z2768,(R (R Z4211 u15 15) u79 79),Z5735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6778 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1631 u16 16) u64 64),Z2831,(R (R Z4250 u15 15) u79 79)⟩,⟨⟨Z354,(R (R Z7264 u64 64) u128 128),Z354,Z354⟩,Z1961,(R u108 Z3088 108),(R (R Z4818 u72 72) u103 103)⟩,⟨⟨(R Z959 u20 20),(R (R Z7796 u64 64) u128 128),(R Z959 u20 20),(R Z959 u20 20)⟩,(R u109 Z2315 109),Z3564,(R (R Z5215 u15 15) u79 79)⟩,⟨(R Z1251 u72 72),(R u49 Z2578 49),Z3876,(R (R Z5296 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6883 u64 64) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1737,(R u113 Z2933 113),Z4546⟩,⟨⟨Z478,(R Z7372 u40 40),Z478,Z478⟩,(R (R Z2079 u72 72) u103 103),Z3237,(R Z4858 u72 72)⟩,⟨(R u84 Z1033 84),(R u109 Z2360 109),Z3641,(R (R Z5240 u15 15) u79 79)⟩,⟨Z1380,Z2645,(R Z3999 u72 72),Z5455⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7035 u64 64) u128 128),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1817 u103 103),Z2998,(R (R (R Z4751 u15 15) u72 72) u79 79)⟩,⟨⟨(R u12 Z567 12),(R Z7644 u40 40),(R u12 Z567 12),(R u12 Z567 12)⟩,(R u108 Z2175 108),Z3341,(R (R Z5062 u15 15) u79 79)⟩,⟨(R Z1117 u30 30),(R u49 Z2493 49),Z3716,(R (R Z5258 u15 15) u79 79)⟩,⟨(R u12 Z1432 12),(R u113 Z2719 113),Z4179,Z5595⟩⟩,⟨⟨⟨Z263,(R Z7180 u40 40),Z263,Z263⟩,(R u108 Z1864 108),Z3042,(R (R (R Z4777 u15 15) u72 72) u79 79)⟩,⟨⟨(R u80 Z819 80),(R (R Z7731 u64 64) u128 128),(R u80 Z819 80),(R u80 Z819 80)⟩,(R u108 Z2224 108),Z3456,Z5132⟩,⟨Z1203,(R u49 Z2525 49),Z3811,(R (R Z5275 u15 15) u79 79)⟩,⟨(R u94 (R u93 Z1532 93) 94),Z2774,(R (R (R Z4222 u15 15) u79 79) u103 103),Z5804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6831 u40 40),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u80 Z1649 80),Z2840,Z4330⟩,⟨⟨(R Z374 u16 16),(R (R (R Z7271 u40 40) u64 64) u128 128),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1972,(R Z3100 u128 128),(R Z4831 u72 72)⟩,⟨⟨Z988,(R (R (R Z7811 u40 40) u64 64) u128 128),Z988,Z988⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3595,(R (R Z5221 u15 15) u79 79)⟩,⟨Z1307,(R u49 Z2591 49),Z3880,(R (R Z5301 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6970 u64 64) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1759,Z2959,(R Z4643 u103 103)⟩,⟨⟨(R Z507 u76 76),(R (R Z7387 u64 64) u128 128),(R Z507 u76 76),(R Z507 u76 76)⟩,(R u109 Z2121 109),(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z4875 u72 72)⟩,⟨(R u84 Z1037 84),(R u45 Z2393 45),Z3654,(R (R Z5245 u15 15) u79 79)⟩,⟨(R (R Z1409 u89 89) u95 95),(R u84 Z2661 84),(R (R Z4123 u15 15) u79 79),Z5480⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z7110 u40 40),(R u12 Z146 12),(R u12 Z146 12)⟩,Z1828,Z3009,(R Z4761 u72 72)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R Z7666 u40 40) u64 64) u128 128),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,Z2187,Z3395,(R (R Z5067 u15 15) u79 79)⟩,⟨(R Z1144 u85 85),(R u113 Z2507 113),Z3735,(R (R Z5262 u15 15) u79 79)⟩,⟨(R u84 Z1450 84),Z2748,(R (R Z4194 u15 15) u79 79),Z5618⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z7219 u40 40),(R Z295 u72 72),(R Z295 u72 72)⟩,(R u109 Z1905 109),Z3047,(R (R (R Z4781 u15 15) u72 72) u79 79)⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R Z7743 u40 40),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,(R u108 Z2273 108),Z3493,Z5158⟩,⟨Z1215,(R u49 Z2532 49),Z3829,(R (R Z5282 u15 15) u79 79)⟩,⟨(R u94 (R u93 Z1536 93) 94),Z2785,(R (R Z4230 u15 15) u79 79),(R Z5837 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14091 ok14091)
